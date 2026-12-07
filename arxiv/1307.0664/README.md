# On the Stability of the Modified Entropy Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1307.0664v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms or megatheorems.

## Formalization Notes

All locations below refer to the compiled LaTeX source `main.tex` for Eszter Gselmann, *"On the stability of the modified entropy equation"*, `arXiv:1307.0664v1` (DOI: `10.1007/s00025-010-0053-1`).

### 1. Interval-Length Compatibility in the Pexiderized Associativity Stability Theorem (Theorem 2.1, lines 171–350)

- **Note**: Theorem 2.1 (`lines 171–189`) states that for arbitrary real intervals of positive length $U, V, W \subseteq \mathbb{R}$, $\varepsilon \in \mathbb{R}$, $A : (U + V) \times W \to \mathbb{R}$, and $B : U \times (V + W) \to \mathbb{R}$ satisfying $\lvert A(u + v, w) - B(u, v + w) \rvert \le \varepsilon$ for all $(u, v, w) \in U \times V \times W$, there exists a function $\varphi : U + V + W \to \mathbb{R}$ such that $\lvert A(p, q) - \varphi(p + q) \rvert \le 2\varepsilon$ for all $(p, q) \in (U + V) \times W$ and $\lvert B(t, s) - \varphi(t + s) \rvert \le \varepsilon$ for all $(t, s) \in U \times (V + W)$. In the proof (`lines 259–290`), however, line 265 asserts $\lvert \varphi_k(t + s) - B(t, s) \rvert \le \varepsilon$ for all $t \in U$ and $s \in V + W^{(k)}$ when $t + s \in U + V + w_{2, k}$, which requires $s \in V + w_{2, k}$ rather than merely $t + s \in U + V + w_{2, k}$, and patching $\varphi_k$ across overlapping subintervals (`lines 275–290`) accumulates error when $U$ is wider than $V$.
- **Counterexample**: On the compact positive-length real intervals $U = [0, 5]$, $V = [0, 1]$, and $W = [0, 5]$ with $\varepsilon = 1$, $A(p, q) = q$, and $B(t, s) = s$, every $(u, v, w) \in U \times V \times W$ satisfies $\lvert A(u + v, w) - B(u, v + w) \rvert = \lvert -v \rvert = v \le 1$, yet evaluating at $(0, 5)$ and $(5, 0)$ (both having sum $5$) shows that no function $\varphi$ satisfies either $\lvert A(p, q) - \varphi(p + q) \rvert \le 2$ on $(U + V) \times W$ or $\lvert B(t, s) - \varphi(t + s) \rvert \le 1$ on $U \times (V + W)$. Verified in `Papers.arxiv_1307_0664.not_associativity_stability_Icc_zero_five` and `Papers.arxiv_1307_0664.exists_counterexample_associativity_stability` ([`AssociativityStability.lean`](Papers/arxiv_1307_0664/AssociativityStability.lean)).
- **Formalized statement**: Adding the interval-length condition $U - U \subseteq V - V$ (in particular $U = V$, which holds in every application of Theorem 2.1 in Section 3: $U = V = W = \mathbb{R}_{++}$ at lines 595–605 and 674–678, and $U = V = W = (0, n]$ at lines 777–790) establishes both the $2\varepsilon$ bound for $A$ and the $\varepsilon$ bound for $B$. Verified in `Papers.arxiv_1307_0664.exists_add_approx_of_sub_subset`, `Papers.arxiv_1307_0664.exists_add_approx_of_eq_left`, `Papers.arxiv_1307_0664.exists_add_approx_on_Ioi`, and `Papers.arxiv_1307_0664.exists_add_approx_on_Ioc` ([`AssociativityStability.lean`](Papers/arxiv_1307_0664/AssociativityStability.lean)). In the exact case $\varepsilon = 0$ (Corollary 2.2, `lines 353–371`, citing Maksa `[Mak00]`), the solution holds unconditionally for arbitrary positive-length real intervals $U, V, W$ without any length comparison (`Papers.arxiv_1307_0664.exists_add_eq_of_associativity` in [`AssociativityStability.lean`](Papers/arxiv_1307_0664/AssociativityStability.lean)).

### 2. Boundary Permutation Symmetry and Statement Typography in the Main Theorem (Theorem 3.1, lines 442–822) and Open Problems 4.2–4.3 (lines 874–921)

- **Statement discrepancy (boundary domain and symmetry in Eq. (3.2) and Open Problems 4.2–4.3, `lines 444, 450–454, 877, 886, 889–890, 903, 912, 915–916`)**: Theorem 3.1 declares $f : \mathbb{R}_+^3 \to \mathbb{R}$ and writes that both the approximate modified entropy inequality (Eq. (3.1)) and the approximate permutation-symmetry inequality (Eq. (3.2)) hold for all $x, y, z \in \mathbb{R}_{++}$. In the proof of Theorem 3.1, Eq. (3.2) is applied at boundary triples in $\mathbb{R}_+^3$ having one zero coordinate: $(0, u, v)$ at line 502 ($\lvert F(u, v) - F(v, u) \rvert \le \varepsilon_2$), $(x, y + z, 0)$ at line 514 (Eq. (3.5)), and $(x, 1 - x, 0)$ and $(0, x, 1 - x)$ at line 531 (Eq. (3.8)). Corollary 4.1 (`lines 833–835`) likewise states symmetry of $f : \mathbb{R}_+^3 \to \mathbb{R}$ on $\mathbb{R}_+^3$. Similarly, Open Problems 4.2 and 4.3 (`lines 877, 886, 889–890, 903, 912, 915–916`) declare $f : \mathbb{R}_+^3 \to \mathbb{R}$ and $f : \mathbb{R}_+^{3k} \to \mathbb{R}$, state approximate permutation symmetry over $\mathbb{R}_{++}$ / $\mathbb{R}_{++}^k$, and ask for a solution $h : \mathbb{R}_{++}^3 \to \mathbb{R}$ / $h : \mathbb{R}_{++}^{3k} \to \mathbb{R}$ of Eq. (1.1) / Eq. (1.2), whereas Eqs. (1.1) and (1.2) evaluate $h(x, y + z, 0)$ and $h(0, y / (y + z), z / (y + z))$ on boundary triples in $\mathbb{R}_+^3$ / $(\mathbb{R}_+^k)^3$ and Hyers–Ulam stability of the symmetric modified entropy system (`lines 124, 833–835, 852–855`) requires $h$ to be permutation-symmetric on $\mathbb{R}_+^3$ / $(\mathbb{R}_+^k)^3$.
- **Counterexamples**:
  1. If Eq. (3.2) is restricted strictly to $\mathbb{R}_{++}^3$, then at $\alpha = 0$ and $\varepsilon_1 = \varepsilon_2 = 0$, the function $f : \mathbb{R}^3 \to \mathbb{R}$ defined by $\log x + \log y + \log z$ when $x, y, z > 0$, $\log x + 2\log y$ when $x, y > 0$ and $z = 0$, $\log y + \log z$ when $x = 0$ and $y, z > 0$, and $0$ otherwise satisfies Eq. (3.1) with $\varepsilon_1 = 0$ on $\mathbb{R}_{++}^3$ and exact permutation invariance on $\mathbb{R}_{++}^3$, yet $f(1, 2, 3) = \log 6 \neq \log 8 = f(2, 2, 2)$ despite $1 + 2 + 3 = 2 + 2 + 2 = 6$, so no function $\varphi_2$ satisfies $\lvert f(x, y, z) - \varphi_2(x + y + z) \rvert \le 191 \cdot 0 + 1263 \cdot 0$ on $\mathbb{R}_{++}^3$. Verified in `Papers.arxiv_1307_0664.not_modifiedEntropy_zero_stability_without_boundary_symm` ([`MainResult.lean`](Papers/arxiv_1307_0664/MainResult.lean)).
  2. In Open Problems 4.2 and 4.3, if the approximating exact solution $h$ on $\mathbb{R}_+^3$ / $(\mathbb{R}_+^k)^3$ ($k > 0$) is not required to be permutation-symmetric, then because Eqs. (1.1) and (1.2) evaluate $h$ strictly on the interior on the left-hand side and strictly on the boundary on the right-hand side, setting $h(x, y, z) = f(x, y + z, 0) + \mu(y + z) f(0, y / (y + z), z / (y + z))$ on the open positive cone and $h = f$ on the boundary yields an unsymmetric exact solution within $1 \cdot \varepsilon_1 + 0 \cdot \varepsilon_2$ for every $\alpha \in \mathbb{R}$ and every $\mu$. Verified in `Papers.arxiv_1307_0664.exists_unsymmetric_modifiedEntropyOneDim_approx` and `Papers.arxiv_1307_0664.exists_unsymmetric_modifiedEntropyVec_approx` ([`Corollaries.lean`](Papers/arxiv_1307_0664/Corollaries.lean)).
- **Amended statements and typographical clarifications (`lines 443, 471, 475, 852–855, 874–921`)**: Formulating approximate permutation symmetry on $\mathbb{R}_+^3$ and $(\mathbb{R}_+^k)^3$ (`Papers.arxiv_1307_0664.IsApproxSymmetricTernaryOnNonneg`, `Papers.arxiv_1307_0664.IsApproxSymmetricTernaryOnNonnegVec`), requiring exact permutation symmetry of $h$ in the global Hyers–Ulam stability predicates (`Papers.arxiv_1307_0664.IsHyersUlamStableModifiedEntropyOneDim`, `Papers.arxiv_1307_0664.IsHyersUlamStableModifiedEntropyVec`, proved unconditionally for $\alpha \le 0$ in `Papers.arxiv_1307_0664.exists_isModifiedEntropyOneDim_approx_of_nonpos`, `Papers.arxiv_1307_0664.isHyersUlamStableModifiedEntropyOneDim_of_nonpos`, and `Papers.arxiv_1307_0664.isHyersUlamStableModifiedEntropyVec_one_rpow_of_nonpos` in [`Corollaries.lean`](Papers/arxiv_1307_0664/Corollaries.lean)), and resolving three typographical slips in the printed statement of Theorem 3.1 — writing $\varepsilon_1, \varepsilon_2 \ge 0$ for $\varepsilon \ge 0$ at line 443 (cf. line 876), making the existential quantifier $\exists a \in \mathbb{R}$ explicit at line 471 (cf. proof lines 696–697, 720, and 737), and writing $\varepsilon_1$ for $\varepsilon_n$ in $c_n(\alpha)\varepsilon_1 + d_n(\alpha)\varepsilon_2$ at line 475 (cf. lines 802–803; minor sign/subscript typographical slips also appear in intermediate displays at lines 351, 522, 534, 631, 699, 712–713, 766, 781, 787, 797–801, and 810) — yields all three branches of Theorem 3.1 with the exact published bounds $2\varepsilon_1 + 3\varepsilon_2$, $191\varepsilon_1 + 1263\varepsilon_2$, and $c_n(\alpha)\varepsilon_1 + d_n(\alpha)\varepsilon_2$. Verified in `Papers.arxiv_1307_0664.exists_modifiedEntropy_approx_of_neg`, `Papers.arxiv_1307_0664.exists_modifiedEntropy_approx_of_zero`, `Papers.arxiv_1307_0664.exists_modifiedEntropy_approx_of_pos`, and `Papers.arxiv_1307_0664.stability_modifiedEntropyOneDim` ([`MainResult.lean`](Papers/arxiv_1307_0664/MainResult.lean)).

## Source & Attribution

- **Title**: *On the stability of the modified entropy equation*
- **Author**: Eszter Gselmann (Institute of Mathematics, University of Debrecen)
- **Copyright**: Copyright © 2013 Eszter Gselmann (retained under the source paper license)
- **Source**: [https://arxiv.org/abs/1307.0664](https://arxiv.org/abs/1307.0664), formalized
  version `arXiv:1307.0664v1` (2 July 2013); journal DOI:
  [10.1007/s00025-010-0053-1](https://doi.org/10.1007/s00025-010-0053-1) (*Results in
  Mathematics*)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`),
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original source paper is provided without warranties of any
  kind, as set forth in Sections 5 and 6 of the CC BY 3.0 legal code
  ([https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1307_0664/` and
  this `README.md` file constitute an AI-generated formalization adapted from the source preprint
  `arXiv:1307.0664v1`, translating its mathematical definitions, theorems, corollaries, asymptotic
  computations, and open problems into machine-checked Lean 4 (including statement repairs
  documented in `## Formalization Notes`). No endorsement by, or affiliation with, the original
  author or copyright holders is implied.

## Mathematical Scope

This formalization covers every definition, theorem, corollary, asymptotic limit, and open problem
in the compiled source `arXiv:1307.0664v1` under standard Lean axioms (accounting for the two
statement discrepancies documented with compiling counterexamples in `## Formalization Notes`):

1. **Foundational domains and functional equations (Section 1, `main.tex:97-166`)**:
   - Positive-length real intervals `Papers.arxiv_1307_0664.IsRealInterval` (`main.tex:137-142`),
     equivalence with nontrivial convex subsets of $\mathbb{R}$, and closure under Minkowski
     addition $U + V$.
   - Multiplicative and logarithmic functions (Definition 1.1, `main.tex:147-165`) on
     $\mathcal{I} = \{(x, y) \in \mathbb{R}_{++}^2 \mid x, y, x y \in I\}$
     (`Papers.arxiv_1307_0664.mulPairsOn`,
     `Papers.arxiv_1307_0664.IsMultiplicativeOnSet`,
     `Papers.arxiv_1307_0664.IsLogarithmicOnSet`).
   - The one-dimensional modified entropy equation (Eq. (1.1), `main.tex:112-114`)
     $$f(x, y, z) = f(x, y + z, 0) + (y + z)^\alpha f\!\left(0, \frac{y}{y + z}, \frac{z}{y + z}\right)$$
     and its $k$-dimensional cone generalization (Eq. (1.2), `main.tex:118-120`), together with
     exact and approximate ternary permutation symmetry on $\mathbb{R}_+^3$ and $(\mathbb{R}_+^k)^3$.

2. **Associativity stability and parametric fundamental equation pillars (Section 2, `main.tex:168-433`)**:
   - For the pexiderized associativity inequality $\lvert A(u + v, w) - B(u, v + w) \rvert \le
     \varepsilon$ on positive-length real intervals $U, V, W$ (Theorem 2.1, `main.tex:171-189`,
     Eqs. (2.1)–(2.3)), a compact-interval counterexample on $U = W = [0, 5]$, $V = [0, 1]$ shows
     that an interval-length compatibility condition between $U$ and $V$ is needed; under
     $U - U \subseteq V - V$ (in particular $U = V$), a one-dimensional Helly-median midpoint
     construction yields $\varphi$ within $2\varepsilon$ of $A$ on $(U + V) \times W$ and within
     $\varepsilon$ of $B$ on $U \times (V + W)$, while for $\varepsilon = 0$ (Corollary 2.2,
     `main.tex:353-371`, Maksa) exact representability holds unconditionally on all positive-length
     real intervals.
   - All three cited stability theorems for the parametric fundamental equation of information on
     $D^\circ = \{(x, y) \in \mathbb{R}^2 \mid x, y, x + y \in (0, 1)\}$ are proved from first
     principles: negative-parameter hyperstability (Theorem 2.3, `main.tex:378-393`), zero-parameter
     $63\varepsilon$ logarithmic stability (Theorem 2.4, Eq. (2.16), `main.tex:395-410`) and
     Radó–Baker logarithmic extension from $(0, 1)$ to $(0, +\infty)$, and positive-parameter
     superstability ($0 < \alpha \neq 1$, Theorem 2.5, `main.tex:413-433`) with the explicit factor
     $$K(\alpha) = \lvert 2^{1 - \alpha} - 1 \rvert^{-1}
       \left(3 + 12 \cdot 2^\alpha + \frac{32 \cdot 3^{\alpha + 1}}{\lvert 2^{-\alpha} - 1 \rvert}\right).$$

3. **Main stability theorem for the modified entropy equation (Section 3, Theorem 3.1, `main.tex:442-485`)**:
   For $\alpha \in \mathbb{R} \setminus \{1\}$, $\varepsilon_1, \varepsilon_2 \ge 0$, and
   $f : \mathbb{R}_+^3 \to \mathbb{R}$ satisfying approximate modified entropy with tolerance
   $\varepsilon_1$ on $\mathbb{R}_{++}^3$ (Eq. (3.1), `main.tex:446-448`) and approximate
   permutation symmetry with tolerance $\varepsilon_2$ on $\mathbb{R}_+^3$ (Eq. (3.2),
   `main.tex:450-454`):
   - if $\alpha < 0$, there exist $a \in \mathbb{R}$ and $\varphi_1 : \mathbb{R} \to \mathbb{R}$
     such that $\lvert f(x, y, z) - (a x^\alpha + a y^\alpha + a z^\alpha +
     \varphi_1(x + y + z)) \rvert \le 2\varepsilon_1 + 3\varepsilon_2$ for all $x, y, z > 0$;
   - if $\alpha = 0$, there exists $\varphi_2 : \mathbb{R} \to \mathbb{R}$ such that
     $\lvert f(x, y, z) - \varphi_2(x + y + z) \rvert \le 191\varepsilon_1 + 1263\varepsilon_2$ for
     all $x, y, z > 0$ (with a counterexample showing that restricting permutation symmetry to
     $\mathbb{R}_{++}^3$ does not suffice for this conclusion even at $\varepsilon_1 = \varepsilon_2 = 0$);
   - if $0 < \alpha \neq 1$, there exists $a \in \mathbb{R}$ such that for every positive integer
     $n \ge 1$, there exists $\psi_n : \mathbb{R} \to \mathbb{R}$ satisfying
     $\lvert f(x, y, z) - (a x^\alpha + a y^\alpha + a z^\alpha + \psi_n(x + y + z)) \rvert \le
     c_n(\alpha)\varepsilon_1 + d_n(\alpha)\varepsilon_2$ for all $x, y, z \in (0, n]$, where
     $c_n(\alpha) = 2 + 7 \cdot 2^\alpha n^\alpha K(\alpha)$ and
     $d_n(\alpha) = 4 + 7 \cdot 2^{\alpha + 2} n^\alpha K(\alpha)$.

4. **General symmetric solutions, asymptotic divergence, and open problems (Section 4, `main.tex:824-921`)**:
   - Specializing $\varepsilon_1 = \varepsilon_2 = 0$ yields the general symmetric solutions of the
     one-dimensional modified entropy equation on $\mathbb{R}_+^3$ for $\alpha \neq 1$
     (Corollary 4.1, `main.tex:831-850`), together with global Hyers–Ulam stability to a
     permutation-symmetric exact solution $h$ of Eq. (1.1) on $\mathbb{R}_+^3$ for all
     $\alpha \le 0$ (`main.tex:852-855`).
   - For $0 < \alpha \neq 1$, both $\lim_{n \to +\infty} c_n(\alpha) = +\infty$ and
     $\lim_{n \to +\infty} d_n(\alpha) = +\infty$ (`main.tex:860-867`) are proved.
   - Open Problems 4.2 (`main.tex:874-895`) and 4.3 (`main.tex:901-921`) on global Hyers–Ulam
     stability to a permutation-symmetric exact solution for $\alpha > 0$ and for general
     cone-multiplicative functions $\mu : \mathbb{R}_{++}^k \to \mathbb{R}$ are formalized as
     `Prop` predicates and proved unconditionally in the resolved $\alpha \le 0$ specialization
     (accompanied by witness theorems showing that omitting permutation symmetry of $h$ trivializes
     both problems with $K_1 = 1, K_2 = 0$).

## Source-to-Lean Correspondence

| Compiled TeX item | `main.tex` span | Lean declaration(s) |
|:--- |:--- |:--- |
| Eq. (1.1) | `main.tex:112-114` | `Papers.arxiv_1307_0664.IsModifiedEntropyOneDim` |
| Eq. (1.2) | `main.tex:118-120` | `Papers.arxiv_1307_0664.IsModifiedEntropyVec` |
| Definition 1.1 | `main.tex:147-165` | `Papers.arxiv_1307_0664.mulPairsOn`, `Papers.arxiv_1307_0664.IsMultiplicativeOnSet`, `Papers.arxiv_1307_0664.IsLogarithmicOnSet` |
| Theorem 2.1 (Eqs. (2.1)–(2.3)) | `main.tex:171-189` | `Papers.arxiv_1307_0664.exists_add_approx_of_sub_subset`, `Papers.arxiv_1307_0664.exists_add_approx_of_eq_left`, `Papers.arxiv_1307_0664.not_associativity_stability_Icc_zero_five`, `Papers.arxiv_1307_0664.exists_counterexample_associativity_stability` |
| Corollary 2.2 | `main.tex:353-371` | `Papers.arxiv_1307_0664.exists_add_eq_of_associativity` |
| Theorem 2.3 | `main.tex:378-393` | `Papers.arxiv_1307_0664.approx_parametricInfo_iff_exists_eq_of_neg`, `Papers.arxiv_1307_0664.exists_eq_of_approx_parametricInfo_neg` |
| Theorem 2.4 (Eq. (2.16)) | `main.tex:395-410` | `Papers.arxiv_1307_0664.exists_isLogarithmicOnSet_Ioo_abs_sub_le_of_zero` |
| Theorem 2.5 | `main.tex:413-433` | `Papers.arxiv_1307_0664.posParamStabilityFactor`, `Papers.arxiv_1307_0664.exists_abs_sub_le_posParamStabilityFactor` |
| Theorem 3.1 (Eqs. (3.1)–(3.2)) | `main.tex:442-485` | `Papers.arxiv_1307_0664.stability_modifiedEntropyOneDim`, `Papers.arxiv_1307_0664.exists_modifiedEntropy_approx_of_neg`, `Papers.arxiv_1307_0664.exists_modifiedEntropy_approx_of_zero`, `Papers.arxiv_1307_0664.exists_modifiedEntropy_approx_of_pos`, `Papers.arxiv_1307_0664.not_modifiedEntropy_zero_stability_without_boundary_symm` |
| Corollary 4.1 | `main.tex:831-850` | `Papers.arxiv_1307_0664.general_solution_modifiedEntropyOneDim`, `Papers.arxiv_1307_0664.exists_modifiedEntropy_eq_of_ne_zero`, `Papers.arxiv_1307_0664.exists_modifiedEntropy_eq_of_zero` |
| Global stability ($\alpha \le 0$) | `main.tex:852-855` | `Papers.arxiv_1307_0664.exists_isModifiedEntropyOneDim_approx_of_nonpos`, `Papers.arxiv_1307_0664.isHyersUlamStableModifiedEntropyOneDim_of_nonpos`, `Papers.arxiv_1307_0664.isHyersUlamStableModifiedEntropyVec_one_rpow_of_nonpos` |
| Limits of $c_n(\alpha), d_n(\alpha)$ | `main.tex:860-867` | `Papers.arxiv_1307_0664.tendsto_modifiedEntropyCoeffC_atTop`, `Papers.arxiv_1307_0664.tendsto_modifiedEntropyCoeffD_atTop` |
| Open Problem 4.2 | `main.tex:874-895` | `Papers.arxiv_1307_0664.ModifiedEntropyPosParamGlobalStabilityProblem`, `Papers.arxiv_1307_0664.IsHyersUlamStableModifiedEntropyOneDim`, `Papers.arxiv_1307_0664.exists_unsymmetric_modifiedEntropyOneDim_approx` |
| Open Problem 4.3 | `main.tex:901-921` | `Papers.arxiv_1307_0664.ModifiedEntropyVecGlobalStabilityProblem`, `Papers.arxiv_1307_0664.IsHyersUlamStableModifiedEntropyVec`, `Papers.arxiv_1307_0664.exists_unsymmetric_modifiedEntropyVec_approx` |

## Module Structure

| Paper section & source items | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1.1)–(1.2), Definition 1.1) | [`Basic.lean`](Papers/arxiv_1307_0664/Basic.lean) | `Papers.arxiv_1307_0664.IsRealInterval`, `Papers.arxiv_1307_0664.IsRealInterval.add`, `Papers.arxiv_1307_0664.mulPairsOn`, `Papers.arxiv_1307_0664.IsMultiplicativeOnSet`, `Papers.arxiv_1307_0664.IsLogarithmicOnSet`, `Papers.arxiv_1307_0664.IsModifiedEntropyOneDim`, `Papers.arxiv_1307_0664.IsModifiedEntropyVec`, `Papers.arxiv_1307_0664.IsSymmetricTernaryOnNonneg`, `Papers.arxiv_1307_0664.IsSymmetricTernaryOnNonnegVec`, `Papers.arxiv_1307_0664.IsApproxModifiedEntropyOneDim`, `Papers.arxiv_1307_0664.IsApproxSymmetricTernaryOnNonneg`, `Papers.arxiv_1307_0664.IsApproxModifiedEntropyVec`, `Papers.arxiv_1307_0664.IsApproxSymmetricTernaryOnNonnegVec` |
| Section 2 (Theorem 2.1, Corollary 2.2) | [`AssociativityStability.lean`](Papers/arxiv_1307_0664/AssociativityStability.lean) | `Papers.arxiv_1307_0664.not_associativity_stability_Icc_zero_five`, `Papers.arxiv_1307_0664.exists_add_approx_of_sub_subset`, `Papers.arxiv_1307_0664.exists_add_approx_of_eq_left`, `Papers.arxiv_1307_0664.exists_add_approx_on_Ioi`, `Papers.arxiv_1307_0664.exists_add_approx_on_Ioc`, `Papers.arxiv_1307_0664.exists_add_eq_of_associativity` |
| Section 2 (Theorems 2.3–2.5, Eq. (2.16)) | [`ParametricStability.lean`](Papers/arxiv_1307_0664/ParametricStability.lean) | `Papers.arxiv_1307_0664.openTriangle`, `Papers.arxiv_1307_0664.IsParametricInfoSolution`, `Papers.arxiv_1307_0664.IsApproxParametricInfoOnOpenTriangle`, `Papers.arxiv_1307_0664.approx_parametricInfo_iff_exists_eq_of_neg`, `Papers.arxiv_1307_0664.exists_isLogarithmicOnSet_Ioo_abs_sub_le_of_zero`, `Papers.arxiv_1307_0664.extendLogFromUnitInterval`, `Papers.arxiv_1307_0664.eq_zero_of_isLogarithmicOnSet_Ioo_of_abs_sub_one_sub_le`, `Papers.arxiv_1307_0664.posParamStabilityFactor`, `Papers.arxiv_1307_0664.exists_abs_sub_le_posParamStabilityFactor` |
| Section 3 (Theorem 3.1, Eqs. (3.1)–(3.2), (3.5)–(3.9)) | [`MainResult.lean`](Papers/arxiv_1307_0664/MainResult.lean) | `Papers.arxiv_1307_0664.modifiedEntropyCoeffC`, `Papers.arxiv_1307_0664.modifiedEntropyCoeffD`, `Papers.arxiv_1307_0664.not_modifiedEntropy_zero_stability_without_boundary_symm`, `Papers.arxiv_1307_0664.exists_modifiedEntropy_approx_of_neg_apply_one`, `Papers.arxiv_1307_0664.exists_modifiedEntropy_approx_of_neg`, `Papers.arxiv_1307_0664.exists_modifiedEntropy_approx_of_zero`, `Papers.arxiv_1307_0664.exists_modifiedEntropy_approx_of_pos`, `Papers.arxiv_1307_0664.stability_modifiedEntropyOneDim` |
| Section 4 (Corollary 4.1, limits, Open Problems 4.2–4.3) | [`Corollaries.lean`](Papers/arxiv_1307_0664/Corollaries.lean) | `Papers.arxiv_1307_0664.modifiedEntropyExactSolution`, `Papers.arxiv_1307_0664.modifiedEntropySymmModel`, `Papers.arxiv_1307_0664.modifiedEntropyZeroSymmModel`, `Papers.arxiv_1307_0664.exists_nontrivial_approx_modifiedEntropyOneDim`, `Papers.arxiv_1307_0664.exists_modifiedEntropy_eq_of_ne_zero`, `Papers.arxiv_1307_0664.exists_modifiedEntropy_eq_of_zero`, `Papers.arxiv_1307_0664.general_solution_modifiedEntropyOneDim`, `Papers.arxiv_1307_0664.exists_isModifiedEntropyOneDim_approx_of_nonpos`, `Papers.arxiv_1307_0664.tendsto_modifiedEntropyCoeffC_atTop`, `Papers.arxiv_1307_0664.tendsto_modifiedEntropyCoeffD_atTop`, `Papers.arxiv_1307_0664.exists_unsymmetric_modifiedEntropyOneDim_approx`, `Papers.arxiv_1307_0664.exists_unsymmetric_modifiedEntropyVec_approx`, `Papers.arxiv_1307_0664.IsHyersUlamStableModifiedEntropyOneDim`, `Papers.arxiv_1307_0664.ModifiedEntropyPosParamGlobalStabilityProblem`, `Papers.arxiv_1307_0664.IsHyersUlamStableModifiedEntropyVec`, `Papers.arxiv_1307_0664.ModifiedEntropyVecGlobalStabilityProblem`, `Papers.arxiv_1307_0664.isHyersUlamStableModifiedEntropyOneDim_of_nonpos`, `Papers.arxiv_1307_0664.isHyersUlamStableModifiedEntropyVec_one_rpow_of_nonpos` |
