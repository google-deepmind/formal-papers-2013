# A Perturbed Sums of Squares Theorem for Polynomial Optimization and its Applications

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Masakazu Muramatsu, Hayato Waki, and Levent Tunçel**, *A Perturbed Sums of Squares Theorem for Polynomial Optimization and its Applications* (`arXiv:1304.0065v2`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero external megatheorems, and zero unproven conjecture hypotheses.

## Formalization Notes

All notes below refer to the compiled LaTeX source of **Masakazu Muramatsu, Hayato Waki, and Levent Tunçel**, *A Perturbed Sums of Squares Theorem for Polynomial Optimization and its Applications* (`arXiv:1304.0065v2`). Each substantive statement discrepancy is paired with a compiling counterexample in `namespace Papers.arxiv_1304_0065` under standard Lean axioms.

### 1. Inline Truncated Quadratic Module Order After Theorem 1 (`newSec2.tex:48-49`)

- **Source text (`arXiv:1304.0065v2`, `newSec2.tex:48-49`)**: Immediately following Theorem 1 (`newSec2.tex:26-39`), the discussion writes $-\psi_{\tilde{r}}(x) \in M_{\bar{r}}(f_1, \ldots, f_m)$ with $\bar{r} = \tilde{r} \max_j \deg(f_j)$.
- **Formalization note**: Since $-\psi_{\tilde{r}} = \sum_{j=1}^m f_j (1 - f_j / R_j)^{2\tilde{r}}$ pairs $f_j$ with a sum-of-squares multiplier of degree $2 \tilde{r} \deg(f_j)$, membership in $M_r(f_1, \ldots, f_m)$ requires $r_j = r - \lceil \deg(f_j) / 2 \rceil \ge \tilde{r} \deg(f_j)$, i.e., $r \ge \tilde{r} \deg(f_j) + \lceil \deg(f_j) / 2 \rceil$ for each $j$ (which matches Eq. (6) later in `newSec2.tex:158-161`).
- **Counterexample & amended statement (`AdaptiveSOS.lean`)**: On $n = m = 1$, $f(x) = x^2$, $f_1(x) = x$, $x^\ast = 0$ ($b = 1$), and $\tilde{r} = 1$, the inline formula gives $\bar{r} = 1$, whereas $-\psi_1(x) = x(1 - x)^2$ has degree $3 > 2 = 2\bar{r}$ and does not belong to $M_1(f_1)$ (`not_neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule_naive`). The sharp sufficient condition $r \ge \tilde{r}\deg(f_j) + \lceil \deg(f_j)/2 \rceil$ is formalized in `neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule` and `mem_inTruncatedQuadraticModule_add_smul_thetaBoxPoly`.

### 2. Running Intersection Display, Constraint Cover, and Quantifier Order in Correlative Sparsity (`newSec4.tex:96-142`, `appendix.tex:5-18`)

- **Source text (`arXiv:1304.0065v2`, `newSec4.tex:99, 108, 135-142` and `appendix.tex:5-18`)**:
  1. Line 99 displays the running intersection property as $\forall h \in \{1, \ldots, p - 1\},\, \exists t \in \{1, \ldots, p\},\, C_{h+1} \cap (C_1 \cup \cdots \cup C_h) \subsetneq C_t$ instead of the prefix condition $\exists t \in \{1, \ldots, h\},\, C_{h+1} \cap (C_1 \cup \cdots \cup C_h) \subseteq C_t$ of Grimm, Netzer, and Schweighofer (*Arch. Math.* 89, 2007, p. 401).
  2. Line 108 remarks that $\bigcup_{h=1}^p J_h = \{1, \ldots, m\}$ for $J_h = \{j : f_j \in \mathbb{R}[x_{C_h}]\}$, which holds automatically when $C_1, \ldots, C_p$ come from a maximal clique cover of the correlative sparsity graph, and must be assumed explicitly for an arbitrary RIP family.
  3. In Lemma 6 (`newSec4.tex:135-142`) and its proof via Lemma 14 (`appendix.tex:5-18`), the positive summands $g_h \in \mathbb{R}[x_{C_h}]$ depend on the order $r \ge \tilde{r}$ (since $F_r = f + \sum_{h=1}^p \psi_{r, h}$ varies with $r$), and Lemma 14 requires a Cartesian product domain $B = \prod_{i=1}^n S_i$ (satisfied by $B = [-b, b]^n$) rather than an arbitrary compact subset of $\mathbb{R}^n$ (Grimm–Netzer–Schweighofer 2007, Lemma 3).
- **Counterexamples & amended statements (`CorrelativeSparsity.lean`, `PaperLib/Optimization/SumOfSquares/RunningIntersection.lean`)**:
  - `not_correlativeSparse_perturbed_sos_of_paperLiteralRIP` constructs the three-clique family `![{0, 1, 3}, {1, 2, 4}, {0, 2, 5}]` on `Fin 6` containing a 3-cycle on `{0, 1, 2}` that satisfies `PaperLiteralRIP` yet refutes Theorem 5 (`newSec4.tex:120-125`), while `hasRunningIntersection_not_paperLiteralRIP_duplicate` shows `PaperLiteralRIP` also excludes repeated cliques.
  - `not_correlativeSparse_boxPenalty_pos_without_cover` shows positivity fails when a constraint is not supported in any $C_h$, and `forall_constr_mem_supported_of_clique_cover` proves the cover condition from clique covers of `correlativeSparsityGraph`.
  - `not_exists_r_indep_correlativeSparse_boxPenalty_decomp` proves that $r$-independent polynomials $g_h$ cannot satisfy $f = -\sum_h \psi_{r, h} + \sum_h g_h$ across all $r \ge \tilde{r}$ for nonconstant constraints, and `Optimization.SumOfSquares.not_exists_supported_pos_decomp_diagonal` refutes positive decomposition on a non-Cartesian compact diagonal.
  - The correlatively sparse theorems are proved under `Optimization.SumOfSquares.HasRunningIntersection` and explicit constraint-support covering (`exists_correlativeSparse_boxPenalty_decomp`, `correlativeSparse_perturbed_sos`, `correlativeSparse_perturbed_sos_of_clique_cover`).

### 3. Spectral-Radius Normalization Domain in Symmetric-Cone POP (`newSec4.tex:215-217`)

- **Source text (`arXiv:1304.0065v2`, `newSec4.tex:215-217`)**: In Subsection 4.3 (`newSec4.tex:202-233`), Eq. (24) (`newSec4.tex:213-218`) defines $M := \sup\{\text{maximum absolute eigenvalue of } G(x) : x \in \bar{K}\}$ over $\bar{K} = B \cap K$ rather than over the ambient box $B = [-b, b]^n$ (compare $R_j = \max_{x \in B} |f_j(x)|$ in `newSec2.tex:15` and Kojima–Muramatsu, *Math. Program.* 110, 2007, Lemma 4).
- **Counterexample & amended statement (`SymmetricCones.lean`)**: If $G(x)$ has a positive eigenvalue exceeding $2 M$ at an infeasible point $x \in B \setminus \bar{K}$, the corresponding spectral term $-\lambda_i(G(x))(1 - \lambda_i(G(x)) / M)^{2 r}$ diverges to $-\infty$ as $r \to \infty$. On $\mathcal{E} = \mathbb{R}^2$ (`DiagJordan 2`), $n = 1$, $f(x) = x^2$, $G(x) = (4 x + 1, -2 x)$, $x^\ast = 0$ ($b = 1$, $\bar{K} = [-1/4, 0]$), and $\rho = -1$, we have $M_{\bar{K}} = 1 > 0$, yet at $x = 1 \in [-1, 1]$ one obtains $(f - \rho + \psi_r)(1) = 2 - 5 \cdot 16^r + 2 \cdot 9^r < 0$ for every $r \ge 1$ (`not_symCone_perturbed_sos_truncMax`). Defining `symConeBoxMax G b` over `boxSet σ b` establishes Theorem 9 (`newSec4.tex:227-233`) in full generality (`symCone_perturbed_sos`).

### 4. Constant-Polynomial Degenerate Case ($d = 0$) When Dropping $K \subseteq B$ (`newSec4.tex:259-283`)

- **Source text (`arXiv:1304.0065v2`, `newSec4.tex:245, 259-260, 272-283`)**: Subsection 4.4 (`newSec4.tex:237-314`) sets $d = \max\{\deg(f), \deg(f_1), \ldots, \deg(f_m)\}$ and defines $\phi_{r, b}(x) = -\frac{(m+2)\gamma}{b^2} \sum_{i=1}^n (x_i / b)^{2 d (r + 1)} (b^2 - x_i^2)$. Under $K \subseteq B = [-b, b]^n$, Proposition 10 (`newSec4.tex:254-257`) holds unconditionally for this exact $d$ (`exists_global_pos_of_subset_box`). When $K \subseteq B$ is omitted (as in the remark at `newSec4.tex:259-260` and Theorem 12 at `newSec4.tex:272-283`), constant POPs with $n \ge 1$ and $d = 0$ become admissible, for which $2 d (r + 1) = 0$ yields $\phi_{r, b}(0) = -n(m + 2)\gamma < 0$ for all $r \in \mathbb{N}$ (compare Kim, Kojima, and Waki, *SIAM J. Optim.* 15, 2005, Lemma 3.2, where positive degree ensures $(x_i / b)^{2 d (r + 1)} \to 0$ inside $(-b, b)$).
- **Counterexample & amended statements (`AlternativePerturbation.lean`)**: For $n = m = 1$, $f = 1$, $f_1 = 1$ ($d = 0$), $x^\ast = 0$ ($b = 1$), $\gamma = 1$, and $\rho = 1/2$, all hypotheses of Theorem 12 hold on $K = \mathbb{R}$, yet $(f - \rho + \psi_r + \phi_{r, 1})(0) \le -5/2 < 0$ for every $r \in \mathbb{N}$ (`not_another_perturbed_sos_constant_pop`). Requiring $d \ge 1$ when $n \ge 1$ (in particular using `posPopMaxDegree f fConstr = max 1 (popMaxDegree f fConstr)`, which agrees with `popMaxDegree` on every nonconstant POP) yields Theorem 12 (`another_perturbed_sos`), while Theorem 13 (`newSec4.tex:310-314`) holds unconditionally with exact `d = popMaxDegree f fConstr` (`exists_expPerturbedSparseSOSOptVal_bounds`).

## Source & Attribution

- **Title**: *A Perturbed Sums of Squares Theorem for Polynomial Optimization and its Applications*
- **Author(s)**: Masakazu Muramatsu, Hayato Waki, Levent Tunçel
- **Copyright**: Copyright © 2013 Masakazu Muramatsu, Hayato Waki, Levent Tunçel (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1304.0065 (`arXiv:1304.0065v2`); DOI: https://doi.org/10.1080/10556788.2015.1052969; *Optimization Methods and Software*, 31(1), 134–156, 2016
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and analytic benchmark problem properties in `arXiv:1304.0065v2` (Sections 1–5 and Appendix A) are formalized inside `namespace Papers.arxiv_1304_0065` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the underlying Lasserre–Netzer hypercube perturbation theorem, Lasserre's global exponential perturbation theorem, Grimm–Netzer–Schweighofer running-intersection positive decomposition, and Euclidean Jordan symmetric-cone theory in `PaperLib/`:

- **Section 1 & Section 2 (`Defs.lean`, `AdaptiveSOS.lean`)**:
  - Polynomial optimization problems (`feasibleSet`, `popOptVal`, `IsPOPMinimizer`), truncated quadratic modules (`InTruncatedQuadraticModule`), Lasserre's SOS hierarchy (`lasserreSOSOptVal`), and Lasserre's Archimedean convergence theorem (`tendsto_lasserreSOSOptVal_of_isArchimedeanQuadraticModule`).
  - Coordinate-box truncation (`boxBound`, `boxSet`, `truncFeasibleSet`), polynomial box penalties (`boxPenaltyPoly`), the perturbed sum-of-squares theorem on hypercubes (`exists_boxPenalty_pos`, `perturbed_sos_box`, `perturbed_sos_of_isPOPMinimizer`), truncated quadratic module inclusion (`neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule`, `mem_inTruncatedQuadraticModule_add_smul_thetaBoxPoly`), and unit-coefficient SOS perturbations (`exists_unitCoeff_sos_perturbation`).
  - Perturbed sparse SOS relaxation (`perturbedSparseSOSOptVal`) and non-Archimedean two-sided approximation bounds $f^\ast - \varepsilon \le \hat{\rho}(\varepsilon, \tilde{r}, r) \le f^\ast + \varepsilon(n + 1)$ (`exists_perturbedSparseSOSOptVal_bounds`, `exists_perturbedSparseSOSOptVal_approx`).
  - Adaptive SOS relaxation (`adaptiveOrder`, `adaptiveSupportSet`, `adaptiveSOSOptVal`), comparison with Lasserre's relaxation (`adaptiveSOSOptVal_le_lasserreSOSOptVal`), and even-order redundancy $\rho^\ast(r) = \rho^\ast(r - 1)$ for quadratic optimization problems when $r$ is even (`adaptiveSOSOptVal_even_eq_pred`, `adaptiveSOSOptVal_qop_even_eq_pred`).
- **Section 3 & Section 5 Analytic Benchmarks (`Defs.lean`, `Benchmarks.lean`, `SymmetricCones.lean`)**:
  - Exact POP optimality certificate from $\varepsilon_{\mathrm{feas}} \ge 0$ and $\varepsilon_{\mathrm{obj}} = 0$ (`isPOPMinimizer_of_minFeasVal_nonneg_of_relObjError_eq_zero`) and relaxation comparison ratio (`relaxationRatio`).
  - Prestel–Delzell POP (Eq. (16), `newSec3.tex:57-66`): compactness of the feasible region, unique minimizer pair $(1/2, 1)$ and $(1, 1/2)$, optimal value $-3/2$, non-Archimedeanness of the quadratic module, and exact infeasibility of all Lasserre and Adaptive SOS relaxations (`popOptVal_prestelDelzell`, `not_isArchimedeanQuadraticModule_prestelDelzell`, `lasserreSOSFeasibleSet_prestelDelzell_eq_empty`, `adaptiveSOSFeasibleSet_prestelDelzell_eq_empty`).
  - GLOBALLIB `st_e08` POP (Eq. (17), `newSec3.tex:92-101`): exact global minimizer $((\sqrt{6} - \sqrt{2})/8, (\sqrt{6} + \sqrt{2})/8)$ and optimal value $(3\sqrt{6} - \sqrt{2})/8$ (`isPOPMinimizer_stE08`, `popOptVal_stE08`).
  - Matrix copositivity equivalence over the standard simplex (`isCopositive_iff_popOptVal_nonneg`), BoxQP global minimizer attainment (`exists_isPOPMinimizer_boxQP`), bilinear matrix inequality eigenvalue problem (BMIEP) symmetric-cone formulation and minimizer attainment (`bmiSlackPoly`, `exists_mem_bmiFeasibleSet_eq_bmiOptVal`), and negated-square reformulation of equality-constrained POPs (`feasibleSet_neg_sq_eq_eqFeasibleSet`). Empirical solver runtime and floating-point iteration tables for SeDuMi 1.3 and SDPT3 4.0 in Section 3 are computational observations and are outside the deductive formalization scope.
- **Section 4 & Appendix A Extensions (`CorrelativeSparsity.lean`, `SymmetricCones.lean`, `AlternativePerturbation.lean`)**:
  - Sums of squares of rational polynomials (`ratBoxPenaltyFun`, `exists_ratBoxPenaltyFun_pos`) and the quartic degree-reduction identity (`ratBoxPenaltyFun_quartic_example`).
  - Correlative sparsity graph, Waki's sparse SOS hierarchy (`wakiSparseSOSOptVal_le_lasserreSOSOptVal`), Grimm–Netzer–Schweighofer positive decomposition on Cartesian boxes (`grimm_netzer_schweighofer_box_decomp`, recalling `Optimization.SumOfSquares.exists_supported_pos_decomp_box`), Lasserre–Netzer hypercube perturbation (`lasserre_netzer_unitBox_sos`, recalling `Optimization.SumOfSquares.exists_isSumSq_add_smul_thetaBoxUnitPoly`), modified Grimm–Netzer–Schweighofer penalty decomposition (`exists_correlativeSparse_boxPenalty_decomp`), and the correlatively sparse perturbed SOS theorem (`correlativeSparse_perturbed_sos`).
  - Symmetric-cone POPs over finite-dimensional Euclidean Jordan algebras (`symConeFeasibleSet`, `symConeOptVal`), specialization bridges to nonnegative orthants (`diagJordanPoly`) and symmetric positive semidefinite matrices (`SymmMatrix`), and the symmetric-cone perturbed SOS theorem (`symCone_perturbed_sos`).
  - Kim–Kojima–Waki growth bounds (`IsKimKojimaWakiBound`, `exists_isKimKojimaWakiBound`), global positivity on $\mathbb{R}^n$ (`exists_global_pos_of_subset_box`, `exists_global_pos_of_pos_on_truncFeasibleSet`), Lasserre's global exponential perturbation theorem (`lasserre_exp_perturbed_sos`), the exponential-perturbed SOS theorem (`another_perturbed_sos`), and two-sided bounds $f^\ast - \varepsilon \le \eta(\varepsilon, \tilde{r}, r) \le f^\ast + \varepsilon n e^{b^2}$ (`exists_expPerturbedSparseSOSOptVal_bounds`).

## TeX-to-Lean Correspondence

| Compiled TeX Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| Eq. (1) (POP) | `newSec1.tex:4-11` | `Papers.arxiv_1304_0065.feasibleSet`, `Papers.arxiv_1304_0065.popOptVal` |
| Eq. (2) (Lasserre SOS) | `newSec1.tex:39-44` | `Papers.arxiv_1304_0065.lasserreSOSFeasibleSet`, `Papers.arxiv_1304_0065.lasserreSOSOptVal` |
| Theorem 1 | `newSec2.tex:26-39` | `Papers.arxiv_1304_0065.perturbed_sos_box`, `Papers.arxiv_1304_0065.perturbed_sos_of_isPOPMinimizer` |
| Eqs. (3)–(4) (Unit-coeff perturbation) | `newSec2.tex:67-84` | `Papers.arxiv_1304_0065.exists_unitCoeff_sos_perturbation` |
| Eq. (5) (Perturbed sparse SOS) | `newSec2.tex:137-146` | `Papers.arxiv_1304_0065.perturbedSparseSOSFeasibleSet`, `Papers.arxiv_1304_0065.perturbedSparseSOSOptVal` |
| Theorem 2 | `newSec2.tex:149-154` | `Papers.arxiv_1304_0065.exists_perturbedSparseSOSOptVal_bounds`, `Papers.arxiv_1304_0065.exists_perturbedSparseSOSOptVal_approx` |
| Eq. (6) (Sharp order condition) | `newSec2.tex:158-161` | `Papers.arxiv_1304_0065.neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule` |
| Eq. (8) (Intermediate SDP relaxation) | `newSec2.tex:173-181` | `Papers.arxiv_1304_0065.perturbedLasserreFeasibleSet`, `Papers.arxiv_1304_0065.perturbedSparseSOSFeasibleSet_subset_perturbedLasserreFeasibleSet` |
| Eq. (9) (Adaptive SOS relaxation) | `newSec2.tex:294-303` | `Papers.arxiv_1304_0065.adaptiveSOSFeasibleSet`, `Papers.arxiv_1304_0065.adaptiveSOSOptVal` |
| Eq. (10), Eqs. (11) & (13), Proposition 3 | `newSec2.tex:311-348` | `Papers.arxiv_1304_0065.adaptiveSOSOptVal_even_eq_pred`, `Papers.arxiv_1304_0065.adaptiveSOSOptVal_qop_even_eq_pred` |
| Eq. (15) (Relaxation ratio) | `newSec3.tex:37-40` | `Papers.arxiv_1304_0065.relaxationRatio` |
| Eq. (16) (Prestel–Delzell POP) | `newSec3.tex:57-66` | `Papers.arxiv_1304_0065.popOptVal_prestelDelzell`, `Papers.arxiv_1304_0065.not_isArchimedeanQuadraticModule_prestelDelzell` |
| Eq. (17) (`st_e08` POP) | `newSec3.tex:92-101` | `Papers.arxiv_1304_0065.isPOPMinimizer_stE08`, `Papers.arxiv_1304_0065.popOptVal_stE08` |
| Eq. (18) (Copositivity POP) | `newSec3.tex:119-125` | `Papers.arxiv_1304_0065.isCopositive_iff_popOptVal_nonneg` |
| Eq. (19) (BoxQP) | `newSec3.tex:148-153` | `Papers.arxiv_1304_0065.exists_isPOPMinimizer_boxQP` |
| Eq. (20) (BMIEP) | `newSec3.tex:274-281` | `Papers.arxiv_1304_0065.bmiSlackPoly`, `Papers.arxiv_1304_0065.exists_mem_bmiFeasibleSet_eq_bmiOptVal` |
| Corollary 4 | `newSec4.tex:10-13` | `Papers.arxiv_1304_0065.exists_ratBoxPenaltyFun_pos` |
| Eq. (21) (Waki sparse SOS) | `newSec4.tex:54-61` | `Papers.arxiv_1304_0065.wakiSparseSOSFeasibleSet`, `Papers.arxiv_1304_0065.wakiSparseSOSOptVal_le_lasserreSOSOptVal` |
| Theorem 5, Eq. (22) | `newSec4.tex:120-125` | `Papers.arxiv_1304_0065.correlativeSparse_perturbed_sos`, `Papers.arxiv_1304_0065.correlativeSparse_perturbed_sos_of_isPOPMinimizer` |
| Lemma 6, Remark 7 | `newSec4.tex:135-149` | `Papers.arxiv_1304_0065.exists_correlativeSparse_boxPenalty_decomp`, `Papers.arxiv_1304_0065.not_exists_r_indep_correlativeSparse_boxPenalty_decomp` |
| Lemma 8 (Lasserre–Netzer 2007, Cor. 3.3) | `newSec4.tex:151-156` | `Papers.arxiv_1304_0065.lasserre_netzer_unitBox_sos`, `Optimization.SumOfSquares.exists_isSumSq_add_smul_thetaBoxUnitPoly` |
| Eqs. (23)–(24), Theorem 9 | `newSec4.tex:205-233` | `Papers.arxiv_1304_0065.symConeBoxMax`, `Papers.arxiv_1304_0065.symCone_perturbed_sos` |
| Proposition 10 | `newSec4.tex:254-257` | `Papers.arxiv_1304_0065.exists_global_pos_of_subset_box` |
| Theorem 11 (Lasserre 2006, Thm. 4.1(iii)) | `newSec4.tex:262-268` | `Papers.arxiv_1304_0065.lasserre_exp_perturbed_sos` |
| Theorem 12, Eq. (25) | `newSec4.tex:272-292` | `Papers.arxiv_1304_0065.another_perturbed_sos`, `Papers.arxiv_1304_0065.expPerturbedSparseSOSOptVal` |
| Theorem 13 | `newSec4.tex:310-314` | `Papers.arxiv_1304_0065.exists_expPerturbedSparseSOSOptVal_bounds`, `Papers.arxiv_1304_0065.exists_expPerturbedSparseSOSOptVal_approx` |
| Eq. (26) (Equality-constrained POP) | `newSec5.tex:11-23` | `Papers.arxiv_1304_0065.feasibleSet_neg_sq_eq_eqFeasibleSet` |
| Lemma 14 (Grimm–Netzer–Schweighofer 2007, Lem. 3) | `appendix.tex:5-10` | `Papers.arxiv_1304_0065.grimm_netzer_schweighofer_box_decomp`, `Optimization.SumOfSquares.exists_supported_pos_decomp_box` |

## Module Map

- `Papers/arxiv_1304_0065/Defs.lean`: core POP, box penalty, Lasserre/Adaptive SOS hierarchies, and optimality criteria.
- `Papers/arxiv_1304_0065/AdaptiveSOS.lean`: perturbed box SOS theorem, approximation bounds, and quadratic even-order redundancy.
- `Papers/arxiv_1304_0065/Benchmarks.lean`: Prestel–Delzell, `st_e08`, copositivity, BoxQP, and equality-constrained POPs.
- `Papers/arxiv_1304_0065/CorrelativeSparsity.lean`: rational penalties, Waki's sparse SOS relaxation, and correlatively sparse perturbed SOS.
- `Papers/arxiv_1304_0065/SymmetricCones.lean`: Euclidean Jordan polynomials, symmetric-cone POPs, BMIEP, and symmetric-cone perturbed SOS.
- `Papers/arxiv_1304_0065/AlternativePerturbation.lean`: Kim–Kojima–Waki global positivity and exponential-perturbed sparse SOS bounds.
- `## Formalization Notes`: statement discrepancies and formalization notes with compiling counterexamples.
