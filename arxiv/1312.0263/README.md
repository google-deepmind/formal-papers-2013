# Communication-Efficient Algorithms For Distributed Optimization (`arXiv:1312.0263v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithmic derivations, convergence theorems, and distributed optimization reformulations of João F. C. Mota's doctoral dissertation *Communication-Efficient Algorithms For Distributed Optimization* (`arXiv:1312.0263v1`, submitted December 1, 2013).

## Formalization Notes

The notes below record statement and derivation discrepancies identified during the Lean 4 formalization of João F. C. Mota, *Communication-Efficient Algorithms For Distributed Optimization* (`arXiv:1312.0263v1`, submitted 2013-12-01). Each item refers strictly to active compiled source text, provides a compiling Lean 4 counterexample on canonical carriers satisfying the paper's standing assumptions, and points to the amended theorem proved under standard Lean axioms.

---

### 1. Dual Attainment and KKT Qualification in Multi-Block ADMM Convergence (Chapter 2, Theorem 2.1)

- **Source location**: `02-MainMatter/relatedWork.tex`, lines 224–244 (Theorem 2.1, Eq. (2.27)).
- **Source statement**: Assumes that each $f_c : \mathbb{R}^{n_c} \to \mathbb{R} \cup \{+\infty\}$ is closed, proper, and convex, that the primal problem Eq. (2.21) is solvable, and that either (a) $C = 2$ with full-column-rank $A_1, A_2$ or (b) $C \ge 2$ with $\mu_c$-strongly convex $f_c$ and $0 < \rho < \min_c \frac{2\mu_c}{3(C-1)\sigma_{\max}^2(A_c)}$ (Eq. (2.27)), concluding convergence of $(x_1^k, \dots, x_C^k, \lambda^k)$ to $(x_1^\star, \dots, x_C^\star, \lambda^\star)$ where $\lambda^\star$ minimizes the dual objective $b^\top \lambda + \sum_{c=1}^C f_c^\star(-A_c^\top \lambda)$.
- **Note**: Primal solvability alone (even under $C = 2$, full-column-rank $A_c$, and $1$-strong convexity of every $f_c$) does not imply dual attainment or existence of a KKT multiplier when constraint qualification fails at the boundary of the effective domains; both cited proofs (Mota et al. 2011; Han and Yuan 2012) use a KKT saddle point $(x^\star, \lambda^\star)$.
- **Lean counterexample**: `Papers.arxiv_1312_0263.teo21_dualAttainment_counterexample` in `Papers/arxiv_1312_0263/GlobalClassAdmm.lean` (and `Optimization.exists_isMultiBlockMin_not_kkt_not_dualMin_fin2` in `PaperLib/Optimization/FirstOrder/HanYuanAdmm.lean`): on $C = 2$, $E_c = F = \mathbb{R}$, $b = 0$, $A_0 = \mathrm{id}$, $A_1 = -\mathrm{id}$, $f_0(u) = -\sqrt{u} + u^2/2$ on $[0, \infty)$ ($+\infty$ otherwise), and $f_1(u) = u^2/2$ on $(-\infty, 0]$ ($+\infty$ otherwise), all hypotheses of both Cases (a) and (b) hold and $(0, 0)$ is the unique primal minimizer, yet no dual minimizer $\lambda^\star$ and no KKT multiplier exist.
- **Amended Lean statements**: `Papers.arxiv_1312_0263.multiBlockAdmm_convergence_two`, `Papers.arxiv_1312_0263.multiBlockAdmm_convergence_strongConvex`, and `Papers.arxiv_1312_0263.multiBlockAdmm_convergence` in `Papers/arxiv_1312_0263/GlobalClassAdmm.lean` (with the explicit KKT qualification hypothesis `∃ lam₀, Optimization.IsMultiBlockKKT f A b xStar lam₀`).

---

### 2. Linear-Term Sign in the Column-Partition BPDN Dual Minimization (Chapter 3, Section 3.2)

- **Source location**: `02-MainMatter/globalClass.tex`, lines 327–344 (Eqs. (3.27)–(3.29)).
- **Source statement**: Converts the dual maximization Eq. (3.27) ($\max_\lambda b^\top \lambda + \inf_y (\dots) + \inf_x (\dots)$) into the minimization problems Eqs. (3.28)–(3.29) with $+b^\top \lambda$ and $+\frac{1}{P} b^\top \lambda$.
- **Note**: Converting $\max_\lambda g(\lambda)$ to $\min_\lambda (-g(\lambda))$ negates $+b^\top \lambda$ to $-b^\top \lambda$ (and $-\frac{1}{P} b^\top \lambda$ per node), matching the Basis Pursuit dual Eq. (3.19) and Reversed Lasso dual Eq. (3.37).
- **Lean counterexample**: `Papers.arxiv_1312_0263.bpdn_dual_sign_counterexample` in `Papers/arxiv_1312_0263/SparseDuality.lean`: on an underdetermined ($m = 1 < 2 = n$), full-row-rank $P = 2$-node system with $A_0 = [1]$, $A_1 = [0]$, $b = 2$, $\beta = 1 > 0$, and $\delta = 2 > 0$, the dual maximization Eq. (3.27) has unique maximizer $\lambda^\star = 5/2$, whereas the $+b^\top \lambda$ minimization objective has unique minimizer $-5/2$.
- **Amended Lean statements**: `Papers.arxiv_1312_0263.bpdnDualNodeObj`, `Papers.arxiv_1312_0263.bpdnDualMaxObj_eq_neg_sum`, and `Papers.arxiv_1312_0263.bpdn_weak_duality` in `Papers/arxiv_1312_0263/SparseDuality.lean`.

---

### 3. Ball-Constrained Quadratic Infimum in Column-Partition Reversed Lasso (Chapter 3, Section 3.2)

- **Source location**: `02-MainMatter/globalClass.tex`, lines 418–446 (Eqs. (3.35)–(3.37)).
- **Source statement**: Line 446 states that $\inf_{\|y\| \le \sigma} (\lambda^\top y + \frac{\delta}{4} \|y\|^2)$ in Eq. (3.35) has optimal value $(\delta/2)\sigma^2 - \sigma \|\lambda\|$, and Eqs. (3.36)–(3.37) drop the $\lambda$-independent constant to write $-\sigma \|\lambda\|$.
- **Note**: For $\delta > 0$ and $\sigma \ge 0$, the unconstrained minimizer $y = -(2/\delta)\lambda$ is feasible whenever $\|\lambda\| \le (\delta/2)\sigma$, yielding optimal value $-(1/\delta)\|\lambda\|^2$; only on the boundary regime $\|\lambda\| \ge (\delta/2)\sigma$ is the constraint active at $y = -(\sigma / \|\lambda\|)\lambda$, where the optimal value is $(\delta/4)\sigma^2 - \sigma \|\lambda\|$. Because the transition between the quadratic interior regime and the affine boundary regime depends on $\|\lambda\|$, replacing the infimum by $-\sigma \|\lambda\|$ changes the dual objective non-constantly on $\|\lambda\| < (\delta/2)\sigma$.
- **Lean counterexample**: `Papers.arxiv_1312_0263.reversedLasso_inner_inf_counterexample` in `Papers/arxiv_1312_0263/SparseDuality.lean`: for $\sigma = 1 > 0$, $\delta = 4 > 0$, and $\lambda = 1 \in \mathbb{R}$, the unique minimizer on $[-1, 1]$ is $y^\star = -1/2$ with minimum value $-1/4$, differing from $(\delta/2)\sigma^2 - \sigma|\lambda| = 1$, $(\delta/4)\sigma^2 - \sigma|\lambda| = 0$, and $-\sigma|\lambda| = -1$ (and differing non-constantly between $\lambda = 0$ and $\lambda = 1$).
- **Amended Lean statements**: `Papers.arxiv_1312_0263.ballQuadDualVal`, `Papers.arxiv_1312_0263.isLeast_closedBall_quadLinear`, `Papers.arxiv_1312_0263.iInf_closedBall_quadLinear`, `Papers.arxiv_1312_0263.reversedLassoDualMaxObj_eq_neg_sum`, and `Papers.arxiv_1312_0263.reversedLasso_weak_duality` in `Papers/arxiv_1312_0263/SparseDuality.lean`.

---

### 4. Separable Color-Block Strong Convexity Modulus and Hypotheses in Global-Class D-ADMM (Chapter 3, Theorem 3.6)

- **Source location**: `02-MainMatter/globalClass.tex`, lines 845–877 (Theorem 3.6, Eq. (3.55)).
- **Source statement**: Under Assumptions 3.1–3.4, asserts convergence of Algorithm 3 under either (a) $C = 2$ colors or (b) $\mu_p$-strongly convex $f_p$ and the multi-color stepsize bound $0 < \rho < \min_{c=1,\dots,C} \frac{2 \sum_{p \in \mathcal{C}_c} \mu_p}{3(C-1) \max_{p \in \mathcal{C}_c} D_p}$ (Eq. (3.55)), citing Nesterov (2004, Lemma 2.1.4) on line 870 to assert that the color-block objective $\sum_{p \in \mathcal{C}_c} f_p(x_p)$ is strongly convex with modulus $\sum_{p \in \mathcal{C}_c} \mu_p$.
- **Note**: Nesterov's Lemma 2.1.4 applies to a sum $\sum_p f_p(x)$ sharing a single variable $x$. Here, the color-block objective $(x_p)_{p \in \mathcal{C}_c} \mapsto \sum_{p \in \mathcal{C}_c} f_p(x_p)$ is a separable sum over independent block coordinates on the $\ell_2$ product space $\prod_{p \in \mathcal{C}_c} \mathbb{R}^n$, so its sharp strong convexity modulus is $\min_{p \in \mathcal{C}_c} \mu_p$ rather than $\sum_{p \in \mathcal{C}_c} \mu_p$ whenever $|\mathcal{C}_c| \ge 2$, giving the repaired stepsize bound $0 < \rho < \min_{c=1,\dots,C} \frac{2 \min_{p \in \mathcal{C}_c} \mu_p}{3(C-1) \max_{p \in \mathcal{C}_c} D_p}$. In addition, because the proof reduces Algorithm 3 to Theorem 2.1 (see Note 1), both parts (a) and (b) inherit the primal KKT qualification `IsGlobalKKT f xStar` (existence of subgradients $g_p \in \partial f_p(x^\star)$ summing to $0$, lifted via `exists_multiBlockKKT_of_isGlobalKKT`) and require $|\mathcal{V}| \ge 2$ (`2 ≤ Fintype.card V`) so that every vertex in the connected network has positive degree $D_p \ge 1$ for Algorithm 3's neighbor averages and proximal stepsizes $\tau_p = 1/(\rho D_p)$.
- **Lean counterexample**: `Papers.arxiv_1312_0263.globalBlockObj_strongConvex_sum_counterexample` in `Papers/arxiv_1312_0263/GlobalClassAdmm.lean`: on both the connected 2-colored path $P_3$ and a connected 4-node 3-colored graph ($|\mathcal{C}_0| = 2$) with $f_p(x) = x^2/2$ ($\mu_p = 1$), the color-$0$ block objective is $1$-strongly convex and not $2$-strongly convex.
- **Amended Lean statements**: `Papers.arxiv_1312_0263.globalBlockObj_isStrongConvexEReal_inf`, `Papers.arxiv_1312_0263.dadmm_global_convergence_strongConvex`, and `Papers.arxiv_1312_0263.dadmm_global_convergence` in `Papers/arxiv_1312_0263/GlobalClassAdmm.lean`.

---

### 5. Oriented-Edge Multiplier Double Sign in Row-Partition Reversed Lasso and Coupled NUM Duals (Chapter 4, Section 4.2)

- **Source location**: `02-MainMatter/partialClass.tex`, lines 320–323 (Eq. (4.10)) and lines 476–487 (Eq. (4.15)).
- **Source statement**: Extends oriented-edge multipliers ($i < j$) skew-symmetrically via $\lambda_{ij} = -\lambda_{ji}$ for $i > j$ while also multiplying by $\mathrm{sign}(p - j)$ in Eq. (4.10) and $\mathrm{sign}(j - p)$ in Eq. (4.15).
- **Note**: Skew-symmetric extension $\lambda_{pj} = -\lambda_{jp}$ already accounts for edge orientation ($\sum_{(i,j) \in \mathcal{E}} \lambda_{ij}^\top (x_i - x_j) = \sum_{p=1}^P \sum_{j \in \mathcal{N}_p} \lambda_{pj}^\top x_p$). Multiplying $\lambda_{pj}$ by $\mathrm{sign}(p - j)$ or $\mathrm{sign}(j - p)$ makes the factor symmetric in $(p, j)$, producing $\mp \sum_{(i,j) \in \mathcal{E}} \lambda_{ij}^\top (x_i + x_j)$ instead of $\sum_{(i,j) \in \mathcal{E}} \lambda_{ij}^\top (x_i - x_j)$.
- **Lean counterexample**: `Papers.arxiv_1312_0263.edgeDual_doubleSign_counterexample` in `Papers/arxiv_1312_0263/NetworkApplications.lean`: on `⊤ : SimpleGraph (Fin 2)` with consensus vector $x = (1, 1)$ and $\lambda_{01} = 1$, $\sum_{(i,j) \in \mathcal{E}} \lambda_{ij}(x_i - x_j) = 0$, whereas the doubly-signed node sums evaluate to $+2$ and $-2$.
- **Amended Lean statements**: `Papers.arxiv_1312_0263.sum_orientedEdge_inner_eq`, `Papers.arxiv_1312_0263.reversedLassoRowDualNodeObj`, `Papers.arxiv_1312_0263.reversedLassoRow_weak_duality`, `Papers.arxiv_1312_0263.coupledNumDualNodeObj`, and `Papers.arxiv_1312_0263.coupledNum_weak_duality` in `Papers/arxiv_1312_0263/NetworkApplications.lean`.

---

### 6. Capacity-Multiplier Sign in the Coupled NUM Dual Objective (Chapter 4, Section 4.2)

- **Source location**: `02-MainMatter/partialClass.tex`, lines 468–482 (Eqs. (4.14)–(4.15)).
- **Source statement**: For maximizing $\sum_{p=1}^P U_p(x^{(p)})$ subject to $\sum_{p=1}^P g_p(x_p^{(p)}) \le c$ in Eq. (4.14), defines the dual node function $h_p$ of Eq. (4.15) on line 481 with $+\mu^\top g_p(x_p^{(p)}) - \frac{1}{P} \mu^\top c$ for $\mu \ge 0$.
- **Note**: For a maximization problem with inequality constraint $\sum_p g_p \le c$ and nonnegative multiplier $\mu \ge 0$, the Lagrangian upper bound is $\sum_p U_p + \mu^\top(c - \sum_p g_p) = \sum_p (U_p - \mu^\top g_p + \frac{1}{P}\mu^\top c)$; reversing the sign violates weak duality.
- **Lean counterexample**: `Papers.arxiv_1312_0263.coupledNum_muSign_counterexample` in `Papers/arxiv_1312_0263/NetworkApplications.lean`: on `⊤ : SimpleGraph (Fin 2)` with $S_p = \{0, 1\}$, strictly concave $U_p(y) = -y_p^2$, convex $g_p(t) = t$, $c = 2$, Slater-feasible $x = 0$ ($\sum_p g_p(0) = 0 < 2$, primal objective $0$), $\mu = 1 \ge 0$, and $\lambda = 0$, the written dual objective evaluates to $-3/2 < 0$, whereas the repaired dual objective evaluates to $5/2 \ge 0$.
- **Amended Lean statements**: `Papers.arxiv_1312_0263.coupledNumDualNodeObj` and `Papers.arxiv_1312_0263.coupledNum_weak_duality` in `Papers/arxiv_1312_0263/NetworkApplications.lean`.

---

### 7. Separable Color-Block Strong Convexity Modulus and KKT Qualification in Connected-Class ADMM (Chapter 4, Theorem 4.7)

- **Source location**: `02-MainMatter/partialClass.tex`, lines 1184–1229 (Theorem 4.7, Eq. (4.41)).
- **Source statement**: Under Assumptions 4.1–4.5 for a connected variable, asserts convergence of Algorithm 5 under either (a) $C = 2$ colors or (b) $\mu_p$-strongly convex $f_p$ and the multi-color stepsize bound $0 < \rho < \min_{c=1,\dots,C} \frac{2 \sum_{p \in \mathcal{C}_c} \mu_p}{3(C-1) \max_{p \in \mathcal{C}_c,\, l \in S_p} D_{p,l}}$ (Eq. (4.41)), writing $\sum_{p \in \mathcal{C}_c} \mu_p$ on line 1215 for the strong convexity modulus of the color-block objective $\sum_{p \in \mathcal{C}_c} f_p(x_{S_p}^{(p)})$.
- **Note**: As in Theorem 3.6(b), $\sum_{p \in \mathcal{C}_c} f_p(x_{S_p}^{(p)})$ is separable across distinct nodes $p \in \mathcal{C}_c$, so its product-space strong convexity modulus is $\min_{p \in \mathcal{C}_c} \mu_p$ rather than $\sum_{p \in \mathcal{C}_c} \mu_p$, yielding the repaired stepsize bound $0 < \rho < \min_{c=1,\dots,C} \frac{2 \min_{p \in \mathcal{C}_c} \mu_p}{3(C-1) \max_{p \in \mathcal{C}_c,\, l \in S_p} D_{p,l}}$. Furthermore, because the proof reduces Algorithm 5 to Theorem 2.1 (see Note 1), both parts (a) and (b) inherit the primal KKT qualification `IsConnectedClassKKT S f xStar` (existence of local subgradients summing to $0$ on every component $l$, lifted via `exists_isMultiBlockKKT_of_isConnectedClassKKT`). In part (a), Footnote 1's non-triviality condition $|\mathcal{V}_l| \ge 2$ (`2 ≤ (varNodes S l).card`) is made explicit (sharpness witnessed by `connBlockLinMap_not_injective_of_card_one`).
- **Lean counterexample**: `Papers.arxiv_1312_0263.connBlockObj_strongConvex_sum_counterexample` in `Papers/arxiv_1312_0263/ConnectedClassAdmm.lean`: on $P_3$ with non-global connected variable $S = [\{0\}, \{0, 1\}, \{1\}]$, $|\mathcal{C}_0| = 2$, and $f_p(u) = \|u\|^2/2$ ($\mu_p = 1$), the color-$0$ block objective is $1$-strongly convex and not $2$-strongly convex.
- **Amended Lean statements**: `Papers.arxiv_1312_0263.connBlockObj_isStrongConvexEReal`, `Papers.arxiv_1312_0263.cadmm_connected_convergence_strongConvex`, and `Papers.arxiv_1312_0263.cadmm_connected_convergence` in `Papers/arxiv_1312_0263/ConnectedClassAdmm.lean`.

---

### 8. Factor of 2 Between Oriented-Edge Sums and Node-Neighbor Sums (Appendix A.1, Lemma A.1(a))

- **Source location**: `03-BackMatter/derivationRelatedWork.tex`, lines 11–47 (Lemma A.1(a), Eqs. (A.1)–(A.2)).
- **Source statement**: With $(i, j) \in \mathcal{E}$ denoting oriented edges $i < j$ (line 9), states $\sum_{(i,j) \in \mathcal{E}} a_{ij} = \sum_{p=1}^P (\sum_{j \in \mathcal{N}_p,\, p < j} a_{pj} + \sum_{j \in \mathcal{N}_p,\, j < p} a_{jp})$ (Eq. (A.1)) and, for symmetric $a_{ij} = a_{ji}$, $\sum_{(i,j) \in \mathcal{E}} a_{ij} = \sum_{p=1}^P \sum_{j \in \mathcal{N}_p} a_{pj}$ (Eq. (A.2)).
- **Note**: Every oriented edge $(i, j) \in \mathcal{E}$ ($i < j$) contributes twice to the node-neighbor double sum (once at $p = i$ via $p < j$ and once at $p = j$ via $i < p$), so the right-hand side equals $2 \sum_{(i,j) \in \mathcal{E}} a_{ij}$.
- **Lean counterexample**: `Papers.arxiv_1312_0263.lemmaA1_part_a_counterexample` in `Papers/arxiv_1312_0263/GraphSetup.lean`: on `⊤ : SimpleGraph (Fin 2)` with constant symmetric weights $a_{ij} = 1$, $\sum_{(i,j) \in \mathcal{E}} a_{ij} = 1$ whereas both node-neighbor sums equal $2$.
- **Amended Lean statements**: `Papers.arxiv_1312_0263.two_mul_sum_orientedEdge_eq` and `Papers.arxiv_1312_0263.two_mul_sum_orientedEdge_eq_of_symm` in `Papers/arxiv_1312_0263/GraphSetup.lean`.

---

### 9. Penalty-Scaling Factor of 2 in the Augmented Lagrangian Derivation of Algorithm 2 (Appendix A.3)

- **Source location**: `03-BackMatter/derivationRelatedWork.tex`, lines 263 and 344–446 (Eqs. (A.8), (A.24), (A.26)–(A.27)).
- **Source statement**: Applies Eq. (A.2) without the factor of $1/2$ to rewrite the oriented-edge augmented Lagrangian term Eq. (A.24) into Eq. (A.26), doubling the edge term of Eq. (A.8) at penalty $\rho$ and deriving proximal parameter $\tau_p = \frac{1}{2\rho D_p}$ and dual step $\rho$.
- **Note**: Using the repaired factor of $1/2$ from Lemma A.1(a), the augmented Lagrangian Eq. (A.8) with penalty parameter $\rho$ has node stepsize $\frac{1}{\rho D_p}$ and dual step $\frac{\rho}{2}$; equivalently, Algorithm 2 as stated with parameter $\rho$ ($\tau_p = \frac{1}{2\rho D_p}$) coincides with 2-block ADMM applied to Eq. (A.8) at penalty parameter $2\rho$.
- **Lean counterexample**: `Papers.arxiv_1312_0263.zhu_augLag_factor_two_counterexample` in `Papers/arxiv_1312_0263/BaselineAdmm.lean`: on `⊤ : SimpleGraph (Fin 2)` with $\rho = 2$, $x = (1, 0)$, $z = 0$, $\lambda = 1$, and $\eta = -1$, the oriented-edge augmented Lagrangian term equals $2$ whereas the unscaled node-neighbor formula Eq. (A.26) evaluates to $4$.
- **Amended Lean statements**: `Papers.arxiv_1312_0263.zhuEdgeTerm_eq_sum_nodes`, `Papers.arxiv_1312_0263.isMinOn_zhuAugLag_x_iff`, `Papers.arxiv_1312_0263.zhuMu_dualUpdate`, and `Papers.arxiv_1312_0263.algZhu_eq_twoBlock_admm` in `Papers/arxiv_1312_0263/BaselineAdmm.lean`.

## Source & Attribution

- **Title**: *Communication-Efficient Algorithms For Distributed Optimization*
- **Author(s)**: João F. C. Mota
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1312.0263 (`arXiv:1312.0263v1`, submitted 2013-12-01); arXiv math.OC (2013)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every theorem, lemma, algorithm equivalence, and application derivation in this formalization is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `megatheorem` imports, and zero open-conjecture hypotheses.

- **Formalized mathematical content**: All compiled mathematical definitions, variable-classification predicates, assumptions, network identities, multi-block and 2-block ADMM reductions, node-decoupling lemmas, color-DAG self-coordination properties, exact LP/Basis-Pursuit regularization theorems, closed-form Fenchel conjugates and Lorentz-cone projections, cut-based 0–1 Steiner-tree integer linear programming equivalences, and convergence theorems across Chapters 1–4 and Appendices A–C of `arXiv:1312.0263v1` (`thesis.tex` input graph).
- **Experimental sections**: Empirical simulation plots and communication-step benchmark curves in Sections 3.4 and 4.4 (e.g., synthetic random-network curves) are numerical experiments rather than mathematical theorems; all mathematical subproblem derivations, closed-form proximal operators, Lorentz-cone projections, quadratic/queueing-delay network-flow models, and linear-quadratic D-MPC state-elimination formulas introduced in Sections 3.4 and 4.4 are formalized.
- **Statement discrepancies and formalization notes**: Nine compiled-source statement or derivation discrepancies — including KKT qualifications (`IsMultiBlockKKT` in Theorem 2.1, `IsGlobalKKT` in Theorem 3.6, and `IsConnectedClassKKT` in Theorem 4.7), separable color-block strong convexity moduli $\min_{p \in \mathcal{C}_c} \mu_p$ vs. $\sum_{p \in \mathcal{C}_c} \mu_p$ in Theorems 3.6(b) and 4.7(b), oriented-edge summation factors of $2$ in Appendix A.1 and Appendix A.3, and dual sign/infimum formulas in Sections 3.2 and 4.2 — are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`. Routine tacit conditions noted in the text itself — such as $|\mathcal{V}| \ge 2$ in both parts (a) and (b) of Theorem 3.6, $|\mathcal{V}_l| \ge 2$ from Footnote 1 of Theorem 4.7(a) (`connBlockLinMap_not_injective_of_card_one`), and the enlarged degree $D_{p,l}'$ in the closed-form Steiner-node update of Section 4.3.2 — are made explicit in the corresponding signatures.

## Reusable `PaperLib` Foundations

General, paper-independent optimization theory extracted for shared reuse:

- `PaperLib/Optimization/FirstOrder/MultiBlockAdmm.lean`: General Hilbert-space multi-block ADMM primal/dual/KKT theory, Gauss–Seidel block subproblems, subdifferential closedness, and 2-block ADMM global convergence under injectivity.
- `PaperLib/Optimization/FirstOrder/HanYuanAdmm.lean`: Han–Yuan Lyapunov potential, monotonic descent, and global convergence of strongly convex multi-block ADMM ($C \ge 2$), together with 2-block, 3-block, and KKT-necessity witnesses.
- `PaperLib/Optimization/LinearProgramming/ExactRegularization.lean`: Mangasarian–Meyer / Friedlander–Tseng exact convex and quadratic regularization of polyhedral linear and conic programs via Farkas duality, specialized to exact Tikhonov regularization of Basis Pursuit.

## Section-to-Module Mapping (`namespace Papers.arxiv_1312_0263`)

Exported via `Papers/arxiv-1312.0263.lean`:

| Source Section (`arXiv:1312.0263v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Ch. 1 (Section 1.3), Ch. 3.3 & 4.3 incidence matrices, Ch. 4.3.2 (Eq. (4.43)), App. A.1 (Lemma A.1) | `Papers/arxiv_1312_0263/GraphSetup.lean` | Variable classification (`IsGlobalVariable`, `IsStarShapedVariable`, `IsMixedVariable`, `IsConnectedVariable`, `IsNonConnectedVariable`), oriented incidence & color-block Laplacian Gram/norm/injectivity, amended Lemma A.1 network identities + counterexample, Steiner-tree subgraph enlargement (`enlargedVarSubgraph`, `enlargedConsensusEquiv`). |
| Ch. 2 (Algorithms 1 & 2), Ch. 4.2 (Algorithm 4), App. A.2, App. A.3, App. C | `Papers/arxiv_1312_0263/BaselineAdmm.lean` | Consensus reformulations, augmented Lagrangian decoupling, closed-form $z$-updates, antisymmetric dual invariants, and 2-block ADMM equivalence for the Schizas et al. (Algorithm 1), Zhu et al. (Algorithm 2, with penalty-scaling repair + counterexample), and Kekatos–Giannakis (Algorithm 4) distributed ADMM algorithms. |
| Ch. 2 (Theorem 2.1), Ch. 3.1 (Assumptions 3.1–3.4), Ch. 3.3 (Algorithm 3, Figure 3.2, Theorem 3.6) | `Papers/arxiv_1312_0263/GlobalClassAdmm.lean` | Theorem 2.1 multi-block ADMM convergence + dual-attainment counterexample; global-class edge/matrix reformulations, Algorithm 3 (D-ADMM) equivalence with color-block ADMM, acyclicity of the color-induced coordination digraph, Theorem 3.6 global convergence (bipartite and repaired strongly convex regimes) + counterexample and witnesses. |
| Ch. 3.2, Ch. 3.4, App. B | `Papers/arxiv_1312_0263/Conjugates.lean` | Closed-form Legendre–Fenchel conjugates of $\beta\|x\|_1 + (\delta/2)\|x\|^2$ (soft-thresholding) and $\beta\|x\|_2 + (\delta/2)\|x\|^2$ (block shrinkage), average consensus, BP/Reversed-Lasso proximal duals, and closed-form Lorentz second-order cone projection. |
| Ch. 3.2 (Subsection 3.2.2, Theorem 3.5 exact BP regularization) | `Papers/arxiv_1312_0263/SparseDuality.lean` | Row-partition equivalences for BP, BPDN, and Lasso; Theorem 3.5 exact Tikhonov regularization of Basis Pursuit (`basisPursuit_exactRegularization`); conic epigraph reductions and column-partition Lagrangian duals for BP, BPDN, Reversed Lasso, and Lasso (with BPDN sign and Reversed-Lasso ball-infimum repairs + counterexamples). |
| Ch. 3.2 (SVM), Ch. 4.2 & 4.4 (D-MPC, Power-Grid State Estimation) | `Papers/arxiv_1312_0263/PrimalApplications.lean` | Linear SVM hinge-slack elimination; nonlinear and linear-quadratic D-MPC formulations, star-shaped dependency proof, and explicit rollout state-elimination quadratic program; linearized power-grid state estimation. |
| Ch. 4.2 & 4.4 (Row-Partition Reversed Lasso, NUM, Coupled NUM, Network Flow) | `Papers/arxiv_1312_0263/NetworkApplications.lean` | Oriented-edge skew-symmetric/symmetric inner-product identities; row-partition Reversed Lasso and Coupled NUM duals (with sign repairs + counterexamples); logarithmic TCP NUM duality and bipartite star-shapedness; directed network flow recast, star-shapedness, conservation, and quadratic / Kleinrock M/M/1 delay arc costs. |
| Ch. 4.1 (Assumptions 4.1–4.5), Ch. 4.3.1 (Lemma 4.6, Algorithm 5, Theorem 4.7) | `Papers/arxiv_1312_0263/ConnectedClassAdmm.lean` | Connected-variable consensus equivalence, color-block incidence operators, Lemma 4.6 node decoupling, Algorithm 5 equivalence with color-block ADMM, specialization to D-ADMM on global variables, Theorem 4.7 convergence (bipartite and repaired strongly convex regimes) + counterexamples and non-global witnesses. |
| Ch. 4.3.2 (Eq. (4.42), Steiner tree problem) | `Papers/arxiv_1312_0263/SteinerTreeIlp.lean` | Separating cuts, cut-based 0–1 Steiner tree ILP, equivalence between cut feasibility and terminal reachability, equivalence between optimal ILP solutions and minimum-cost Steiner trees, and $\alpha$-approximation guarantees. |
| Ch. 4.3.2 (Assumption 4.8, Algorithm 6) | `Papers/arxiv_1312_0263/NonConnectedAdmm.lean` | Failure of unenlarged edge consensus on non-connected variables, Steiner-tree preprocessing (`steinerNodes`, `steinerCompSet`, `enlargedDepSet`), Algorithm 6, closed-form Steiner relay coordinate update, Kekatos adaptation, KKT lifting, bipartite global convergence, and $P_3$ non-connected mixed-variable witness. |
