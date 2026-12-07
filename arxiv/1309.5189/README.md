# Formalization of arXiv:1309.5189v2 — *On the Similarity of Tensors*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All source citations below refer to Pingzhi Yuan and Lihua You, *"On the similarity of Tensors"*,
`arXiv:1309.5189v2` (`main.tex`).

---

### 1. Remark 3.4 (`main.tex` lines 294–318, `arXiv:1309.5189v2`) — Transposed Second Rows in Displayed `2 × 2` Similarity Matrices

- **Compiled source statement**: To illustrate that Corollary 3.3 ($N(\mathbb{A}) = N(\mathbb{B})$ for similar tensors of order $m \ge 3$) does not extend to matrices ($m = 2$), Remark 3.4 sets
  $$P = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}, \quad Q = \begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix}, \quad A = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}, \quad B = P A Q = \begin{pmatrix} 1 & -1 \\ 1 & -1 \end{pmatrix},$$
  and writes: *"It is clear $P I Q = Q I P = I$, then the matrix $A$ and $B$ are similar, but $N(A) = 1 \ne N(B) = 4$."*
- **Note**: In the second rows of the printed matrices $P$ and $Q$, the entries $(0, 1)$ are transposed to $(1, 0)$. For the literally printed matrices over $\mathbb{C}$,
  $$P Q = \begin{pmatrix} 2 & -1 \\ 1 & -1 \end{pmatrix} \ne I_2 \quad \text{and} \quad P A Q = \begin{pmatrix} 1 & -1 \\ 0 & 0 \end{pmatrix} \ne B.$$
- **Lean counterexample (`Papers.arxiv_1309_5189.Applications`)**:
  - `Papers.arxiv_1309_5189.remark34_printed_mul_ne_one`: proves `remark34PrintedP * remark34PrintedQ ≠ 1` on `Matrix (Fin 2) (Fin 2) ℂ`.
  - `Papers.arxiv_1309_5189.remark34_printed_not_unitTensor_conj`: proves `matrixConj remark34PrintedP (Hypermatrix.unitTensor 2 (Fin 2)) remark34PrintedQ ≠ Hypermatrix.unitTensor 2 (Fin 2)`.
  - `Papers.arxiv_1309_5189.remark34_printed_conj_ne_matrixB`: proves `remark34PrintedP * remark34MatrixA * remark34PrintedQ ≠ remark34MatrixB`.
- **Sharp amended statement (`Papers.arxiv_1309_5189.Applications`)**: Restoring the intended unitriangular second rows
  $$P' = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \qquad Q' = \begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}$$
  gives $P' Q' = Q' P' = I_2$ (`Papers.arxiv_1309_5189.remark34_repaired_mul_eq_one`), $P' A Q' = B$ (`Papers.arxiv_1309_5189.remark34_repaired_conj_eq_matrixB`), and confirms that `Hypermatrix.ofMatrix remark34MatrixA` and `Hypermatrix.ofMatrix remark34MatrixB` are similar order-$2$, dimension-$2$ complex tensors with $N(A) = 1 \ne 4 = N(B)$ (`Papers.arxiv_1309_5189.remark34_isSimilar_and_nnz_ne`).

---

### 2. Post-Definition 3.5 Remark (`main.tex` line 332, `arXiv:1309.5189v2`) — `"Triangular"` Written in Place of `"Diagonal"`

- **Compiled source statement**: Definition 3.5 (lines 323–330) defines an order-$m \ge 3$, dimension-$n$ tensor $\mathbb{A}$ to be *upper triangular* if $a_{i_1 \dots i_m} = 0$ whenever $\min\{i_2, \dots, i_m\} < i_1$, *low triangular* if $a_{i_1 \dots i_m} = 0$ whenever $\max\{i_2, \dots, i_m\} > i_1$, *triangular* if $\mathbb{A}$ is **either** upper **or** low triangular (line 327), and *diagonal* if $a_{i_1 \dots i_m} = 0$ whenever $(i_1, i_2, \dots, i_m) \ne (i_1, \dots, i_1)$ (line 328). Immediately afterward, line 332 writes: *"Clearly, a triangular tensor is both an upper and a low triangular tensor."*
- **Note**: Because Definition 3.5 defines a triangular tensor via the disjunction (`IsUpperTriangular A ∨ IsLowerTriangular A`), a triangular tensor with a nonzero strict superdiagonal entry is upper triangular without being lower triangular; the conjunction of upper and lower triangularity characterizes **diagonal** tensors rather than general triangular tensors.
- **Lean counterexample (`Papers.arxiv_1309_5189.Applications`)**:
  - `Papers.arxiv_1309_5189.upperNotLowerTensor_isTriangular_not_both`: on $m = 3, n = 2$ over $\mathbb{C}$, the tensor `Papers.arxiv_1309_5189.upperNotLowerTensor` with single nonzero entry $a_{1, 2, 2} = 1$ (`![0, 1, 1] ↦ 1`) satisfies `IsTriangular upperNotLowerTensor` while `¬ (IsUpperTriangular upperNotLowerTensor ∧ IsLowerTriangular upperNotLowerTensor)`.
  - `Papers.arxiv_1309_5189.exists_isTriangular_not_upper_and_lower` and `Papers.arxiv_1309_5189.not_forall_isTriangular_imp_upper_and_lower`: establish the refutation for every order $m \ge 3$ and dimension $n \ge 2$ over $\mathbb{C}$.
- **Sharp amended statement (`Papers.arxiv_1309_5189.Applications`)**: Replacing *"a triangular tensor"* with *"a diagonal tensor"* yields the exact characterization `Papers.arxiv_1309_5189.isDiagonal_iff_isUpperTriangular_and_isLowerTriangular`: a tensor $\mathbb{A}$ over a linearly ordered index set is diagonal if and only if it is both upper triangular and lower triangular.

---

### Clerical Typographic Note

- **Definition 1.3 (`main.tex` line 113, `arXiv:1309.5189v2`)**: The displayed equation writes $\mathbb{B} = D^{-(m-1)} \mathbb{A} Q$ with an unbound $Q$ on the right in place of $D$. Both subsequent applications in the paper (line 222 in the proof of Theorem 2.7 and line 234 in the proof of Lemma 3.1), following Shao (2013, Definition 2.4), use the intended formula $\mathbb{B} = D^{1-m} \mathbb{A} D$, which is formalized in `Papers.arxiv_1309_5189.IsDiagSimilar`.

## Source & Attribution

- **Title**: *On the similarity of Tensors*
- **Authors**: Pingzhi Yuan and Lihua You
- **Copyright**: Copyright © 2013 Pingzhi Yuan and Lihua You (retained under the Creative Commons Attribution 3.0 Unported license)
- **Source**: [arXiv:1309.5189v2](https://arxiv.org/abs/1309.5189) (`arXiv:1309.5189v2`, submitted 2013-09-20; staged TeX `main.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Sections 5 and 6 of CC BY 3.0 ([legal code](https://creativecommons.org/licenses/by/3.0/legalcode)), the source work and this adapted formalization are provided "as-is" without warranties or representations of any kind.
- **Adaptation & Modification Notice**: This Lean 4 formalization ([`Papers/arxiv_1309_5189.lean`](Papers/arxiv_1309_5189/), [`Similarity.lean`](Papers/arxiv_1309_5189/Similarity.lean), [`Applications.lean`](Papers/arxiv_1309_5189/Applications.lean), [`README.md`](README.md)) is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of `arXiv:1309.5189v2` into Lean 4 (`v4.36.0`, `module` system). Two minor statement discrepancies in Section 3 (along with a clerical notation slip in Definition 1.3) are documented and repaired in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Coverage**: Every definition, proposition, lemma, theorem, corollary, concrete example, and mathematical remark in `arXiv:1309.5189v2` (`main.tex`, Sections 1–3) is formalized inside `namespace Papers.arxiv_1309_5189`, including the cited associativity of Shao's general tensor product, invertibility of similarity matrices for $m \ge 2$, H-eigenvalue invariance, the monomial-matrix characterization of $P \mathbb{I} Q = \mathbb{I}$ for $m \ge 3$, decomposition of tensor similarity into diagonal and permutational similarity, zero-nonzero pattern and nonzero-count invariants, real symmetric and distinct-eigenvalue matrix diagonalization contrasts, the full complex and real Jordan Canonical Form Theorem, and the non-extendability of Jordan canonical form to tensors of order $m \ge 3$ and dimension $n \ge 2$. Regarding the passing remark in Section 1 (line 102) on characteristic polynomials and spectra of similar tensors, since `arXiv:1309.5189v2` does not define a tensor characteristic polynomial, the formalization proves H-eigenvalue spectrum invariance (`Papers.arxiv_1309_5189.IsSimilar.isEigenvalue_iff`) for all $m \ge 2$ alongside matrix characteristic-polynomial/spectral compatibility at $m = 2$.
- **Shared library foundations**:
  - Order-$r$ hypermatrices `Hypermatrix r V R`, canonical tensors (`unitTensor`, `diagonalTensor`, `allOnesTensor`), contractions, Qi–Lim H-eigenpairs, and Shao's general product (`generalMul`, `generalMulTensor`) from [`PaperLib/LinearAlgebra/NonnegativeTensor/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/NonnegativeTensor/Basic.lean).
  - Order-$2$ matrix-to-hypermatrix embedding `Hypermatrix.ofMatrix` from [`PaperLib/Combinatorics/Hypergraph/EvenSpectralIndep.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/EvenSpectralIndep.lean).
  - Elementary Jordan blocks (`Matrix.elemJordanBlock`), block-diagonal Jordan matrices (`Matrix.jordanBlockMatrix`), existence over split and algebraically closed fields (`ℂ`) and over `ℝ` under real spectrum, and uniqueness up to block permutation in [`PaperLib/LinearAlgebra/Matrix/JordanForm/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/JordanForm/Basic.lean) and [`PaperLib/LinearAlgebra/Matrix/JordanForm/Canonical.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/JordanForm/Canonical.lean).

## Module Architecture

| Module | Lines | Mathematical Role |
|:--- | ---: |:--- |
| [`PaperLib/LinearAlgebra/Matrix/JordanForm/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/JordanForm/Basic.lean) | 757 | `Matrix.elemJordanBlock`, `Matrix.jordanBlockIndexEquiv`, `Matrix.jordanBlockMatrix`, upper triangularity, and shifted-power kernel nullity formulas |
| [`PaperLib/LinearAlgebra/Matrix/JordanForm/Canonical.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/JordanForm/Canonical.lean) | 769 | Jordan Canonical Form existence (`Splits`, `[IsAlgClosed K]`, `ℂ`, and `ℝ` with real complex eigenvalues), block-permutation uniqueness, and `2 × 2` sharpness witnesses |
| [`Similarity.lean`](Papers/arxiv_1309_5189/Similarity.lean) | 1,368 | Sections 1–2 (`namespace Papers.arxiv_1309_5189`): Pearson majorization matrix, Shao product associativity, `leftMulMatrix` / `rightMulMatrix` / `matrixConj`, Definitions 1.1–1.3, Proposition 1.4, H-eigenvalue invariance, Lemmas 2.1–2.2, Theorem 2.3, Remarks 2.4–2.6, $\mathbf{P}_n \subseteq \mathbb{P}_n$, and Theorem 2.7 |
| [`Applications.lean`](Papers/arxiv_1309_5189/Applications.lean) | 1,317 | Section 3 (`namespace Papers.arxiv_1309_5189`): `zeroPattern`, `nnz`, Lemma 3.1, Theorem 3.2, Corollary 3.3, Remark 3.4 (discrepancy check + repaired $m = 2$ witness), Definition 3.5 & line 332 discrepancy/repair, Corollary 3.6, Remark 3.7, Jordan canonical form bridges (Definition 3.8 & Theorem 3.9), Remark 3.10, and $m = 3, n = 3$ complex non-vacuity witness |
| [`../arxiv-1309.5189.lean`](Papers/arxiv_1309_5189/) | 120 | Pure-import umbrella module `Papers.arxiv_1309_5189` |

## Source-to-Lean Correspondence

All line numbers refer to `main.tex` (`arXiv:1309.5189v2`).

| Source Item (`main.tex`) | Lean Declaration(s) | Module | Notes |
|:--- |:--- |:--- |:--- |
| Order-$m$ tensor, Pearson majorization matrix $M(\mathbb{A})$, unit tensor $\mathbb{I}$ (lines 87–93) | `Hypermatrix`, `Hypermatrix.unitTensor`, `Hypermatrix.ofMatrix` (`EvenSpectralIndep`), `Papers.arxiv_1309_5189.toMatrix`, `Papers.arxiv_1309_5189.majorizationMatrix`, `Papers.arxiv_1309_5189.majorizationMatrix_unitTensor` | `Similarity` | General `[Fintype V]` / `Fin n` APIs |
| Shao's general product & associative law (lines 95–98) | `Hypermatrix.generalMulTensor`, `Papers.arxiv_1309_5189.generalMulTensor_assoc`, `Papers.arxiv_1309_5189.leftMulMatrix`, `Papers.arxiv_1309_5189.rightMulMatrix`, `Papers.arxiv_1309_5189.matrixConj`, `Papers.arxiv_1309_5189.leftMulMatrix_eq_generalMulTensor`, `Papers.arxiv_1309_5189.rightMulMatrix_eq_generalMulTensor` | `Similarity` | Exact entrywise agreement with Shao's general product |
| **Definition 1.1** (line 100) & equivalence / spectrum remarks (lines 102–103) | `Papers.arxiv_1309_5189.IsSimilar`, `Papers.arxiv_1309_5189.isSimilar_equivalence`, `Papers.arxiv_1309_5189.IsSimilar.isEigenvalue_iff` | `Similarity` | Equivalence relation and Qi–Lim H-eigenvalue invariance for $m \ge 2$ (paper mentions characteristic polynomials without defining a tensor charpoly; `Matrix.charpoly` applies at $m = 2$) |
| **Definition 1.2** (lines 106–109) | `Papers.arxiv_1309_5189.IsPermSimilar`, `Papers.arxiv_1309_5189.isPermSimilar_equivalence`, `Papers.arxiv_1309_5189.IsPermSimilar.isSimilar` | `Similarity` | $(P_\sigma)_{ij} = 1 \iff j = \sigma(i)$ |
| **Definition 1.3** (lines 111–113) | `Papers.arxiv_1309_5189.IsDiagSimilar`, `Papers.arxiv_1309_5189.isDiagSimilar_iff_exists_diagonal`, `Papers.arxiv_1309_5189.isDiagSimilar_equivalence`, `Papers.arxiv_1309_5189.IsDiagSimilar.isSimilar` | `Similarity` | Formalizes $\mathbb{B} = D^{1-m} \mathbb{A} D$; see `## Formalization Notes` |
| **Proposition 1.4** (lines 117–120) | `Papers.arxiv_1309_5189.isUnit_left_and_right_of_matrixConj_unitTensor_eq`, `Papers.arxiv_1309_5189.isUnit_left_and_right_of_matrixConj_unitTensor_eq_complex` | `Similarity` | Proved unconditionally for $m \ge 2$ |
| **Lemma 2.1** (lines 132–150) | `Papers.arxiv_1309_5189.rightMulMatrix_unitTensor_eq_zero_of_tail_ne`, `Papers.arxiv_1309_5189.mul_majorizationMatrix_rightMulMatrix_unitTensor`, `Papers.arxiv_1309_5189.lemma21_unitTensor_rightMul`, `Papers.arxiv_1309_5189.lemma21_unitTensor_rightMul_complex` | `Similarity` | Both parts (i) and (ii) for $m \ge 2$ |
| **Lemma 2.2** (lines 154–164) | `Papers.arxiv_1309_5189.row_subsingleton_of_rightMulMatrix_unitTensor_eq_zero`, `Papers.arxiv_1309_5189.card_row_ne_zero_le_one_of_rightMulMatrix_unitTensor_eq_zero`, `Papers.arxiv_1309_5189.ncard_row_ne_zero_le_one_of_rightMulMatrix_unitTensor_eq_zero_complex` | `Similarity` | At most one nonzero entry per row of $Q$ when $m \ge 3$ |
| **Theorem 2.3** (lines 168–185) & **Remark 2.6** (lines 211–212) | `Papers.arxiv_1309_5189.exists_perm_and_diag_of_matrixConj_unitTensor_eq`, `Papers.arxiv_1309_5189.exists_perm_and_diag_of_matrixConj_unitTensor_eq_complex`, `Papers.arxiv_1309_5189.matrixConj_unitTensor_eq_iff_exists_perm_and_diag` | `Similarity` | Monomial factorization $Q = D R_\sigma$, $P = R_\sigma^T (D^{-1})^{m-1}$ for all $n \in \mathbb{N}$ ($m \ge 3$) |
| **Remark 2.4** (lines 187–189) | `Papers.arxiv_1309_5189.right_mul_left_of_perm_and_diag`, `Papers.arxiv_1309_5189.left_mul_right_of_perm_and_diag`, `Papers.arxiv_1309_5189.isDiag_and_isUnit_right_mul_left_of_perm_and_diag`, `Papers.arxiv_1309_5189.isDiag_and_isUnit_left_mul_right_of_perm_and_diag`, `Papers.arxiv_1309_5189.matrixConj_unitTensor_two_eq_iff` | `Similarity` | $Q P = D^{2-m}$ and $P Q = R_\sigma^T D^{2-m} R_\sigma$ invertible diagonal; $m = 2 \iff P Q = Q P = I$ |
| **Remark 2.5** (lines 191–209) | `Papers.arxiv_1309_5189.matZeroPattern`, `Papers.arxiv_1309_5189.permMatrices`, `Papers.arxiv_1309_5189.permPatternMatrices`, `Papers.arxiv_1309_5189.permMatrices_subset_permPatternMatrices`, `Papers.arxiv_1309_5189.permExampleS`, `Papers.arxiv_1309_5189.patternExampleT`, `Papers.arxiv_1309_5189.mem_permPatternMatrices_of_matrixConj_unitTensor_eq` | `Similarity` | Includes $\mathbf{P}_n \subseteq \mathbb{P}_n$, $S \in \mathbf{P}_2$, $T \in \mathbb{P}_2 \setminus \mathbf{P}_2$, and $P, Q \in \mathbb{P}_n$ |
| **Theorem 2.7** (lines 214–224) | `Papers.arxiv_1309_5189.IsSimilar.exists_isDiagSimilar_and_isPermSimilar`, `Papers.arxiv_1309_5189.isSimilar_iff_exists_isDiagSimilar_and_isPermSimilar` | `Similarity` | Decomposition of similarity via diagonal and permutational similarity ($m \ge 3$) |
| Zero-nonzero pattern $Z(\mathbb{A})$, $Z(a)$ (line 227) & **Lemma 3.1** (lines 229–246) | `Papers.arxiv_1309_5189.zeroOneIndicator`, `Papers.arxiv_1309_5189.zeroPattern`, `Papers.arxiv_1309_5189.IsDiagSimilar.zeroPattern_eq`, `Papers.arxiv_1309_5189.zeroPattern_eq_of_isDiagSimilar_complex` | `Applications` | $Z(\mathbb{A}) = Z(\mathbb{B})$ under diagonal similarity |
| **Theorem 3.2** (lines 248–270) | `Papers.arxiv_1309_5189.IsPermSimilar.zeroPattern`, `Papers.arxiv_1309_5189.IsSimilar.isPermSimilar_zeroPattern`, `Papers.arxiv_1309_5189.isPermSimilar_zeroPattern_of_isSimilar_complex` | `Applications` | $Z(\mathbb{A})$ and $Z(\mathbb{B})$ permutationally similar ($m \ge 3$) |
| **Corollary 3.3** (lines 273–291) | `Papers.arxiv_1309_5189.nnz`, `Papers.arxiv_1309_5189.IsSimilar.nnz_eq`, `Papers.arxiv_1309_5189.nnz_eq_of_isSimilar_complex` | `Applications` | $N(\mathbb{A}) = N(\mathbb{B})$ under similarity ($m \ge 3$) |
| **Remark 3.4** (lines 294–318) | `Papers.arxiv_1309_5189.remark34_printed_mul_ne_one`, `Papers.arxiv_1309_5189.remark34_printed_conj_ne_matrixB`, `Papers.arxiv_1309_5189.remark34_isSimilar_and_nnz_ne` | `Applications` | Printed-matrix discrepancy check and repaired $2 \times 2$ witness ($N(A) = 1 \ne 4 = N(B)$); see `## Formalization Notes` |
| **Definition 3.5** (lines 323–332) | `Papers.arxiv_1309_5189.IsUpperTriangular`, `Papers.arxiv_1309_5189.IsLowerTriangular`, `Papers.arxiv_1309_5189.IsTriangular`, `Papers.arxiv_1309_5189.IsDiagonal`, `Papers.arxiv_1309_5189.isUpperTriangular_iff_inf'_lt`, `Papers.arxiv_1309_5189.isLowerTriangular_iff_lt_sup'`, `Papers.arxiv_1309_5189.exists_isTriangular_not_upper_and_lower`, `Papers.arxiv_1309_5189.isDiagonal_iff_isUpperTriangular_and_isLowerTriangular` | `Applications` | Includes refutation of literal line 332 and sharp diagonal equivalence; see `## Formalization Notes` |
| **Corollary 3.6** (lines 334–351) | `Papers.arxiv_1309_5189.IsSimilar.isDiagonal`, `Papers.arxiv_1309_5189.isDiagonal_of_isSimilar_complex` | `Applications` | Diagonal hypermatrices are closed under similarity for $m \ge 3$ |
| **Remark 3.7** (lines 354–359) | `Papers.arxiv_1309_5189.isSymm_exists_isDiag_conj_real`, `Papers.arxiv_1309_5189.exists_diagonal_conj_of_distinct_eigenvalues`, `Papers.arxiv_1309_5189.remark37_symm_similar_diagonal_not_isDiagonal`, `Papers.arxiv_1309_5189.remark37_distinct_eigs_similar_diagonal_not_isDiagonal` | `Applications` | Real symmetric and distinct-eigenvalue matrix diagonalization contrasts at $m = 2$ |
| **Definition 3.8** & **Theorem 3.9** (lines 361–389) | `Matrix.elemJordanBlock`, `Matrix.jordanBlockMatrix`, `Matrix.isUpperTriangular_jordanBlockMatrix`, `Matrix.jordanBlockMatrix_canonical_form_complex`, `Matrix.exists_jordanBlockMatrix_real_of_real_eigenvalues`, `Papers.arxiv_1309_5189.jordan_canonical_form_complex_tensor`, `Papers.arxiv_1309_5189.jordan_canonical_form_real_tensor_of_real_eigenvalues` | `JordanForm/{Basic,Canonical}`, `Applications` | Full complex & real Jordan Canonical Form Theorem and upper triangularity |
| **Remark 3.10** (lines 391–393) | `Papers.arxiv_1309_5189.nnz_lt_pow_of_isUpperTriangular`, `Papers.arxiv_1309_5189.not_exists_isUpperTriangular_isSimilar_allOnesTensor`, `Papers.arxiv_1309_5189.not_forall_exists_isUpperTriangular_isSimilar` | `Applications` | Non-extendability of Jordan canonical form to tensors ($m \ge 3, n \ge 2$) via Corollary 3.3 |

## Verification

Run from the repository root:

```bash
lake build --no-ansi -q PaperLib.LinearAlgebra.Matrix.JordanForm.Basic PaperLib.LinearAlgebra.Matrix.JordanForm.Canonical 'Papers.arxiv_1309_5189'
lake exe runLinter --no-build PaperLib.LinearAlgebra.Matrix.JordanForm.Basic PaperLib.LinearAlgebra.Matrix.JordanForm.Canonical 'Papers.arxiv_1309_5189'
lake exe module-system PaperLib.LinearAlgebra.Matrix.JordanForm.Basic PaperLib.LinearAlgebra.Matrix.JordanForm.Canonical 'Papers.arxiv_1309_5189'
lake exe axioms --module PaperLib.LinearAlgebra.Matrix.JordanForm.Basic
lake exe axioms --module PaperLib.LinearAlgebra.Matrix.JordanForm.Canonical
lake exe axioms --module 'Papers.arxiv_1309_5189'
```
