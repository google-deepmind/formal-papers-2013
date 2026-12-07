# Positive Integer Powers of Symmetric `(0,1)`-Heptadiagonal Matrix

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the symmetric $(0,1)$-heptadiagonal matrix determinants, Chebyshev-II
spectral theory, diagonalization, and positive integer power formulas.

## Source & Attribution

- **Title**: *Positive integer powers of symmetric $(0,1)$-Heptadiagonal matrix*
- **Authors**: Murat Gubes and Durmus Bozkurt
- **Copyright**: Copyright © 2013–2014 Murat Gubes and Durmus Bozkurt (retained under the license
  below)
- **Source**: `https://arxiv.org/abs/1312.5238` (`arXiv:1312.5238v2`, staged LaTeX source in
  `main.tex`, submitted `2013-12-18`, revised `2014-07-18`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`),
  `https://creativecommons.org/licenses/by/3.0/` (legal code:
  `https://creativecommons.org/licenses/by/3.0/legalcode`)
- **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties
  (see Sections 5 and 6 of `https://creativecommons.org/licenses/by/3.0/legalcode`).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1312_5238/` (and
  `Papers/arxiv_1312_5238.lean`) along with `README.md` are an AI-generated
  formalization adapted from the source preprint, translating its definitions, theorems, proofs,
  and numerical examples into Lean 4 and documenting local statement adjustments in Sections 1–3.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Axioms

All formalizable results across Sections 1–3 of `main.tex` are proved under standard Lean axioms,
with zero `sorry`s and no additional axioms or external theorem assumptions.

## Axioms

General reusable theory for symmetric $(0,1)$-tridiagonal Toeplitz matrices, discrete sine
orthogonality, and Chebyshev-II diagonalization lives in
`PaperLib.LinearAlgebra.Matrix.TridiagonalToeplitz`
(`PaperLib/LinearAlgebra/Matrix/TridiagonalToeplitz.lean`).

## Formalization Notes

The notes below record the local statement adjustments and convention clarifications encountered
while formalizing the compiled manuscript `main.tex` (header revision date `July 18, 2014`) of
Murat Gubes and Durmus Bozkurt, *Positive integer powers of symmetric `(0,1)`-Heptadiagonal
matrix* (`arXiv:1312.5238`), together with their adjusted formulations in
`Papers/arxiv_1312_5238/MatrixSpec.lean`, `Papers/arxiv_1312_5238/Powers.lean`, and
`Papers/arxiv_1312_5238/Examples.lean`, and compiling counterexamples in
`Papers/arxiv_1312_5238/Errata.lean`.

### 1. Weight Index in Rows 5–6 of Displayed $P^{-1}$ (Equation (2.12))

- **Source location**: Section 2, Equation (2.12) (`main.tex`, lines 536–537).
- **Note**: In the rightmost three-column block of the displayed matrix $P^{-1}$ in Equation (2.12),
  the second and third rows of the second $3 \times 3$ row-block (1-indexed rows $5$ and $6$)
  print the weight $h_1$ instead of $h_2$:
  $h_1 U_{\frac{n-3}{3}}(\frac{\lambda_2}{2})$ in place of
  $h_2 U_{\frac{n-3}{3}}(\frac{\lambda_2}{2})$. The column definitions in Equations (2.10) and
  (2.11) (`main.tex`, lines 476 and 494) correctly specify $h_2$ in these entries.
- **Counterexample (`Errata.lean`)**:
  - `Papers.arxiv_1312_5238.heptaPInvLiteral` transcribes Equation (2.12) literally.
  - `Papers.arxiv_1312_5238.heptaPInvLiteral_two_entry_ne` proves at $n = 6$ ($M = 2$) that the
    literal $(4, 4)$ entry (1-indexed $(5, 5)$) equals $-1/2$, whereas the true inverse entry in
    `Papers.arxiv_1312_5238.heptaPInv` is $1/2$.
  - `Papers.arxiv_1312_5238.heptaP_mul_heptaPInvLiteral_two_ne_one` and
    `Papers.arxiv_1312_5238.heptaPInvLiteral_mul_heptaP_two_ne_one` prove
    `heptaP 2 * heptaPInvLiteral 2 ≠ 1` and `heptaPInvLiteral 2 * heptaP 2 ≠ 1`, and
    `Papers.arxiv_1312_5238.heptaP_mul_heptaPInvLiteral_ne_one` and
    `Papers.arxiv_1312_5238.heptaPInvLiteral_mul_heptaP_ne_one` extend this disproof to every
    $M \ge 2$ ($n \ge 6$).
- **Amended formalization (`Powers.lean`)**: `Papers.arxiv_1312_5238.heptaPInv` uses
  $h_{i/3 + 1}$ consistently with Equations (2.10)–(2.11), and
  `Papers.arxiv_1312_5238.heptaPInv_mul_heptaP` and
  `Papers.arxiv_1312_5238.heptaP_mul_heptaPInv` prove $P^{-1} P = I$ and $P P^{-1} = I$ for
  all $M$.

### 2. Omitted Congruence Guard $i \equiv j \pmod{3}$ in Equations (2.15) and (2.16)

- **Source location**: Section 2, Equations (2.15) and (2.16), and the unnumbered definitions of
  $\delta_{ij}, \sigma_{ij}$ (`main.tex`, lines 579–628).
- **Note**: Equations (2.15) and (2.16) give a formula for $\{H^m\}_{i,j}$ without restricting
  $(i, j)$ to $i \equiv j \pmod{3}$ (whereas all entries with $i \not\equiv j \pmod{3}$ vanish, as
  noted in Section 3: *"and also other components are zero"*). When $i \not\equiv j \pmod{3}$, none
  of $(i - \delta_{ij})/3$, $(j - \delta_{ij})/3$, or $(n - \sigma_{ij})/3$ is an integer, and even
  under integer division the right-hand sum does not vanish in general.
- **Counterexample (`Errata.lean`)**:
  - `Papers.arxiv_1312_5238.heptaPow_off_block_not_dvd` proves at 1-indexed $(i_1, j_1) = (4, 5)$
    that $\delta_{4,5} = 3$, $\sigma_{4,5} = 4$, and $3$ divides none of $4 - \delta_{4,5}$,
    $5 - \delta_{4,5}$, $6 - \sigma_{4,5}$, or $9 - \sigma_{4,5}$ over $\mathbb{Z}$.
  - `Papers.arxiv_1312_5238.heptaPowSumEven_six_off_block_ne` proves at $n = 6$ ($M = 2$),
    $m = 1$, and $(i, j) = (3, 4)$ that
    $((H_6)^1)_{3,4} = 0 \ne 1 = \mathrm{heptaPowSumEven}\ 2\ 1\ 3\ 4$.
  - `Papers.arxiv_1312_5238.heptaPowSumOdd_nine_off_block_ne` proves at $n = 9$ ($M = 3$),
    $m = 2$, and $(i, j) = (3, 4)$ that
    $((H_9)^2)_{3,4} = 0 \ne 1 = \mathrm{heptaPowSumOdd}\ 3\ 2\ 3\ 4$.
- **Amended formalization (`Powers.lean`)**: `Papers.arxiv_1312_5238.heptaDiag_pow_apply_odd` and
  `Papers.arxiv_1312_5238.heptaDiag_pow_apply_even` state the entrywise formulas guarded by
  `if (i : ℕ) % 3 = (j : ℕ) % 3 then ... else 0`.

### 3. Open-Interval Domain of Trigonometric $U_n(x)$ Formula (Equation (1.10))

- **Source location**: Section 1, Equation (1.10) (`main.tex`, lines 193–196).
- **Note**: Equation (1.10) writes $U_n(x) = \sin((n + 1)\arccos x) / \sin(\arccos x)$ for
  $-1 \le x \le 1$, where the endpoints $x = \pm 1$ yield $\sin(\arccos(\pm 1)) = 0$.
- **Amended formalization (`MatrixSpec.lean`)**:
  `Papers.arxiv_1312_5238.chebyshevU_eval_eq_sin_div_sin_arccos` states the trigonometric
  representation of $U_n(x)$ on the open interval $(-1, 1)$ where $\sin(\arccos x) \ne 0$.

### 4. Positive-Integer Scope $1 \le m$ in the Section 3 $n = 9$ Example

- **Source location**: Section 3, unnumbered $n = 9$ display for $a_{11}, a_{17}, a_{71}, a_{77}$
  (`main.tex`, lines 662–704).
- **Note**: In the $n = 9$ numerical example, $a_{11}$ and $a_{77}$ print
  $4\lambda_2^m (-1)^2 (\lambda_2^2 - 1)$, $a_{17}$ prints
  $4\lambda_2^m (-1)^2 (\lambda_2^2 - 1)^2$, and $a_{71}$ prints $4\lambda_2^m (-1)^2$ (with
  $(-1)^2$ rather than $(-1)^3$, which would affect $m = 0$). For all positive integers $m \ge 1$
  (matching the paper's title and standing convention), $\lambda_2 = 0$ implies $\lambda_2^m = 0$,
  so every printed $n = 9$ formula holds verbatim as formalized in
  `Papers/arxiv_1312_5238/Examples.lean`.

## Module Overview

Entry point: `Papers.arxiv_1312_5238` (`Papers/arxiv_1312_5238.lean`). All declarations live in
`namespace Papers.arxiv_1312_5238`.

| Module | Paper Section | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_1312_5238/MatrixSpec.lean` | Section 1 (Equations (1.1), (1.3)–(1.12)) | Definition and symmetry of `H_n`, Kronecker decoupling `H_{3M} ≅ T_M ⊗ I_3`, determinant identities `H_n(α) = (Δ_{n/3}(α))^3`, three-term recurrence, Chebyshev-II formulas, and complete real spectrum `λ_k = 2 cos (3 k π / (n + 3))`. |
| `Papers/arxiv_1312_5238/Powers.lean` | Section 2 (Equations (1.2), (2.1)–(2.16)) | Eigenvectors across all three mod-`3` classes, Jordan form `J`, transforming matrix `P`, equivalence of unified (Equation (2.13)) and piecewise odd-`M` (Equation (2.14)) weights, repaired inverse `P⁻¹`, `H^m = P J^m P⁻¹`, and repaired entrywise power formulas (Equations (2.15) and (2.16)). |
| `Papers/arxiv_1312_5238/Examples.lean` | Section 3 | Explicit eigenvalues and all closed-form block and off-block entries of `(H_6)^m` (`m : ℕ`) and `(H_9)^m` (`1 ≤ m`). |
| `Papers/arxiv_1312_5238/Errata.lean` | Section 2 discrepancies | Compiling counterexamples for literal Equation (2.12) rows 5–6 (`M = 2` and all `M ≥ 2`) and unguarded Equations (2.15)–(2.16) at off-block indices. |
