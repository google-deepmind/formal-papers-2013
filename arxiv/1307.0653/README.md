# Formalization of *General and alien solutions of a functional equation and of a functional inequality* (`arXiv:1307.0653v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two statement discrepancies noted while formalizing Włodzimierz Fechner and
Eszter Gselmann, *"General and alien solutions of a functional equation and of a functional
inequality"*, `arXiv:1307.0653v1` (`main.tex`).

---

### 1. Characteristic Condition in the Converse Direction of Theorem 3.1

- **Source location (`arXiv:1307.0653v1`)**:
  Section 3, Theorem 3.1 (`\label{T}`, `main.tex`, lines 361–375).
- **Statement note**:
  Theorem 3.1 states that on an integral domain $X$, functions $f, g \colon X \to X$ satisfy
  \[
    g(x + y) - g(x) - g(y) = x f(y) + y f(x) \qquad (x, y \in X)
  \]
  if and only if there exist mappings $A_1, A_2 \colon X \to X$ and a constant $c \in X$ such that
  $A_1$ and $2 A_2$ are additive and
  \[
    4 f(x) = 2 A_1(x) + 2 c x^2, \qquad 6 g(x) = A_2(x) + 3 x A_1(x) + c x^3 \qquad (x \in X).
  \]
  1. The `"only if"` ($\Rightarrow$) direction—proved in full in `main.tex`, lines 377–505—holds
     unconditionally over **every** integral domain $X$ regardless of characteristic
     ([`Papers.arxiv_1307_0653.exists_additive_repr_of_isFuncEqSolution`](Papers/arxiv_1307_0653/GeneralAndAlienSolutions.lean)).
  2. Over every commutative ring $X$, the representation hypotheses imply
     \[
       12 \bigl(g(x + y) - g(x) - g(y) - (x f(y) + y f(x))\bigr) = 0 \qquad (x, y \in X)
     \]
     ([`Papers.arxiv_1307_0653.twelve_mul_sub_eq_zero_of_additive_repr`](Papers/arxiv_1307_0653/GeneralAndAlienSolutions.lean)).
     In an integral domain $X$, cancelling the factor $12 = 2^2 \cdot 3$ in the `"if"`
     ($\Leftarrow$) computation (`main.tex`, line 375) requires $(2 : X) \ne 0$ and $(3 : X) \ne 0$.
  3. When $(2 : X) = 0$ or $(3 : X) = 0$, the `"if"` ($\Leftarrow$) direction does not hold:
     - On the integral domain $X = \mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`, considered in Section 2,
       Remark 2.1, `main.tex` line 278), $4 = 0$ and $6 = 0$. Taking $f(x) = 1$, $g = 0$,
       $A_1 = 0$, $A_2 = 0$, and $c = 0$ satisfies all representation hypotheses, whereas at
       $(x, y) = (1, 0)$ one has $g(1 + 0) - g(1) - g(0) = 0 \ne 1 = 1 \cdot f(0) + 0 \cdot f(1)$.
     - On the integral domain $X = \mathbb{Z}/3\mathbb{Z}$ (`ZMod 3`), $6 = 0$. Taking $f = 0$,
       $g(x) = x^2$, $A_1 = 0$, $A_2 = 0$, and $c = 0$ satisfies $4 f(x) = 0$ and $6 g(x) = 0$ for
       all $x \in \mathbb{Z}/3\mathbb{Z}$, whereas at $(x, y) = (1, 1)$ one has
       $g(1 + 1) - g(1) - g(1) = 4 - 2 = 2 \ne 0 = 1 \cdot f(1) + 1 \cdot f(1)$.
  4. Corollaries 3.1, 3.2, and 3.3 (`main.tex`, lines 509–555) assume $X$ is uniquely divisible by
     $2$ and $3$, which implies $(2 : X) \ne 0$ and $(3 : X) \ne 0$ and therefore requires no
     additional hypothesis.
- **Lean counterexample and repaired declarations**:
  - Counterexamples on `ZMod 2` and `ZMod 3`:
    [`Papers.arxiv_1307_0653.zmod_two_counterexample_thm_3_1_if`](Papers/arxiv_1307_0653/GeneralAndAlienSolutions.lean) and
    [`Papers.arxiv_1307_0653.zmod_three_counterexample_thm_3_1_if`](Papers/arxiv_1307_0653/GeneralAndAlienSolutions.lean).
  - Unconditional forward theorem and repaired equivalence (assuming `(2 : X) ≠ 0` and
    `(3 : X) ≠ 0`):
    [`Papers.arxiv_1307_0653.exists_additive_repr_of_isFuncEqSolution`](Papers/arxiv_1307_0653/GeneralAndAlienSolutions.lean)
    and [`Papers.arxiv_1307_0653.isFuncEqSolution_iff_exists_additive_repr`](Papers/arxiv_1307_0653/GeneralAndAlienSolutions.lean).

---

### 2. Typographical Slip in the Cauchy-Difference Formula of Theorem 2.2

- **Source location (`arXiv:1307.0653v1`)**:
  Section 2, Theorem 2.2 (`\label{JKT}`, `main.tex`, lines 285–303, citing Jessen, Karpf, and
  Thorup (1968), Theorem 2; note `\newtheorem{lem}[thm]{Lemma}` on line 46 shares the `thm`
  counter with Lemma 2.1, so `\label{JKT}` compiles as Theorem 2.2).
- **Statement note**:
  Line 288 prints
  \[
    F(x, y) = f(x + y) - f(x) - f(x) \qquad (x, y \in X)
  \]
  with a repeated $-f(x)$ instead of $-f(y)$. When Theorem 2.2 is applied in Section 3 (`main.tex`,
  lines 437–441), the intended Cauchy difference $C(x, y) = g_o(x + y) - g_o(x) - g_o(y)$ is
  written out explicitly. On the abelian group $X = \mathbb{Z}$ with $f = \mathrm{id}$, the literal
  expression $F_{\mathrm{lit}}(x, y) = (x + y) - x - x = y - x$ satisfies
  $F_{\mathrm{lit}}(0, 1) = 1 \ne -1 = F_{\mathrm{lit}}(1, 0)$ and
  $F_{\mathrm{lit}}(1 + 0, 0) + F_{\mathrm{lit}}(1, 0) = -2 \ne -1 =
  F_{\mathrm{lit}}(1, 0 + 0) + F_{\mathrm{lit}}(0, 0)$.
- **Lean counterexample and repaired declarations**:
  - Counterexample on `ℤ` for the literal printed expression:
    [`Papers.arxiv_1307_0653.literal_jkt_formula_counterexample_int`](Papers/arxiv_1307_0653/Preliminaries.lean).
  - Intended Cauchy-difference symmetry and two-cocycle theorem:
    [`Papers.arxiv_1307_0653.cauchyDiff_symm_and_cocycle`](Papers/arxiv_1307_0653/Preliminaries.lean).

## Source & Attribution

- **Title**: General and alien solutions of a functional equation and of a functional inequality
- **Authors**: Włodzimierz Fechner and Eszter Gselmann
- **Copyright**: Copyright © 2013 Włodzimierz Fechner and Eszter Gselmann (retained under CC BY 3.0)
- **Source**: https://arxiv.org/abs/1307.0653v1 (`arXiv:1307.0653v1`, staged TeX source `main.tex`, submitted 2013-07-02)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — https://creativecommons.org/licenses/by/3.0/ (full legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`) for the Lean 4 formalization code and companion documentation
- **Disclaimer of Warranties**: The original source work is provided under CC BY 3.0 without warranties of any kind, as set forth in Sections 5–6 (Representations, Warranties and Disclaimer; Limitation on Liability) of https://creativecommons.org/licenses/by/3.0/legalcode.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-1307.0653.lean` and `Papers/arxiv-1307.0653/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, lemmas, remarks, theorems, corollaries, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, lemmas, remarks, theorems, and corollaries of Fechner and Gselmann (`arXiv:1307.0653v1`, `main.tex`) in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no conditional conjecture hypotheses:

1. **Preliminaries & Background Dyadic Inequality Pillars (Sections 1 and 2)**:
   - Formalization of the functional equation $g(x + y) - g(x) - g(y) = x f(y) + y f(x)$, the auxiliary identity $x f(y) + y f(x) = 0$, alien solutions ($g$ additive and $x f(y) + y f(x) = 0$), and the real functional inequality $g(x + y) - g(x) - g(y) \ge x f(y) + y f(x)$.
   - Elementwise $n$-divisibility and unique $n$-divisibility on abelian groups, vanishing of $2 f$ for solutions of $x f(y) + y f(x) = 0$ over integral domains (Lemma 2.1), vanishing of $f$ when $f(1)$ is divisible by $2$, and the complete classification of solutions on $\mathbb{Z}/2\mathbb{Z}$ (Remark 2.1).
   - Symmetry and the two-cocycle equation for Cauchy differences (Theorem 2.2), together with Fechner's 2004 subadditive and 2005 additive quadratic-remainder decompositions for solutions of $f(x + y) - f(x) - f(y) \ge \phi(x, y)$ (Corollaries 2.1 and 2.2, proved in `PaperLib.Analysis.FunctionalEquation.CauchyDifference`).
2. **General and Alien Solutions of the Functional Equation (Section 3)**:
   - Over every integral domain $X$ (`[CommRing X] [IsDomain X]`), any solution $(f, g)$ admits mappings $A_1, A_2 \colon X \to X$ and $c \in X$ with $A_1$ and $2 A_2$ additive such that $4 f(x) = 2 A_1(x) + 2 c x^2$ and $6 g(x) = A_2(x) + 3 x A_1(x) + c x^3$; conversely, over integral domains with $(2 : X) \ne 0$ and $(3 : X) \ne 0$, these relations characterize all solutions (Theorem 3.1; see `## Formalization Notes` for the characteristic-$2$ and characteristic-$3$ converse notes).
   - Over integral domains uniquely divisible by $2$ and $3$, the general solution simplifies to two additive maps $A_1, A_2 \colon X \to X$ and $c \in X$ with $f(x) = A_1(x) + c x^2$ and $g(x) = A_2(x) + x A_1(x) + \tfrac{1}{3} c x^3$ (Corollary 3.1, accompanied by a field specialization and a non-field witness on $\mathbb{Z}[1/6]$), yielding the three-way equivalence criteria for alien solutions (Corollary 3.2) and the vanishing of every solution with $f = g$ (Corollary 3.3).
3. **Real Functional Inequality & Alienation Collapse (Section 4)**:
   - For $f, g \colon \mathbb{R} \to \mathbb{R}$ satisfying $g(x + y) - g(x) - g(y) \ge x f(y) + y f(x)$ with $f$ odd and $f(2 x) = 2 f(x)$, $f$ is additive and $g(x) = x f(x) - A(x)$ for a subadditive map $A \colon \mathbb{R} \to \mathbb{R}$ (Theorem 4.1).
   - Under the additional asymptotic condition $\forall x \in \mathbb{R},\ \exists k_0 \in \mathbb{N},\ \forall k \ge k_0,\ g(x / 2^k) + g(-x / 2^k) \ge 0$, the remainder $A$ is additive (Theorem 4.2).
   - Under the assumptions of Theorem 4.1, imposing the alienation inequalities $g(x + y) - g(x) - g(y) \ge 0$ and $x f(y) + y f(x) \le 0$ forces $f = 0$ (Remark 4.1).

## Module Structure & Source Correspondence

| Module | Source Location (`main.tex`, `arXiv:1307.0653v1`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| [`PaperLib/Analysis/FunctionalEquation/CauchyDifference.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FunctionalEquation/CauchyDifference.lean) | §2 Theorem 2.2 (`\label{JKT}`), Corollary 2.1 (`\label{c1}`), Corollary 2.2 (`\label{c2}`) | `Function.cauchyDiff`, `Function.isAddTwoCocycle_cauchyDiff`, `Function.isBiadditiveProd_cauchyDiff_of_parallelogram`, `Function.exists_subadditive_and_biadditive_of_cauchyDiff_ge`, `Function.exists_additive_and_biadditive_of_cauchyDiff_ge`, `Real.exists_additive_and_biadditive_of_cauchyDiff_ge` |
| [`Preliminaries.lean`](Papers/arxiv_1307_0653/Preliminaries.lean) | §1 (lines 180–206), §2 Definitions 2.1–2.2, Lemma 2.1 (`\label{L}`), Remark 2.1, Theorem 2.2 (`\label{JKT}`), Corollaries 2.1–2.2 (`\label{c1}`, `\label{c2}`) | `Papers.arxiv_1307_0653.IsFuncEqSolution`, `Papers.arxiv_1307_0653.IsAlienAux`, `Papers.arxiv_1307_0653.IsAlienSolution`, `Papers.arxiv_1307_0653.IsFuncIneqSolution`, `Papers.arxiv_1307_0653.IsNDivisibleElem`, `Papers.arxiv_1307_0653.IsUniquelyNDivisible`, `Papers.arxiv_1307_0653.two_nsmul_eq_zero_of_isAlienAux`, `Papers.arxiv_1307_0653.eq_zero_of_isAlienAux_of_isNDivisibleElem_two_one`, `Papers.arxiv_1307_0653.isAlienAux_zmod_two_iff`, `Papers.arxiv_1307_0653.cauchyDiff_symm_and_cocycle`, `Papers.arxiv_1307_0653.exists_subadditive_and_biadditive_of_ineq`, `Papers.arxiv_1307_0653.exists_additive_and_biadditive_of_ineq` |
| [`GeneralAndAlienSolutions.lean`](Papers/arxiv_1307_0653/GeneralAndAlienSolutions.lean) | §1 non-alien remark (lines 195–196), §3 Theorem 3.1 (`\label{T}`), Corollary 3.1 (`\label{C1}`), Corollaries 3.2–3.3 (lines 361–555) | `Papers.arxiv_1307_0653.int_nonAlien_solution_witness`, `Papers.arxiv_1307_0653.exists_additive_repr_of_isFuncEqSolution`, `Papers.arxiv_1307_0653.twelve_mul_sub_eq_zero_of_additive_repr`, `Papers.arxiv_1307_0653.isFuncEqSolution_iff_exists_additive_repr`, `Papers.arxiv_1307_0653.isFuncEqSolution_iff_exists_two_additive_repr`, `Papers.arxiv_1307_0653.isFuncEqSolution_field_iff`, `Papers.arxiv_1307_0653.localization_away_six_nonAlien_witness`, `Papers.arxiv_1307_0653.isAlienSolution_iff_eq_zero_and_isAdditiveMap`, `Papers.arxiv_1307_0653.alienSolution_criteria_tfae`, `Papers.arxiv_1307_0653.isFuncEqSolution_self_iff_eq_zero` |
| [`FunctionalInequality.lean`](Papers/arxiv_1307_0653/FunctionalInequality.lean) | §4 Theorems 4.1–4.2 (`\label{p}`), Remark 4.1 (lines 561–604) | `Papers.arxiv_1307_0653.isAdditiveMap_and_exists_subadditive_of_isFuncIneqSolution`, `Papers.arxiv_1307_0653.isAdditiveMap_remainder_of_isFuncIneqSolution`, `Papers.arxiv_1307_0653.isAdditiveMap_and_exists_additive_of_isFuncIneqSolution`, `Papers.arxiv_1307_0653.eq_zero_of_odd_of_mul_add_mul_nonpos`, `Papers.arxiv_1307_0653.eq_zero_of_isFuncIneqSolution_alienation`, `Papers.arxiv_1307_0653.thm_4_1_nontrivial_subadditive_witness`, `Papers.arxiv_1307_0653.thm_4_2_nontrivial_additive_witness` |
| [`../arxiv-1307.0653.lean`](Papers/arxiv_1307_0653/) | Paper umbrella re-exporting all modules | Re-exports all modules above |
