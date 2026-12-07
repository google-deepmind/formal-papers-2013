# On Annulus Containing All the Zeros of a Polynomial (`arXiv:1312.0135v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of N. A. Rather and Suhail Gulzar, *"On annulus containing all the zeros of a polynomial"* (`arXiv:1312.0135v1`, *Appl. Math. E-Notes* 13 (2013), 155–159). Every definition, lemma, theorem, specialization, numerical example, and formalization-note counterexample is proved with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source examined: `main.tex` (`arXiv:1312.0135v1`, N. A. Rather & Suhail Gulzar, *"On annulus containing all the zeros of a polynomial"*, *Appl. Math. E-Notes* 13 (2013), 155–159). All counterexamples and clarified bounds below are formalized and proved under standard Lean axioms in [`Papers/arxiv_1312_0135/Errata.lean`](Papers/arxiv_1312_0135/Errata.lean), [`Papers/arxiv_1312_0135/AnnulusBounds.lean`](Papers/arxiv_1312_0135/AnnulusBounds.lean), and [`Papers/arxiv_1312_0135/Example.lean`](Papers/arxiv_1312_0135/Example.lean).

### 1. Cauchy's Comparison-Polynomial Theorem (Theorem A, `main.tex:42-45`)

- **Note**: Theorem A considers $P(z) = z^n + a_{n-1} z^{n-1} + \cdots + a_0$ and states that all zeros of $P(z)$ satisfy $|z| \le r$ where $r$ is the unique positive root of
  $$Q(x) = x^n - |a_{n-1}| x^{n-1} - \cdots - |a_1| x - |a_0|.$$
  When every lower-degree coefficient vanishes ($a_0 = \cdots = a_{n-1} = 0$, e.g. $P(z) = z^n$ for $n \ge 1$), $Q(x) = x^n$ has only the root $x = 0$ and no strictly positive root. Additionally, when $a_0 = 0$ while some $a_j \neq 0$ for $0 < j < n$ (e.g. $P(z) = z^2 - z$), $Q(x)$ has two nonnegative roots ($0$ and a unique positive root).
- **Lean counterexample**: `Papers.arxiv_1312_0135.erratum_cauchy_monomial_no_pos_root` (`Errata.lean`) proves that $P(z) = z$ is monic with $1 \le \deg P$ while `PaperLib.Polynomial.cauchyComparisonPoly P` has no strictly positive real root. `PaperLib.Polynomial.existsUnique_nonneg_isRoot_cauchyComparisonPoly_iff` (`PaperLib/Algebra/Polynomial/CauchyRootRadius.lean`, together with the companion unnamed example on $X^2 - X$) characterizes the exact condition for a unique nonnegative root.
- **Formalization**: Requiring `∃ j < P.natDegree, P.coeff j ≠ 0` (`Papers.arxiv_1312_0135.cauchy_root_disk`, `Papers.arxiv_1312_0135.cauchy_root_disk_sharp_pos`) guarantees a unique strictly positive root of `Q`; unconditionally for all monic `P` with `1 ≤ P.natDegree`, characterizing `PaperLib.Polynomial.cauchyRootRadius P` as the unique *greatest* nonnegative root of `Q` (`Papers.arxiv_1312_0135.cauchy_root_disk_sharp_nonneg`, `Papers.arxiv_1312_0135.cauchy_root_disk_cauchyRootRadius`) gives the unconditional bound `‖z‖ ≤ PaperLib.Polynomial.cauchyRootRadius P`.

### 2. Proof of Theorem 1.1 (`main.tex:132-138`)

- **Statement / derivation note**: In the second half of the proof of Theorem 1.1 (proving the lower bound $|z| \ge r_1$ when $a_0 \neq 0$), two typographical discrepancies occur:
  1. Line 132 writes $Q(z) = z^n P(1/z) = a_0 + a_1 z^{n-1} + \cdots + a_{n-1} z + a_n$, omitting $z^n$ on $a_0$ in place of $a_0 z^n + a_1 z^{n-1} + \cdots + a_{n-1} z + a_n$.
  2. Lines 135–138 invert $\max_{1 \le k \le n} \bigl\{\cdots |a_k / a_0|\bigr\}^{1/k}$ into $1 / r_1$ by inverting only $|a_k / a_0|$ to $|a_0 / a_k|$ while leaving the bi-periodic Fibonacci weight ratio uninverted (alongside symbol misprints $F_k^{(au,v,w)}$ and $a^{\xi(k)} (ab)^{\lfloor k/2 \rfloor}$ instead of $(u, v, w)$). Line 138 then writes this uninverted weight expression for $r_1$, whereas the theorem statement at line 78 (`annulusLower`) has the correctly inverted weight ratio.
- **Lean counterexample**: `Papers.arxiv_1312_0135.erratum_proof_lower_missing_inversion` (`Errata.lean`) proves that for $P(z) = z^2 + \frac{1}{100} z + 1$ and the root $z = -\frac{1}{200} + i \sqrt{1 - \frac{1}{40000}}$ of modulus $1$, the uninverted proof-step expression satisfies `1 < erratumProofLower 1 1 1 P` and hence fails `erratumProofLower 1 1 1 P ≤ ‖z‖`.
- **Verified bound**: `Papers.arxiv_1312_0135.erratum_proof_lower_repaired_witness` proves the theorem statement's radius satisfies `annulusLower 1 1 1 P ≤ Real.sqrt (3 / 7) < 1 = ‖z‖`, and `Papers.arxiv_1312_0135.theorem_1_1_lower` (`AnnulusBounds.lean`) establishes the full lower bound rigorously via `P.reverse`.

### 3. Numerical Rounding in Example 1.3 (`main.tex:86-89`)

- **Note**: For $P(z) = z^3 + 0.1 z^2 + 0.3 z + 0.7$, Example 1.3 states that Theorem B yields the annulus $0.58 < |z| < 1.23$. At $k = 3$, however, the Theorem B outer radius term evaluates to $\frac{2}{3}\bigl(\frac{63}{10}\bigr)^{1/3} = \bigl(\frac{28}{15}\bigr)^{1/3} \approx 1.2312765\ldots > 1.23$, so `1.23` understates the exact Theorem B bound.
- **Lean counterexample**: `Papers.arxiv_1312_0135.erratum_example_t2_upper_gt` (`Errata.lean`) proves `(123 / 100 : ℝ) < diazBarreroUpper P`.
- **Verified bound**: Every complex zero of $P(z)$ nevertheless lies inside $0.58 < |z| < 1.185 < 1.23$, proved unconditionally in `Papers.arxiv_1312_0135.example_1_3_diazBarreroLower`, `example_1_3_lower_gt`, `example_1_3_upper_improved`, and `example_1_3_annulus` (`Example.lean`) using Theorem B for the lower bound (`7 / 12 > 58 / 100`) and Theorem 1.1 at `(1 / 2, 1, 3 / 8)` for the upper bound (`< 1185 / 1000`).

## Source & Attribution

- **Title**: *On annulus containing all the zeros of a polynomial*
- **Author(s)**: N. A. Rather, Suhail Gulzar
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1312.0135 (`arXiv:1312.0135v1`); *Appl. Math. E-Notes* 13 (2013), 155–159
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv-1312.0135.lean`](Papers/arxiv_1312_0135/): Top-level paper entry module re-exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_1312_0135/Defs.lean): Parity remainder `xi`, active index finset `nonzeroCoeffIndices`, generalized bi-periodic Fibonacci radii `annulusUpper` and `annulusLower`, classical Fibonacci and `t`-Fibonacci radii (`diazBarrero*`, `bidkham*`), parameter-specialization identities, and the reversed-polynomial reciprocal relation `annulusLower_eq_inv_annulusUpper_reverse`.
- [`BinomialIdentity.lean`](Papers/arxiv_1312_0135/BinomialIdentity.lean): Generalized bi-periodic Fibonacci binomial identity `biPeriodicFib_binomial_identity` (Lemma 2.1) and its unit-weight sum corollaries `biPeriodicFib_weight_sum_eq_one` and `biPeriodicFib_abc_weight_sum_eq_one`.
- [`AnnulusBounds.lean`](Papers/arxiv_1312_0135/AnnulusBounds.lean): Main annulus theorem (`theorem_1_1`, `theorem_1_1_upper`, `theorem_1_1_lower`), Díaz-Barrero (`diazBarrero_annulus`) and Bidkham et al. (`bidkham_annulus`) specializations, parameter specialization remark (`remark_1_2_specializations`), sharp Cauchy root-disk bounds (`cauchy_root_disk`, `cauchy_root_disk_cauchyRootRadius`), and non-degenerate quadratic witness (`theorem_1_1_witness`).
- [`Example.lean`](Papers/arxiv_1312_0135/Example.lean): Verification of Example 1.3 on `examplePoly` (`z ^ 3 + (1/10) z ^ 2 + (3/10) z + 7/10`), including exact `diazBarreroLower examplePoly = 7 / 12`, improved upper bound `< 1185 / 1000` at `(1 / 2, 1, 3 / 8)`, improved lower bound `> 6 / 10 > 7 / 12` at `(1, 2, 3)`, and combined root bounds `58 / 100 < ‖z‖ < 1185 / 1000 < 123 / 100`.
- [`Errata.lean`](Papers/arxiv_1312_0135/Errata.lean): Compiling counterexamples and clarified formulations (`erratum_cauchy_monomial_no_pos_root`, `cauchy_root_disk_sharp_pos`, `cauchy_root_disk_sharp_nonneg`, `erratum_proof_lower_missing_inversion`, `erratum_proof_lower_repaired_witness`, `erratum_example_t2_upper_gt`).
- Supporting reusable library modules: `PaperLib.Algebra.LinearRecurrence.BiPeriodicFibonacci` (`PaperLib.LinearRecurrence.biPeriodicFib`, Horadam reduction, and Binet closed form) and `PaperLib.Algebra.Polynomial.CauchyRootRadius` (`PaperLib.Polynomial.cauchyComparisonPoly`, `PaperLib.Polynomial.cauchyRootRadius`, root uniqueness characterization, and `Polynomial.cauchyBound` comparison).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_1312_0135` / library) | Notes |
|:--- |:--- |:--- |
| Definition (`main.tex:65-73`) | `PaperLib.LinearRecurrence.biPeriodicFib` | Defined over general semirings with Binet formula over `ℝ` |
| Theorem A (`main.tex:42-45`) | `cauchy_root_disk`, `cauchy_root_disk_cauchyRootRadius`, `erratum_cauchy_monomial_no_pos_root` | Positive-root uniqueness clarified with `∃ j < natDegree, coeff j ≠ 0`; see `## Formalization Notes` |
| Theorem B (`main.tex:49-53`) | `diazBarreroLower`, `diazBarreroUpper`, `diazBarrero_annulus` | Specialized from `(1, 1, 1)` |
| Theorem C (`main.tex:57-62`) | `bidkhamLambda`, `bidkhamLower`, `bidkhamUpper`, `bidkham_annulus` | Specialized from `(t, t, 1)` |
| Theorem 1.1 (`main.tex:76-80`) | `theorem_1_1_upper`, `theorem_1_1_lower`, `theorem_1_1`, `theorem_1_1_witness` | Lower bound proved via `P.reverse`; proof-step typo logged in `## Formalization Notes` |
| Remark 1.2 (`main.tex:82-84`) | `remark_1_2_specializations` | Exact radius equalities for `(1, 1, 1)` and `(t, t, 1)` |
| Example 1.3 (`main.tex:86-89`) | `examplePoly`, `example_1_3_diazBarreroLower`, `example_1_3_upper_improved`, `example_1_3_lower_improved`, `example_1_3_annulus` | Root containment proved via `(1/2, 1, 3/8)`; Theorem B `1.23` rounding logged in `## Formalization Notes` |
| Lemma 2.1 (`main.tex:92-111`, Equation (2.1)) | `biPeriodicFib_binomial_identity`, `biPeriodicFib_weight_sum_eq_one`, `biPeriodicFib_abc_weight_sum_eq_one` | Follows the paper's Binet + binomial expansion proof |
