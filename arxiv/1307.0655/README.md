# On the Modified Entropy Equation (`arXiv:1307.0655v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eszter Gselmann, *"On the modified entropy equation"* (`arXiv:1307.0655v1`).

## Formalization Notes

The items below record minor domain and notation discrepancies encountered when formalizing Eszter Gselmann, *"On the modified entropy equation"* (`arXiv:1307.0655v1`, `main.tex`).

### 1. Section 1 Preliminary Domain and Branch Repairs

- **Unique multiplicative extension (Theorem 1.2, `main.tex:152-156`)**: Quoted from Kuczma [Kuc85], Theorem 1.2 states that every multiplicative function $\mu : ]0, 1[^k \to \mathbb{R}$ extends uniquely to $\tilde{\mu} : \mathbb{R}^k_+ \to \mathbb{R}$. Uniqueness fails on the boundary of $\mathbb{R}^k_+$: for example, $\mu \equiv 1$ on $]0, 1[^k$ extends both to $1$ on $\mathbb{R}^k_+$ and to the indicator function of $\mathbb{R}^k_{++}$. In `Papers.arxiv_1307_0655.existsUnique_multiplicative_extension` (`Papers/arxiv_1307_0655/Section1Preliminaries.lean`), the extension domain is repaired to $\mathbb{R}^k_{++}$ (`Real.openPosOrthant (Fin k)`), matching how the result is used throughout the paper.
- **Continuous 1D multiplicative classification (Theorem 1.8, `main.tex:261-268`)**: Quoted from Kuczma [Kuc85], Theorem 1.8 states $\mu(x) = x^\alpha$ on $\mathbb{R}_+$ with $\alpha \in \mathbb{R}$ (or $\mu \equiv 0$). Continuity at $x = 0$ requires $\alpha \ge 0$, which is explicitly included in `Papers.arxiv_1307_0655.continuous_multiplicative_1d` (`Papers/arxiv_1307_0655/Section1Preliminaries.lean`).
- **Zero-projection branch in the fundamental equation of information (Theorem 1.10, `main.tex:282-303`)**: Quoted from [ESS98], Theorem 1.10 places all projections $\mu$ in Case 1 ($h(x) = \mu(\mathbf{1} - x) l(\mathbf{1} - x) + \mu(x)(l(x) + c)$). Under Definition 1.1, $\mu \equiv 0$ is a projection, yet the Case 1 formula collapses to $0$ and misses nonzero constant solutions $h \equiv c_0$ of the fundamental equation of information of multiplicative type.
  In `Papers.arxiv_1307_0655.feim_general_solution` (`Papers/arxiv_1307_0655/Section1Preliminaries.lean`), Case 1 is restricted to nonzero projections and $\mu \equiv 0$ is handled in Case 3 ($b = -c_0$, $c = 0$).

### 2. Domain of the Case I Representation in Theorem 2.1 (`main.tex:341`)

- **Compiled statement**: In the first branch of Theorem 2.1 (`main.tex:334-341`), when $\mu : \mathbb{R}^k_{++} \to \mathbb{R}$ is a projection, the representation
  $$f(x, y, z) = \mu(x) l(x) + \mu(y) l(y) + \mu(z) l(z) + \psi_1(x + y + z)$$
  is stated to hold for all $x, y, z \in \mathbb{R}^k_+$, whereas Cases II and III (`main.tex:347, 354`) and the proof of Case I (`main.tex:480-516`) state and establish the identity on $\mathbb{R}^k_{++}$.
- **Note**: The functions $\mu$, $l$, and $\psi_1$ are defined on $\mathbb{R}^k_{++}$ rather than $\mathbb{R}^k_+$, and when $\mu \equiv 0$ (which is a projection), the modified entropy equation on $\mathbb{R}^k_{++}$ reduces to $f(x, y, z) = f(x, y + z, \mathbf{0})$ for $x, y, z \in \mathbb{R}^k_{++}$, imposing no constraint on boundary values of $f$ where two arguments vanish.
- **Counterexample and formalization**: On $\mathbb{R}^1$ ($k = 1$), let $\mu \equiv 0$ and define $f(x, y, z) = 0$ whenever at least two of $x, y, z$ are strictly positive, and $f(x, y, z) = 1$ otherwise. Then $\mu$ is a projection, $f$ is symmetric on $\mathbb{R}^3_+$, and $f$ satisfies the modified entropy equation on $\mathbb{R}^3_{++}$, yet $f(0, 0, 3) = 1 \neq 0 = f(1, 1, 1)$, so no $\psi_1$ can represent $f$ on all of $\mathbb{R}^3_+$. This counterexample is formalized in `Papers.arxiv_1307_0655.modified_entropy_case1_boundary_counterexample` (`Papers/arxiv_1307_0655/MainTheorem.lean`), and `modified_entropy_general_solution` establishes the representation on $\mathbb{R}^k_{++}$.

### 3. Minor Typographical Slips in Auxiliary Formulas

- **Maksa's associativity equation (`main.tex:309`, Lemma 1.11)**: The functional equation is printed as $A(u + v, v) = A(u, v + w)$ instead of $A(u + v, w) = A(u, v + w)$; the paper's proof (`main.tex:482, 539, 601`) applies the corrected identity $A(u + v, w) = A(u, v + w)$.
- **Case III expansion (`main.tex:579`, equation (2.14))**: Substituting $h(t) = b\mu(\mathbf{1} - t) + b\mu(t) - b$ into $\mu(y + z) h(y / (y + z))$ yields $b\mu(z) + b\mu(y) - b\mu(y + z)$ rather than $b\mu(z) + b\mu(y)$; defining $H(x, y) = F(x, y) - b\mu(x) - b\mu(y)$ preserves symmetry of $H$ and yields the stated representation.
- **Domain typography in Section 3 (`main.tex:626, 657, 766`)**: Theorem 3.1 (`main.tex:626`) prints $f : \mathbb{R}^k_{++} \to \mathbb{R}$ continuous on $\mathbb{R}^3_{++}$ (and $f : \mathbb{R}^{3k} \to \mathbb{R}$ in the proof, `main.tex:657`) where $f : (\mathbb{R}^k_+)^3 \to \mathbb{R}$ continuous on $(\mathbb{R}^k_{++})^3$ is intended (`Papers.arxiv_1307_0655.modified_entropy_continuous_solution`), and Theorem 3.3 (`main.tex:766`) prints $f : \mathbb{R}_{++} \to \mathbb{R}$ for the three-variable function $f : \mathbb{R}^3_+ \to \mathbb{R}$.

## Source & Attribution

- **Title**: *On the modified entropy equation*
- **Author(s)**: Eszter Gselmann
- **Copyright**: Copyright © 2013 Eszter Gselmann (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1307.0655 (`arXiv:1307.0655v1`); arXiv math.CA (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For a fixed integer $k \ge 1$ and a multiplicative function $\mu : \mathbb{R}^k_{++} \to \mathbb{R}$, Gselmann studies symmetric solutions $f : (\mathbb{R}^k_+)^3 \to \mathbb{R}$ of the **modified entropy equation**
$$f(x, y, z) = f(x, y + z, \mathbf{0}) + \mu(y + z)\, f\!\left(\mathbf{0}, \frac{y}{y + z}, \frac{z}{y + z}\right) \qquad (x, y, z \in \mathbb{R}^k_{++}),$$
where vector addition, multiplication, and division are defined componentwise on `Fin k → ℝ`.

All definitions, preliminary results, main classification theorems, regularity theorems, and corollaries of `arXiv:1307.0655v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_1307_0655/Defs.lean`](Papers/arxiv_1307_0655/Defs.lean): Three-variable symmetry (`IsSymmetric3`), the modified entropy equation (`IsModifiedEntropyEqOn`), the classical entropy equation (`IsClassicalEntropyEqOn`), degree-`1` positive homogeneity (`IsPosHomog3On`), domains (`aczelDomain`, `kaminskiMikusinskiDomain`, `kaminskiMikusinskiInterior`), and the three-variable Shannon entropy form (`shannonEntropy3`).
- [`Papers/arxiv_1307_0655/Section1Preliminaries.lean`](Papers/arxiv_1307_0655/Section1Preliminaries.lean): Section 1 preliminary results on positive cones (`cone_predicates_iff`), unique multiplicative and logarithmic extensions, reflection-symmetry cancellation, coordinate factorizations, one-dimensional continuous Cauchy characterizations, the general solution of the fundamental equation of information of multiplicative type (`feim_general_solution`), and Maksa's special associativity theorem (`maksa_associativity`).
- [`Papers/arxiv_1307_0655/MainTheorem.lean`](Papers/arxiv_1307_0655/MainTheorem.lean): Section 2 reduction to the fundamental equation of information (`infoSection_isFEIMOn`), the general algebraic solution (`modified_entropy_general_solution`) across all three regimes of $\mu$ ($\mu$ a projection, $\mu \equiv 1$, and all remaining multiplicative weights), and a boundary counterexample (`modified_entropy_case1_boundary_counterexample`).
- [`Papers/arxiv_1307_0655/RegularAndCorollaries.lean`](Papers/arxiv_1307_0655/RegularAndCorollaries.lean): Section 3 continuous classification (`modified_entropy_continuous_solution`), the boundary-trace continuity refinement (`modified_entropy_boundary_continuous_solution`), the Aczél–Gselmann–Maksa–Sander generalized entropy equation (`agms_entropy_equation_solution`), Aczél's characterization of Shannon entropy under weak regularity conditions (`aczel_entropy_equation_iff`), and the Kamiński–Mikusiński continuous corollary (`kaminski_mikusinski_entropy_corollary`).
- `## Formalization Notes`: Notes on domain and notation discrepancies in `arXiv:1307.0655v1`.

## Main Formalized Results

1. **General Algebraic Solution (`modified_entropy_general_solution`)**: Without regularity assumptions, every symmetric solution $f$ on $\mathbb{R}^k_{++}$ takes the form
   - $f(x, y, z) = \mu(x) l(x) + \mu(y) l(y) + \mu(z) l(z) + \psi_1(x + y + z)$ for a logarithmic map $l : \mathbb{R}^k_{++} \to \mathbb{R}$ when $\mu$ is a projection;
   - $f(x, y, z) = \psi_2(x + y + z)$ when $\mu \equiv 1$;
   - $f(x, y, z) = b(\mu(x) + \mu(y) + \mu(z)) + \psi_3(x + y + z)$ otherwise.
2. **Regular Solutions (`modified_entropy_continuous_solution`, `modified_entropy_boundary_continuous_solution`)**: Under continuity of $f$ on $(\mathbb{R}^k_{++})^3$—or merely continuity of the two-variable boundary trace $(u, v) \mapsto f(\mathbf{0}, u, v)$ on $\mathbb{R}^{2k}_{++}$—the functions $l$ and $\psi_1, \psi_2, \psi_3$ are continuous on $\mathbb{R}^k_{++}$.
3. **Corollaries (`agms_entropy_equation_solution`, `aczel_entropy_equation_iff`, `kaminski_mikusinski_entropy_corollary`)**: Specializing to $k = 1$ yields the derivation representation for the homogeneous generalized entropy equation, Aczél's characterization of Shannon entropy on $\mathcal{D}$ under pointwise continuity, local boundedness, interval integrability, or Lebesgue measurability, and the Kamiński–Mikusiński continuous theorem on $S$.
