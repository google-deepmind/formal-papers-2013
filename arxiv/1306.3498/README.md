# Coincidence and Common Fixed Point Results for Generalized $\alpha$-$\psi$ Contractive Type Mappings with Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Priya Shahi, Jatinderdeep Kaur, and S. S. Bhatia, *Coincidence and Common Fixed Point Results for Generalized $\alpha$-$\psi$ Contractive Type Mappings with Applications* (`arXiv:1306.3498v1`, 2013), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record compiled-statement discrepancies encountered while formalizing Priya Shahi, Jatinderdeep Kaur, and S. S. Bhatia, *Coincidence and Common Fixed Point Results for Generalized $\alpha$-$\psi$ Contractive Type Mappings with Applications* (`arXiv:1306.3498v1`, `main.tex`), together with formal Lean 4 counterexamples and amended statements.

---

### 1. Carrier Domain $X = [1, \infty)$ in Examples 3.2 and 3.4

#### Source Location (`arXiv:1306.3498v1`)
- **Example 3.2** (`main.tex` lines 133–151): specifies $X = [1, \infty)$ and defines self-mappings $f, g : X \to X$ by $f(x) = 1 / x$ and $g(x) = e^{-x}$.
- **Example 3.4** (`main.tex` lines 167–178): specifies $X = [1, \infty)$, defines $\alpha : X \times X \to [0, \infty)$ taking value $3$ when $x, y \in [0, 1]$ and $1 / 2$ otherwise, and defines self-mappings $f, g : X \to X$ by $f(x) = \ln(1 + x / 3)$ and $g(x) = \sqrt{x}$.

#### Note
- In Example 3.2, neither $f(x) = 1 / x$ nor $g(x) = e^{-x}$ maps $[1, \infty)$ into $[1, \infty)$: $f(2) = 1 / 2 < 1$ and $g(1) = e^{-1} < 1$.
- In Example 3.4, $f(x) = \ln(1 + x / 3)$ does not map $[1, \infty)$ into $[1, \infty)$ because $f(1) = \ln(4 / 3) < 1$ (as $4 / 3 < e$).

#### Lean Counterexamples and Amended Statements (`Papers/arxiv_1306_3498/MainResults.lean`)
- **Counterexamples**:
  - `Papers.arxiv_1306_3498.not_mapsTo_inv_Ici_one`
  - `Papers.arxiv_1306_3498.not_mapsTo_exp_neg_Ici_one`
  - `Papers.arxiv_1306_3498.not_mapsTo_log_one_add_div_three_Ici_one`
- **Amended examples**:
  - Extending Example 3.2 to $X = (0, \infty)$ (`Set.Ioi (0 : ℝ)`) makes $f(x) = 1 / x$ and $g(x) = e^{-x}$ genuine self-mappings while preserving both stated properties: $f$ is not $\alpha$-admissible (`not_isAlphaAdmissible_example32F`) and $f$ is $\alpha$-admissible with respect to $g$ (`isAlphaAdmissibleWrt_example32F_example32G`).
  - Extending Example 3.4 to $X = [0, \infty)$ (`Set.Ici (0 : ℝ)`) makes $f(x) = \ln(1 + x / 3)$ and $g(x) = \sqrt{x}$ genuine self-mappings on a domain containing $[0, 1]$ and preserves $\alpha$-admissibility of $f$ with respect to $g$ (`isAlphaAdmissibleWrt_example34F_example34G`).

---

### 2. Omitted Range Inclusion $f(X) \subseteq g(X)$ in Corollaries 4.11–4.16

#### Source Location (`arXiv:1306.3498v1`)
- **Corollaries 4.11–4.16** (`main.tex` lines 537–602, specifically lines 538, 550, 561, 572, 583, and 594).

#### Note
Corollary 4.10 (`main.tex` line 503) explicitly assumes $f(X) \subseteq g(X)$, which is needed to construct the Jungck sequence $g(x_{n+1}) = f(x_n)$. Corollaries 4.11–4.16 are presented as immediate consequences of Corollary 4.10 but omit the hypothesis $f(X) \subseteq g(X)$. Without $f(X) \subseteq g(X)$, the constant mappings $f(x) = 1$ and $g(x) = 0$ on $X = \mathbb{R}$ (with the standard metric and order) satisfy all stated hypotheses—including completeness of $\mathbb{R}$, $g$-monotonicity of $f$, $g(0) = 0 \le 1 = f(0)$, $g$-regularity, closedness of $g(\mathbb{R}) = \{0\}$, upper bounds and weak compatibility on the empty coincidence set $C(g, f) = \emptyset$, and $d(f(x), f(y)) = 0$ for all six contractive inequalities—while admitting no coincidence point or common fixed point.

#### Lean Counterexample and Amended Statements (`Papers/arxiv_1306_3498/OrderedConsequences.lean`)
- **Counterexample**: `Papers.arxiv_1306_3498.ordered_missing_range_counterexample`
- **Amended statements**: `exists_coincidencePt_of_ordered_psi_dist`, `existsUnique_commonFixedPt_of_ordered_psi_dist`, `exists_coincidencePt_of_ordered_mul_pairM`, `existsUnique_commonFixedPt_of_ordered_mul_pairM`, `exists_coincidencePt_of_ordered_hardyRogers`, `existsUnique_commonFixedPt_of_ordered_hardyRogers`, `exists_coincidencePt_of_ordered_banach`, `existsUnique_commonFixedPt_of_ordered_banach`, `exists_coincidencePt_of_ordered_kannan`, `existsUnique_commonFixedPt_of_ordered_kannan`, `exists_coincidencePt_of_ordered_chatterjea`, and `existsUnique_commonFixedPt_of_ordered_chatterjea` restore `Set.range f ⊆ Set.range g`.

*(Formalization note on the proof of Corollary 4.10, `main.tex` lines 515–531: the statement of Corollary 4.10 holds without modification, whereas the symmetric auxiliary weight in line 518 only yields comparability of consecutive terms rather than monotonicity; using the directed indicator $\alpha(x, y) = 1$ for $x \preceq y$ and $0$ otherwise completes the proof verbatim.)*

---

### 3. Copy-Pasted Parameter Hypotheses in Ordered Kannan and Chatterjea Corollaries 4.15 and 4.16

#### Source Location (`arXiv:1306.3498v1`)
- **Corollary 4.15** (`main.tex` lines 582–591): assumes constants $A, B, C \ge 0$ with $A + 2B + 2C \in (0, 1)$ while stating the Kannan-type inequality $d(f(x), f(y)) \le \lambda [d(g(x), f(x)) + d(g(y), f(y))]$ for $g(x) \preceq g(y)$.
- **Corollary 4.16** (`main.tex` lines 593–602): assumes constants $A, B, C \ge 0$ with $A + 2B + 2C \in (0, 1)$ while stating the Chatterjea-type inequality $d(f(x), f(y)) \le \lambda [d(g(x), f(y)) + d(g(y), f(x))]$ for $g(x) \preceq g(y)$.

#### Note
In both corollaries, the Hardy–Rogers hypothesis on $(A, B, C)$ from Corollary 4.13 is repeated in place of the bound $\lambda \in [0, 1 / 2)$ (compare Corollaries 4.8 and 4.9 in `main.tex` lines 456 and 464, as well as the Remarks in lines 610–611 citing Karapinar and Samet, Corollaries 3.16 and 3.17), leaving $\lambda$ unconstrained. Even after restoring $f(X) \subseteq g(X)$, taking $g = \mathrm{id}$, and choosing $\lambda = 1 / 2 \in (0, 1)$ (with $A = 1 / 2, B = C = 0$ so $A + 2B + 2C \in (0, 1)$), both corollaries fail:
- **Ordered Kannan at $\lambda = 1 / 2$**: On the closed subset $S = \{\mathbf{1}_{\{0, \dots, n\}} : n \in \mathbb{N}\}$ of the Banach lattice $\ell^\infty(\mathbb{N}) = (\mathbb{N} \to_b \mathbb{R})$ with pointwise order and supremum metric, distinct elements lie at distance $1$, so the shift $f(\mathbf{1}_{\{0, \dots, n\}}) = \mathbf{1}_{\{0, \dots, n + 1\}}$ with $g = \mathrm{id}_S$ satisfies all hypotheses of Corollary 4.15 at $\lambda = 1 / 2$ while having no coincidence or fixed point.
- **Ordered Chatterjea at $\lambda = 1 / 2$**: On $X = \mathbb{R}$ with the usual metric and order, $f(x) = x + 1$ and $g = \mathrm{id}_{\mathbb{R}}$ satisfy $|f(x) - f(y)| = |x - y| \le \frac{1}{2}(|x - (y + 1)| + |y - (x + 1)|)$ for all $x, y \in \mathbb{R}$ and all remaining hypotheses of Corollary 4.16 at $\lambda = 1 / 2$, yet have no coincidence or fixed point.

#### Lean Counterexamples and Amended Statements (`Papers/arxiv_1306_3498/OrderedConsequences.lean`)
- **Counterexamples**:
  - `Papers.arxiv_1306_3498.ordered_kannan_half_counterexample`
  - `Papers.arxiv_1306_3498.ordered_chatterjea_half_counterexample`
- **Amended statements**: `exists_coincidencePt_of_ordered_kannan`, `existsUnique_commonFixedPt_of_ordered_kannan`, `exists_coincidencePt_of_ordered_chatterjea`, and `existsUnique_commonFixedPt_of_ordered_chatterjea` require $0 \le \lambda < 1 / 2$.

---

### 4. Copy-Pasted Parameter Hypotheses in Cyclic Corollaries 4.20, 4.22, and 4.23

#### Source Location (`arXiv:1306.3498v1`)
- **Corollary 4.20** (`main.tex` lines 775–785): condition (iv) assumes $\lambda \in (0, 1)$ while stating $d(f(x), f(y)) \le A d(g(x), g(y)) + B[d(g(x), f(x)) + d(g(y), f(y))] + C[d(g(x), f(y)) + d(g(y), f(x))]$ on $A_1 \times A_2$.
- **Corollary 4.22** (`main.tex` lines 800–810): condition (iv) assumes $\lambda \in (0, 1)$ for the cyclic Kannan inequality $d(f(x), f(y)) \le \lambda [d(g(x), f(x)) + d(g(y), f(y))]$ on $A_1 \times A_2$.
- **Corollary 4.23** (`main.tex` lines 812–822): condition (iv) assumes $\lambda \in (0, 1)$ for the cyclic Chatterjea inequality $d(f(x), f(y)) \le \lambda [d(g(x), f(y)) + d(g(y), f(x))]$ on $A_1 \times A_2$.

#### Note
- In **Corollary 4.20**, condition (iv) omits the Hardy–Rogers constraints $A, B, C \ge 0$ and $A + 2B + 2C < 1$ (compare Corollary 4.6 in `main.tex` line 440 and the Remark in line 828 citing Karapinar and Samet, Corollary 3.21). On $X = \mathbb{R}$ with nonempty closed subsets $A_1 = \{-1\}$, $A_2 = \{1\}$, $g = \mathrm{id}_Y$, and $f(-1) = 1, f(1) = -1$, taking $\lambda = 1 / 2 \in (0, 1)$ and $A = 1, B = C = 0$ satisfies every hypothesis while $A_1 \cap A_2 = \emptyset$ and no coincidence point exists.
- In **Corollary 4.22**, $\lambda \in (0, 1)$ is written instead of $\lambda \in (0, 1 / 2)$ (compare Corollary 4.8 in line 456 and Karapinar and Samet, Corollary 3.23 cited in line 830). On $X = \mathbb{R}$ with $A_1 = \{-1\}$, $A_2 = \{1\}$, $g = \mathrm{id}_Y$, and $f(-1) = 1, f(1) = -1$, we have $d(f(-1), f(1)) = 2$ and $d(-1, f(-1)) + d(1, f(1)) = 4$, so every $\lambda \in [1 / 2, 1)$ satisfies all hypotheses of Corollary 4.22 with no coincidence or common fixed point.
- In **Corollary 4.23**, $\lambda \in (0, 1)$ is written instead of $\lambda \in (0, 1 / 2)$ (compare Corollary 4.9 in line 464 and Karapinar and Samet, Corollary 3.24 cited in line 831). On $X = \mathbb{R}$ with nonempty closed subsets $A_1 = [-1, \infty)$, $A_2 = [0, \infty)$, $g = \mathrm{id}_Y$, and $f(x) = x + 2$, we have $f(A_1) = [1, \infty) \subseteq g(A_2)$, $f(A_2) = [2, \infty) \subseteq g(A_1)$, and $2|x - y| \le |x - (y + 2)| + |y - (x + 2)|$, so every $\lambda \in [1 / 2, 1)$ satisfies all hypotheses of Corollary 4.23 while admitting no coincidence or common fixed point.

#### Lean Counterexamples and Amended Statements (`Papers/arxiv_1306_3498/CyclicConsequences.lean`)
- **Counterexamples**:
  - `Papers.arxiv_1306_3498.counterexample_cor420_unconstrained`
  - `Papers.arxiv_1306_3498.counterexample_cor422_ge_half`
  - `Papers.arxiv_1306_3498.counterexample_cor423_ge_half`
- **Amended statements**:
  - `exists_coincidencePt_cyclic_of_hardyRogers` and `existsUnique_commonFixedPt_cyclic_of_hardyRogers` assume $0 \le A, B, C$ and $A + 2B + 2C < 1$.
  - `exists_coincidencePt_cyclic_of_kannan` and `existsUnique_commonFixedPt_cyclic_of_kannan` assume $0 \le \lambda < 1 / 2$.
  - `exists_coincidencePt_cyclic_of_chatterjea` and `existsUnique_commonFixedPt_cyclic_of_chatterjea` assume $0 \le \lambda < 1 / 2$.

## Source & Attribution

- **Title**: *Coincidence and Common Fixed Point Results for Generalized $\alpha$-$\psi$ Contractive Type Mappings with Applications*
- **Author(s)**: Priya Shahi, Jatinderdeep Kaur, S. S. Bhatia
- **Copyright**: Copyright © 2013 Priya Shahi, Jatinderdeep Kaur, S. S. Bhatia (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1306.3498 (`arXiv:1306.3498v1`); arXiv math.FA (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers Sections 2, 3, and 4 (Subsections 4.1, 4.2, and 4.3) of `arXiv:1306.3498v1` under standard Lean axioms, with no external axioms or unproven hypotheses. All paper-specific declarations live inside `namespace Papers.arxiv_1306_3498` and build on Mathlib's `MetricSpace`, `CompleteSpace`, and `PartialOrder` hierarchies together with reusable comparison-function (`IsCComparisonFunction`), weak-compatibility (`Function.WeaklyCompatible`), and cyclic-representation (`IsCyclicRepresentation`, `IsCyclicPhiContraction`) definitions from `PaperLib.Topology.FixedPoint`.

Statement discrepancies in `arXiv:1306.3498v1`—specifically domain specifications in Examples 3.2 and 3.4, omitted range inclusion $f(X) \subseteq g(X)$ in Corollaries 4.11–4.16, and copy-pasted parameter hypotheses in Corollaries 4.15, 4.16, 4.20, 4.22, and 4.23—are recorded in `## Formalization Notes` alongside formal counterexamples and amended statements.

## Section-to-Module Mapping

| Paper Section (`arXiv:1306.3498v1`) | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers.arxiv_1306_3498` (`Papers/arxiv_1306_3498.lean`) | Public re-export of all paper modules |
| Section 2: Preliminaries (`main.tex` lines 48–116) | `Papers.arxiv_1306_3498.MainResults` (`Papers/arxiv_1306_3498/MainResults.lean`) | `IsCComparisonFunction`, `isCComparisonFunction_iff_summable_succ_pos`, `IsAlphaPsiContractive`, `IsAlphaAdmissible`, `exists_fixedPt_of_alphaPsiContractive_continuous`, `exists_fixedPt_of_alphaPsiContractive_seq`, `HasAlphaUpperBound`, `existsUnique_fixedPt_of_alphaPsiContractive_continuous`, `existsUnique_fixedPt_of_alphaPsiContractive_seq`, `karapinarSametM`, `IsGeneralizedAlphaPsiContractive`, `IsCoincidencePtFamily`, `IsPointOfCoincidenceFamily`, `IsCommonFixedPtFamily`, `coincidenceSet` |
| Section 3: Main results (`main.tex` lines 117–390) | `Papers.arxiv_1306_3498.MainResults` (`Papers/arxiv_1306_3498/MainResults.lean`) | `IsAlphaAdmissibleWrt`, `isAlphaAdmissibleWrt_id_iff`, Examples 3.2–3.4 (`example32F`, `example33F`, `example34F`, plus domain counterexamples), `pairM`, `IsGeneralizedAlphaPsiContractivePair`, Theorem 3.1 (`exists_coincidencePt_of_generalizedAlphaPsiContractivePair`), Theorem 3.2 (`existsUnique_commonFixedPt_of_generalizedAlphaPsiContractivePair`), Example 3.6 (`example36F`, `example36G`, `existsUnique_commonFixedPt_example36`) |
| Section 4.1: Standard Fixed Point Theorems (`main.tex` lines 394–470) | `Papers.arxiv_1306_3498.OrderedConsequences` (`Papers/arxiv_1306_3498/OrderedConsequences.lean`) | Corollaries 4.1–4.9 (`exists_coincidencePt_of_dist_le_psi_pairM`, `existsUnique_commonFixedPt_of_dist_le_psi_pairM`, `existsUnique_fixedPt_of_dist_le_psi_karapinarSametM`, `exists_coincidencePt_of_dist_le_psi_dist`, `existsUnique_commonFixedPt_of_dist_le_psi_dist`, `existsUnique_fixedPt_of_dist_le_psi_dist`, `existsUnique_fixedPt_of_dist_le_mul_karapinarSametM`, `existsUnique_fixedPt_of_hardyRogers`, `existsUnique_fixedPt_of_banach`, `existsUnique_fixedPt_of_kannan`, `existsUnique_fixedPt_of_chatterjea`) |
| Section 4.2: Partially Ordered Metric Spaces (`main.tex` lines 472–613) | `Papers.arxiv_1306_3498.OrderedConsequences` (`Papers/arxiv_1306_3498/OrderedConsequences.lean`) | Definitions 4.1–4.5 (`IsNondecreasingSeq`, `IsOrderRegularSpace`, `IsGNondecreasing`, `IsGRegularSpace`), Corollary 4.10 (`exists_coincidencePt_of_ordered_pairM`, `existsUnique_commonFixedPt_of_ordered_pairM`), amended Corollaries 4.11–4.16 (`exists_coincidencePt_of_ordered_*`, `existsUnique_commonFixedPt_of_ordered_*`), $g = \mathrm{id}$ Remarks (`existsUnique_fixedPt_of_ordered_*`), and counterexamples (`ordered_missing_range_counterexample`, `ordered_kannan_half_counterexample`, `ordered_chatterjea_half_counterexample`) |
| Section 4.3: Cyclic Contractive Mappings (`main.tex` lines 682–833) | `Papers.arxiv_1306_3498.CyclicConsequences` (`Papers/arxiv_1306_3498/CyclicConsequences.lean`) | `IsKirkCyclicMap`, `IsKirkCyclicContraction`, Corollary 4.17 (`exists_coincidencePt_cyclic_of_psi_pairM`, `existsUnique_commonFixedPt_cyclic_of_psi_pairM`), Corollaries 4.18, 4.19, 4.21 and amended Corollaries 4.20, 4.22, 4.23 (`exists_coincidencePt_cyclic_of_*`, `existsUnique_commonFixedPt_cyclic_of_*`), $g = \mathrm{id}$ Remarks (`existsUnique_fixedPt_cyclic_of_*`), counterexamples (`counterexample_cor420_unconstrained`, `counterexample_cor422_ge_half`, `counterexample_cor423_ge_half`), and discontinuous cyclic pair witness (`existsUnique_commonFixedPt_cyclicWitness`) |
