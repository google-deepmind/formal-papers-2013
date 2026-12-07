# Construction of Nilpotent Jordan Algebras Over Any Arbitrary Fields

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **`arXiv:1301.6349v4`**, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero open-conjecture hypotheses:

- **Authors**: A. S. Hegazi, H. Abdelwahab
- **Title**: *Construction of Nilpotent Jordan Algebras Over any Arbitrary Fields*
- **Preprint**: [`arXiv:1301.6349v4`](https://arxiv.org/abs/1301.6349) (`math.RA`, 27 Jan 2013)

## Source & Attribution

- **Title**: *Construction of Nilpotent Jordan Algebras Over any Arbitrary Fields*
- **Author(s)**: A. S. Hegazi, H. Abdelwahab
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication
  and Certification.
- **Source**: <https://arxiv.org/abs/1301.6349> (`arXiv:1301.6349v4`, submitted 27 Jan 2013);
  arXiv math.RA (2013)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification
  (<https://creativecommons.org/publicdomain/>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see
  <https://creativecommons.org/publicdomain/>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1301_6349.lean`,
  `Papers/arxiv_1301_6349/*.lean`) and the [Formalization Notes](#formalization-notes) below are an
  AI-generated mathematical formalization adapted from `arXiv:1301.6349v4`. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All compiled definitions, lemmas, propositions, theorems, corollaries, algorithms, and remarks in
`main.tex` (`arXiv:1301.6349v4`) are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), using reusable Jordan-extension and
Skjelbred–Sund infrastructure in `PaperLib/Algebra/Jordan/`:

- **Extensions, `H²(J, V)`, and Skjelbred–Sund Method (`CohomologyAndSkjelbredSund.lean`)**:
  - Jordan identity (`jordanIdentity_iff_isCommJordan`), central series (`rightPower_succ_eq_mul`,
    `isRightNilpotent_iff_isNilpotent_finDim`), nontriviality of the center for nontrivial
    nilpotent algebras (`center_ne_bot_of_isNilpotent`), exact sequences and equivalence of
    extensions (`isExtension_iff_exact_seq`, `quotientExtensionEquiv`,
    `isEquivExtension_equivalence`, `isTrivialExtension_iff_prodAlg`), 2-cocycles, coboundaries,
    `H²`, and `dim δ C¹(J, K) = dim J²` (`finrank_coboundarySubmodule_eq_square`).
  - Central-component / step-`r` descendant dichotomy (`finiteNilpotent_dichotomy`),
    automorphism-group and orbit criteria (`centralExtAutEquiv`,
    `centralExt_equiv_iff_aut_orbit`, `centralExt_hasCentralComponent_iff`), repaired
    Skjelbred–Sund bijections (`isStepDescendant_centralExt_iff_paper`,
    `skjelbredSund_bijections`) replacing the literal per-coordinate condition
    `paperAllowablePerCoord` (Section 4, definition of `U_r(J)`) with joint
    `subspaceRadical W = ⊥` (witnessed by `erratumCounterAllowable` on `J31 K`), and cocycle
    linearization (`char ≠ 2, 3`, `ZMod 3` sharpness in `cocycle_linearization_summary`).
- **Gröbner / Nullstellensatz Isomorphism Test (`IsomorphismTest.lean`)**:
  - Structure-constant equations `isoEquations`, `isoUpperEquations`, `isoDetPoly`, and `isoIdeal`
    (`isoIdeal_upper_eq_isoIdeal`), Generalized Weak Nullstellensatz
    (`generalized_weak_nullstellensatz`), scalar extension `baseChangeAlg`, the isomorphism
    criterion over algebraically closed fields (`exists_iso_iff_one_notMem_isoIdeal`,
    `groebner_iso_criterion`, and base-change form `groebner_iso_criterion_baseChange`),
    automorphism-variety bijections (`autEquivZeroLocus`, `autEquivMatrix`), and the real
    counterexample `J33 ℝ 1` vs. `J33 ℝ (-1)` (`erratum_algorithm_real_counterexample`).
- **Classifications in Dimensions 1, 2, and 3 (`ModelsLowDim.lean`,
  `DimOneAndTwoClassification.lean`, `DimThreeClassification.lean`,
  `DimThreeFieldsAndErrata.lean`)**:
  - Dimension 1 (`card_quotient_finiteNilpotentJordan_one = 1`) and dimension 2
    (`card_quotient_finiteNilpotentJordan_two = 2`) over arbitrary fields, plus associativity in
    dimension `≤ 2` (`associative_of_finrank_le_two`).
  - Dimension 3 over algebraically closed fields with `char ≠ 2` (`4` classes: `J31, J32, J33 1,
    J34`), over `ℝ` (`5` classes: splitting `J33 (±1)`), over square-closed fields of characteristic
    `2` (`5` classes: `J31, J32, J33Alt, J33 1, J34`), with the 6-class counterexample over
    `RatFunc (ZMod 2)` (`erratum_char_two_six_classes_ratFunc`), over every finite field (`5` classes
    via a non-square unit `ε : Kˣ` in odd characteristic and `J33Alt` in characteristic `2`,
    `card_quotient_finiteNilpotentJordan_three_of_finite = 5`), over `ℚ` (infinitely many classes
    via primes, `infinite_quotient_finiteNilpotentJordan_three_rat`), and associativity in dimension
    `≤ 3` (`associative_of_finrank_le_three`).
- **Classification in Dimension 4 (`ModelsDimFour.lean`, `ModelsDimFourProps.lean`,
  `DimFourOrbitsPart1.lean`, `DimFourOrbitsPart2.lean`, `DimFourOrbits.lean`,
  `DimFourAlgClosed.lean`, `DimFourReal.lean`)**:
  - Exhaustive orbit analyses over `J31`, `J32`, `J33 α` / `J33Alt`, `J34`, and rank-2 extensions
    of `J21` (with `J22` ruled out at `dim Z ≥ 2` by `not_quotient_annihilator_equiv_J22_of_finrank_two`).
  - Over algebraically closed fields with `char ≠ 2`: `13` pairwise non-isomorphic nilpotent
    Jordan algebras (`card_quotient_finiteNilpotentJordan_four_algClosed = 13`) and `9`
    commutative nilpotent associative algebras (`card_quotient_finiteNilpotentAssoc_four_algClosed
    = 9`).
  - Over `ℝ`: `17` pairwise non-isomorphic nilpotent Jordan algebras
    (`card_quotient_finiteNilpotentJordan_four_real = 17`) and `12` commutative nilpotent
    associative algebras (`card_quotient_finiteNilpotentAssoc_four_real = 12`).

## Module Map & Source Correspondence

| Lean Module | Source Correspondence (`arXiv:1301.6349v4`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_1301_6349.lean` | Paper root export | Re-exports all 13 modules |
| `Papers/arxiv_1301_6349/ModelsLowDim.lean` | Sec. 7.1–7.3 model tables | `J11`, `J21`, `J22`, `J31`, `J32`, `J33`, `J33Alt`, `J34` |
| `Papers/arxiv_1301_6349/ModelsDimFour.lean` | Sec. 7.4 model tables | `J41`..`J413`, associativity & non-assoc witnesses |
| `Papers/arxiv_1301_6349/ModelsDimFourProps.lean` | Sec. 7.4 structural properties | `isNilpotent_J41`..`J413`, annihilators, squares, central components |
| `Papers/arxiv_1301_6349/CohomologyAndSkjelbredSund.lean` | Sec. 1–5 (Extensions, cohomology, Skjelbred–Sund) | `skjelbredSund_bijections`, `paperAllowablePerCoord`, `erratumCounterAllowable`, `cocycle_linearization_summary` |
| `Papers/arxiv_1301_6349/IsomorphismTest.lean` | Sec. 6 (Isomorphism test & automorphisms) | `isoIdeal`, `generalized_weak_nullstellensatz`, `groebner_iso_criterion`, `autEquivZeroLocus`, `erratum_algorithm_real_counterexample` |
| `Papers/arxiv_1301_6349/DimOneAndTwoClassification.lean` | Sec. 7.1–7.2 (Dimensions 1 and 2) | `equiv_J11_of_finrank_eq_one`, `classification_dim_two`, `card_quotient_finiteNilpotentJordan_two`, `associative_of_finrank_le_two` |
| `Papers/arxiv_1301_6349/DimThreeClassification.lean` | Sec. 7.3 (Dimension 3 structural & `ℝ` / alg. closed) | `equiv_J33_iff_exists_sq`, `classification_dim_three_algClosed`, `classification_dim_three_real`, `associative_of_finrank_le_three` |
| `Papers/arxiv_1301_6349/DimThreeFieldsAndErrata.lean` | Sec. 7.3 (Char 2, finite fields, `ℚ` & errata) | `card_quotient_finiteNilpotentJordan_three_char_two_of_forall_isSquare`, `erratum_char_two_six_classes_ratFunc`, `card_quotient_finiteNilpotentJordan_three_of_finite`, `infinite_quotient_finiteNilpotentJordan_three_rat` |
| `Papers/arxiv_1301_6349/DimFourOrbitsPart1.lean` | Sec. 7.4 (`J31`, `J32`, `J34`, and `J21` orbits) | `finrank_annihilator_dim_four_mem`, `dim4_ext_J31_algClosed`, `dim4_ext_J31_real`, `dim4_ext_J32`, `dim4_ext_J34`, `dim4_ext_J21_algClosed`, `dim4_ext_J21_real` |
| `Papers/arxiv_1301_6349/DimFourOrbitsPart2.lean` | Sec. 7.4 (`J33^α` and `J33Alt` orbits) | `aut_J33_iff`, `aut_J33Alt_iff`, `equiv_J33Alt_J33_of_sq_add_one`, `dim4_ext_J33_algClosed`, `dim4_ext_J33_real` |
| `Papers/arxiv_1301_6349/DimFourOrbits.lean` | Sec. 7.4 (Orbit assembly & counterexamples) | `exists_dim4_not_hasCentralComponent_algClosed`, `exists_dim4_not_hasCentralComponent_real`, `centralizerOfSq`, `quotientAnnihilator_J46_equiv_J32`, `erratum_j32_case2_counterexample`, `erratum_aut_J33_diag_counterexample`, `erratum_aut_J33_cocycleAction_counterexample` |
| `Papers/arxiv_1301_6349/DimFourAlgClosed.lean` | Sec. 7.4 (Algebraically closed dim 4 theorems) | `classification_dim_four_algClosed`, `card_quotient_finiteNilpotentJordan_four_algClosed`, `card_quotient_finiteNilpotentAssoc_four_algClosed` |
| `Papers/arxiv_1301_6349/DimFourReal.lean` | Sec. 7.4 (Real dim 4 classification theorems) | `classification_dim_four_real`, `card_quotient_finiteNilpotentJordan_four_real`, `card_quotient_finiteNilpotentAssoc_four_real` |

Reusable field-independent Jordan algebra extension, cohomology, radical, orbit-criterion, and
Skjelbred–Sund theorems live in `PaperLib/Algebra/Jordan/{Extension,CentralExtension,CocycleRadical,OrbitCriterion,SkjelbredSund}.lean`.

## Formalization Notes

Several statement discrepancies and typographical slips were found in `main.tex`
(`arXiv:1301.6349v4`) during formalization; each mathematical discrepancy below gives an explicit
compiling counterexample and its repaired Lean formalization:

1. **Section 4, per-coordinate allowability in $U_r(J)$ (`main.tex:1029–1032`) and the Skjelbred–Sund classification theorem (`main.tex:1065–1072`)**:
   - **Source text**: Defines $U_r(J)$ as the set of $r$-dimensional subspaces $V = \langle \theta_1, \dots, \theta_r \rangle \in G_r(H^2(J, K))$ whose basis classes satisfy $\theta_i^\perp \cap Z(J) = 0$ for each $i = 1, \dots, r$, and asserts in the Section 4 Skjelbred–Sund classification theorem (`main.tex:1065–1072`) that $U_r(J) / \mathrm{Aut}(J)$ bijects onto central-component-free $r$-dimensional central extensions of $J$.
   - **Discrepancy**: Asking that each $\theta_i$ individually satisfy $\theta_i^\perp \cap Z(J) = 0$ is strictly stronger than the joint radical condition $\left(\bigcap_{\theta \in V} \theta^\perp\right) \cap Z(J) = 0$ needed to have $Z(J_\theta) = V$ and no central component; moreover, the per-coordinate condition omits true central-component-free step-$r$ descendants for $r \ge 2$.
   - **Verified counterexample**: On $J_{3,1}(K)$ (`3`-dimensional abelian Jordan algebra over any field $K$) with $r = 2$, `erratumCounterCocycle1` ($\theta_1 = \Sigma_{a,b}$) and `erratumCounterCocycle2` ($\theta_2 = \Sigma_{a,c}$) span `erratumCounterAllowable K : allowableSubspaces K (J31 K) 2`. Theorem `erratumCounter_isStepDescendant` shows its central extension is a central-component-free step-2 descendant of `J31 K`, while `erratumCounter_not_paperAllowablePerCoord` shows every class in the subspace has nontrivial radical in $Z(J_{3,1})$ and `erratumCounter_not_equiv_of_paperAllowablePerCoord` proves that no subspace satisfying `paperAllowablePerCoord` yields an isomorphic extension.
   - **Repaired statement**: Using the joint subspace radical (`subspaceRadical W = ⊥`, i.e., `allowableSubspaces K J r`), `skjelbredSundEquiv` (`PaperLib/Algebra/Jordan/SkjelbredSund.lean`) and `skjelbredSund_bijections` (`CohomologyAndSkjelbredSund.lean`) establish the exact bijections.

2. **Section 6, Gröbner / Nullstellensatz isomorphism test over non-algebraically closed fields (`main.tex:1238–1277`)**:
   - **Source text**: Algorithm `"Testing isomorphism for Jordan algebras"` forms the polynomial system for $\phi(e_i \circ_1 e_j) = \phi(e_i) \circ_2 \phi(e_j)$ and $b \det \phi - 1 = 0$ in $k[a_{ij}, b]$, computes a Gröbner basis $G$ of the generated ideal $I$, and outputs `True` (asserting $J_1 \cong_k J_2$) whenever $G \neq \{1\}$.
   - **Discrepancy**: By the Generalized Weak Nullstellensatz (`main.tex:1217–1222`), $1 \notin I$ (equivalently $G \neq \{1\}$) decides existence of an isomorphism over the algebraic closure $\overline{k}$, rather than over the base field $k$.
   - **Verified counterexample**: Over $k = \mathbb{R}$, theorem `erratum_algorithm_real_counterexample` (`IsomorphismTest.lean`, via `not_nonempty_j33_real_one_equiv_neg_one`, `baseChangeAlg_j33_real_one_equiv_neg_one`, and `one_notMem_isoIdeal_j33_real`) proves that $J_{3,3}^1(\mathbb{R})$ and $J_{3,3}^{-1}(\mathbb{R})$ are not isomorphic over $\mathbb{R}$, yet $1 \notin \mathrm{isoIdeal}$ and every reduced Gröbner basis $G$ satisfies $G \neq \{1\}$ because the two algebras become isomorphic over $\overline{\mathbb{R}}$.
   - **Repaired statement**: `groebner_iso_criterion_baseChange` tests isomorphism over any algebraically closed extension $K / k$, and `groebner_iso_criterion` gives the $k$-isomorphism equivalence under `[IsAlgClosed k]` (`IsomorphismTest.lean`).

3. **Section 7.3, finite-field square classes (`main.tex:1512–1520`)**:
   - **Source text**: States *"Over finite field $K$, $K^* / (K^*)^2 = \{\pm 1\}$. So we get two algebras $J_{3,3}, J_{3,3}^{-1}$."*
   - **Discrepancy**: Over a finite field $\mathbb{F}_q$, $|K^* / (K^*)^2| = 2$ holds only when $\operatorname{char}(K) \neq 2$, and $-1$ represents the non-square coset only when $q \equiv 3 \pmod 4$. When $q \equiv 1 \pmod 4$ (e.g., $\mathbb{F}_5$), $-1$ is a square ($2^2 = -1$); when $\operatorname{char}(K) = 2$ (e.g., $\mathbb{F}_2$), $1 = -1$ and $K^* / (K^*)^2 = \{1\}$.
   - **Verified counterexamples**: `equiv_J33_zmod5_one_neg_one` proves $J_{3,3}^1(\mathbb{F}_5) \simeq J_{3,3}^{-1}(\mathbb{F}_5)$, and `j33Mul_zmod2_one_eq_neg_one` / `equiv_J33_zmod2_one_neg_one` establish the isomorphism over $\mathbb{F}_2$ (`DimThreeFieldsAndErrata.lean`).
   - **Repaired statement**: For odd finite fields, `exists_nonsquare_unit_finite_of_invertible_two` supplies a non-square unit $\varepsilon \in K^\times$, giving the $5$ classes `J31, J32, J33 1, J33 ε, J34` (`classification_dim_three_finite_of_invertible_two`), while characteristic $2$ uses `J33Alt` and `J33 1`; `card_quotient_finiteNilpotentJordan_three_of_finite = 5` proves the total count `5` (`main.tex:1638`) across every finite field (`DimThreeFieldsAndErrata.lean`).

4. **Section 7.3, characteristic-2 dimension-3 classification (`main.tex:1543–1545, 1597–1613`)**:
   - **Source text**: Claims in `main.tex:1543` that in characteristic $2$ one always has $K^* / (K^*)^2 = \{1\}$, and concludes in Theorem `main.tex:1597–1613` that there are always $5$ isomorphism classes of $3$-dimensional nilpotent Jordan algebras over every field of characteristic $2$.
   - **Discrepancy**: $K^* / (K^*)^2 = \{1\}$ holds in characteristic $2$ only when $K$ is perfect (every element is a square); over an imperfect field of characteristic $2$, non-square elements $\alpha \in K$ produce additional isomorphism classes $J_{3,3}^\alpha \not\cong J_{3,3}^1$.
   - **Verified counterexamples**: Over $K = \mathbb{F}_2(T)$ (`RatFunc (ZMod 2)`), `not_isSquare_ratFunc_X_zmod_two` proves $T$ is not a square, `erratum_char_two_ratFunc_counterexample` proves $J_{3,3}^T$ is not isomorphic to any of the five listed algebras, and `erratum_char_two_six_classes_ratFunc` exhibits six pairwise distinct isomorphism classes in dimension $3$ (`DimThreeFieldsAndErrata.lean`).
   - **Repaired statement**: Adding `∀ x : K, IsSquare x` yields the 5-class theorems `classification_dim_three_char_two_of_forall_isSquare` and `card_quotient_finiteNilpotentJordan_three_char_two_of_forall_isSquare = 5` (`DimThreeFieldsAndErrata.lean`).

5. **Section 7.4, Orbit 2 ($J_{3,2}$, Case 2 $\alpha_3 = 0$, `main.tex:1943–1944`)**:
   - **Source text**: Writes *"In order to have $\theta^\perp \cap Z(J_{3,2}) = 0$, we need $\alpha_1 \neq 0$ and $(\alpha_2, \alpha_4) \neq (0, 0)$."*
   - **Discrepancy**: Because $Z(J_{3,2}) = \langle b, c \rangle$, a nonzero central element $\lambda b + \mu c$ lies in $\theta^\perp$ when $\lambda \alpha_1 + \mu \alpha_2 = 0$ and $\mu \alpha_4 = 0$. When $\alpha_4 = 0$, the vector $\alpha_2 b - \alpha_1 c$ lies in $\theta^\perp \cap Z(J_{3,2})$ even if $\alpha_2 \neq 0$; thus $\alpha_4 \neq 0$ (not $(\alpha_2, \alpha_4) \neq (0, 0)$) is required, matching the author's own next line $\alpha_4 \to \alpha_4 \neq 0$ (`main.tex:1951`).
   - **Verified counterexample**: Theorem `erratum_j32_case2_counterexample` (`DimFourOrbits.lean`) proves that `j32ErratumCocycle K` ($\theta = \Sigma_{a,b} + \Sigma_{a,c}$) satisfies $\alpha_3 = 0$, $\alpha_1 = 1 \neq 0$, and $(\alpha_2, \alpha_4) = (1, 0) \neq (0, 0)$, yet $b - c \neq 0$ lies in $Z(J_{3,2}) \cap \theta^\perp$ and `CentralExt θ` has a central component.
   - **Repaired statement**: `theta_j32_nondeg_of_e12_eq_zero` proves $\alpha_1 \neq 0 \land \alpha_4 \neq 0$ from $Z(J_{3,2}) \sqcap \theta^\perp = \bot$, supporting `dim4_ext_J32` (`DimFourOrbitsPart1.lean`).

6. **Section 7.4, Orbit 3 ($\mathrm{Aut}(J_{3,3}^\alpha)$ and cocycle action, `main.tex:2026–2048, 2064–2073, 2117–2126, 2202–2211`)**:
   - **Source text**: Equation `main.tex:2026–2027` states $a_{12}^2 + \alpha a_{22}^2 = a_{33}$ as a defining condition of $\mathrm{Aut}(J_{3,3}^\alpha)$, and `main.tex:2035–2048` lists coordinate formulas for $\phi \theta$, in particular $\alpha_4' = \delta(a_{22}\alpha\alpha_3 - a_{12}\alpha_4)$ and $\alpha_5' = a_{33}(a_{12}\alpha_3 + a_{22}\alpha_4)$ (and $\dots + 2 a_{11} a_{21} \alpha_2$ in $\alpha_1', \alpha_2'$).
   - **Discrepancy**: Preservation of $b^2 = \alpha c$ gives $a_{12}^2 + \alpha a_{22}^2 = \alpha a_{33}$ rather than $a_{33}$, and the displayed formulas for $(\alpha_1', \dots, \alpha_5')$ misprint indices and factors.
   - **Verified counterexamples**: `erratum_aut_J33_diag_counterexample` (`DimFourOrbits.lean`) verifies that the identity automorphism $\Phi = 1$ on $J_{3,3}^\alpha(K)$ for any $\alpha \neq 1$ (e.g., $\alpha = -1$ over $\mathbb{R}$) satisfies $a_{12}^2 + \alpha a_{22}^2 = \alpha a_{33}$ while falsifying $a_{12}^2 + \alpha a_{22}^2 = a_{33}$; `erratum_aut_J33_cocycleAction_counterexample` verifies that for $\theta = \Sigma_{a,c}$ (`j33ErratumCocycle`, $\alpha_3 = 0, \alpha_4 = 1, \alpha_5 = 0$) and $\Phi = 1$ ($M = I, \delta = 1$), the true action yields $(\alpha_4', \alpha_5') = (1, 0)$ whereas `main.tex:2045–2048` evaluates to $(0, 1)$.
   - **Repaired statement**: `aut_J33_iff` (`DimFourOrbitsPart2.lean`) proves the exact automorphism characterization with $a_{12}^2 + \alpha a_{22}^2 = \alpha a_{33}$, and the Orbit 3 classification (`dim4_ext_J33_algClosed`, `dim4_ext_J33_one_real`, `dim4_ext_J33_neg_one_real`) passes directly via `equiv_J33Alt_J33_of_sq_add_one`, `aut_J33Alt_iff`, and `dim4_ext_J33_one_of_not_sq_add_one` without relying on the misprinted coordinate equations.

### Minor Typographical & Numbering Notes

- `main.tex:990`: The theorem statement writes *"Let $J$ be a Lie algebra"* instead of *"Let $J$ be a Jordan algebra"*; formalized as Jordan algebras in `isStepDescendant_centralExt_iff_paper` (`CohomologyAndSkjelbredSund.lean`).
- `main.tex:1561–1563`: In the $1$-dimensional central extension of $J_{2,2}$, the proof text writes $J_{2,1}$ and $J_{1,1}$ in place of $J_{2,2}$; formalized faithfully for `J22` in `DimThreeClassification.lean`.
- `main.tex:1989`, `main.tex:2088`, `main.tex:2373`, and `main.tex:2241–2547`: Minor notation slips in remarks/headers (`c' = \gamma c` vs. scaling of `c` at `main.tex:1989`; `a_{31} = \alpha_2 - \alpha_1` vs. `- \alpha_2 - \alpha_1` at `main.tex:2088`; real table header `J_{4,12}(\mathbb{R})` in place of `J_{4,11}(\mathbb{R})` at `main.tex:2373`; and temporary label shifts at `main.tex:2241–2547` before the canonical numbering in the Section 7.4 final real classification theorems, `main.tex:2615, 2666`).
- Standing nondegeneracy in parameterized families: As noted explicitly in `ModelsLowDim.lean` and `ModelsDimFourProps.lean`, `J33 K α`, `J43 K α`, `J45 K α`, and `J48 K α` have `α ≠ 0` as part of the paper's standing assumption $\alpha \in K^* / (K^*)^2$ (for completeness, `hasCentralComponent_J33_zero` records the degenerate $\alpha = 0$ behavior).
