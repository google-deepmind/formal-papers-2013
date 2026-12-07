# Characterizing Derivations for Any Nest Algebras on Banach Spaces (`arXiv:1311.5276v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Characterizing derivations for any nest algebras on Banach spaces by their behaviors at an injective operator*
- **Author(s)**: Yanfang Zhang, Jinchuan Hou, Xiaofei Qi
- **Copyright**: Copyright © 2013 Yanfang Zhang, Jinchuan Hou, Xiaofei Qi (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1311.5276 (`arXiv:1311.5276v1`); arXiv math.FA (November 2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Axiom Scope

This directory formalizes Yanfang Zhang, Jinchuan Hou, and Xiaofei Qi, *"Characterizing derivations for any nest algebras on Banach spaces by their behaviors at an injective operator"* (`main.tex`, `arXiv:1311.5276v1`).

- **Axiom profile**: All declarations in `Papers.arxiv_1311_5276` and the underlying shared Banach-space nest algebra foundations in `PaperLib/Analysis/NestAlgebra/BanachNest.lean` are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- **Scope**: Formalizes all 18 formal mathematical results of `main.tex`: Theorem 1.1, Corollary 1.2, Lemmas 2.1–2.6, and all 10 Claims (Lemma 2.2 Claims 1–3, Lemma 2.3 Claims 1–3, Section 3 Claims 1.1–1.2, and Section 3 Claims 3.1–3.2), plus non-degenerate finite-dimensional (`Fin 2 → ℂ`) and infinite-dimensional (`ℓ¹(ℤ)`) non-vacuity witnesses.
- **Section 2 informal remark notes**: Three informal side remarks in Section 2 (`main.tex:191-195,486-487`) concerning norm-density of `𝒟₂(𝒩)` in `X*` and properness / characterization of `𝒟₁(𝒩) = X` and `𝒟₂(𝒩) = X*` fail on general non-reflexive or non-separable Banach spaces. Explicit counterexamples on `ℓ¹(ℤ)`, `ℓ²(ℤ ⊕ₗ ω₁)`, and `ℓ²(ω₁ᵒᵈ ⊕ₗ ℤ)` are proved in `ErrataL1.lean` and `Errata.lean` and documented in [Formalization Notes](#formalization-notes). None of those remarks are needed by Lemma 2.4, Section 3, Theorem 1.1, or Corollary 1.2.

## Module Map

### Reusable Banach-Space Nest Foundations
- `PaperLib/Analysis/NestAlgebra/BanachNest.lean`: `BanachNest.dualAnnihilator`, `BanachNest.IsNest`, `BanachNest.predSubspace`, `BanachNest.succSubspace`, `BanachNest.nestAlgebra`, `BanachNest.inv_smul_one_sub_mem_nestAlgebra`, `BanachNest.smulRight_mem_nestAlgebra_iff` (Ringrose–Spivac rank-one criterion), `BanachNest.leftDenseSubspace` (`𝒟₁(𝒩)`), `BanachNest.rightAnnihilatorSubspace` (`𝒟₂(𝒩)`), and `BanachNest.fin2Chain`.

### Paper Formalization (`namespace Papers.arxiv_1311_5276`)
- `Papers/arxiv-1311.5276.lean`: Top-level module re-exporting all submodules below.
- `Papers/arxiv_1311_5276/Defs.lean`: `IsDerivation`, `IsDerivableAt`, `IsAllDerivablePoint`, `lemma_2_1`, rank-two/infinite-dimensional linear-algebra helpers, and rank-one resolvent factorization `smul_one_sub_smulRight_inv_spec`.
- `Papers/arxiv_1311_5276/DerivableLemmas.lean`: `lemma_2_5` (`δ 1 = 0`), `lemma_2_6_denseRange`, `lemma_2_6_injective`, `idemNil_of_derivableAt`, and `derivable_inv_mul` / `derivable_mul_inv` (Eqs. 3.1–3.2).
- `Papers/arxiv_1311_5276/UpperGapLemmas.lean`: `lemma_2_2_part1`, `lemma_2_2_claim1`–`lemma_2_2_claim3`, and `lemma_2_2` (`X₋ ≠ X`).
- `Papers/arxiv_1311_5276/LowerGapLemmas.lean`: `kappaSuccSubspace`, `smulRight_mem_nestAlgebra_of_mem_succSubspace`, `lemma_2_3_part1`, `lemma_2_3_claim1`–`lemma_2_3_claim3`, and `lemma_2_3` (`{0}₊ ≠ {0}`).
- `Papers/arxiv_1311_5276/ContinuousEndLemmas.lean`: `not_finiteDimensional_of_bot_lt`, `not_finiteDimensional_dualAnnihilator_of_lt_top`, `not_finiteDimensional_inf_ker`, `lemma_2_4_part1`, and `lemma_2_4` (`X₋ = X` and `{0}₊ = {0}`).
- `Papers/arxiv_1311_5276/CaseOneAndTwo.lean`: Section 3 Case 1 (`case_1_denseRange`, `case_1_injective`, `case_1`) and Case 2 (`case_2_denseRange`, `case_2_injective`, `case_2`).
- `Papers/arxiv_1311_5276/CaseThreeBeta.lean`: Section 3 Case 3 Eq. (3.8) (`case_3_eq_3_8`), resolvent eigenvector witnesses, and vanishing of `β` (`beta_eq_zero_denseRange`, `beta_eq_zero_injective`).
- `Papers/arxiv_1311_5276/CaseThree.lean`: Section 3 Case 3 (`case_3_denseRange`, `case_3_injective`, `case_3`).
- `Papers/arxiv_1311_5276/ErrataL1.lean`: Order-truncation nest helpers and `ℓ¹(ℤ)` counterexample (`errata_rightAnnihilatorSubspace_not_dense_l1_int`).
- `Papers/arxiv_1311_5276/Errata.lean`: `ℓ²(ℤ ⊕ₗ ω₁)` and `ℓ²(ω₁ᵒᵈ ⊕ₗ ℤ)` counterexamples (`errata_leftDenseSubspace_eq_top_pred_eq_top_l2_omega1`, `errata_rightAnnihilatorSubspace_eq_top_succ_eq_bot_l2_omega1`).
- `Papers/arxiv_1311_5276/MainTheorem.lean`: `theorem_1_1`, `allDerivablePoint_of_injective_or_denseRange`, `allDerivablePoint_of_isUnit_operator`, `corollary_1_2`, `theorem_1_1_nonvacuous_witness`, and `theorem_1_1_infDim_nonvacuous_witness`.

## Source-to-Lean Correspondence

| Paper Result (`main.tex`) | Lean Declaration (`Papers.arxiv_1311_5276`) |
| :--- | :--- |
| Derivations, derivable points, all-derivable points (`main.tex:58-77`) | `IsDerivation`, `IsDerivableAt`, `IsAllDerivablePoint` |
| Theorem 1.1 (`main.tex:127-134`) | `theorem_1_1`, `allDerivablePoint_of_injective_or_denseRange` |
| Corollary 1.2 (`main.tex:138-141`) | `allDerivablePoint_of_isUnit_operator`, `corollary_1_2` |
| Lemma 2.1 (`main.tex:203-206`) | `lemma_2_1` |
| Lemma 2.2 & Claims 1–3 (`main.tex:210-361`) | `lemma_2_2_part1`, `lemma_2_2_claim1`–`lemma_2_2_claim3`, `lemma_2_2` |
| Lemma 2.3 & Claims 1–3 (`main.tex:363-462`) | `lemma_2_3_part1`, `lemma_2_3_claim1`–`lemma_2_3_claim3`, `lemma_2_3` |
| Lemma 2.4 (`main.tex:463-665`) | `lemma_2_4_part1`, `lemma_2_4` |
| Lemma 2.5 (`main.tex:670-681`) | `lemma_2_5` |
| Lemma 2.6 (`main.tex:684-757`) | `lemma_2_6_denseRange`, `lemma_2_6_injective`, `idemNil_of_derivableAt` |
| Section 3 Eqs. (3.1)–(3.2) (`main.tex:777-786`) | `derivable_inv_mul`, `derivable_mul_inv` |
| Section 3 Case 1, Claims 1.1–1.2 (`main.tex:791-971`) | `case_1_denseRange`, `case_1_injective`, `case_1` |
| Section 3 Case 2 (`main.tex:973-977`) | `case_2_denseRange`, `case_2_injective`, `case_2` |
| Section 3 Case 3, Eq. (3.8), Claims 3.1–3.2 (`main.tex:1085-1295`) | `case_3_eq_3_8`, `beta_eq_zero_denseRange`, `beta_eq_zero_injective`, `case_3_denseRange`, `case_3_injective`, `case_3` |

## Formalization Notes

### Source Notes (`arXiv:1311.5276v1`)

Compiled source checked: `main.tex` (`arXiv:1311.5276v1`, November 2013).

All 18 formal mathematical results of `main.tex` (`Theorem 1.1`, `Corollary 1.2`, `Lemmas 2.1–2.6`, and all 10 embedded `Claims`) hold as stated and are proved in `Papers.arxiv_1311_5276` under standard Lean axioms without modifying their theorem statements.

Below we record three informal remarks in Section 2 (`main.tex:191-195` and the opening sentence of Lemma 2.4's proof at `main.tex:486-487`) that do not hold for general non-reflexive or non-separable complex Banach spaces, together with explicit counterexamples proved under standard Lean axioms. None of these remarks are used by Lemma 2.4, Section 3, Theorem 1.1, or Corollary 1.2.

---

### 1. Norm-Density of $\mathcal{D}_2(\mathcal{N})$ in $X^*$ (`main.tex:191-192,486-487`)

- **Source passage**: *"Note that $\mathcal{D}_1(\mathcal{N})$ is dense in $X$ and $\mathcal{D}_2(\mathcal{N})$ is dense in $X^*$."* (`main.tex:191-192`), reiterated in the opening sentence of the proof of Lemma 2.4 (`main.tex:486-487`: *"$\mathcal{D}_1(\mathcal{N})$ and $\mathcal{D}_2(\mathcal{N})$ are dense proper linear manifolds in $X$ and $X^*$, respectively"*).
- **Statement discrepancy**: While $\mathcal{D}_1(\mathcal{N})$ (`BanachNest.leftDenseSubspace 𝒩`) is always norm-dense in $X$ (`BanachNest.dense_leftDenseSubspace`), $\mathcal{D}_2(\mathcal{N})$ (`BanachNest.rightAnnihilatorSubspace 𝒩`) is weak$^*$-dense in $X^*$ rather than norm-dense when $X$ is non-reflexive.
- **Formal counterexample (`Papers/arxiv_1311_5276/ErrataL1.lean`)**:
  `Papers.arxiv_1311_5276.errata_rightAnnihilatorSubspace_not_dense_l1_int` constructs the bilateral coordinate nest `l1IntNest` on $X = \ell^1(\mathbb{Z})$ ($M_n = \{x \in \ell^1(\mathbb{Z}) \mid \forall k \ge n, x_k = 0\}$) and proves that `BanachNest.IsNest l1IntNest`, $2 \le \mathrm{rank}_\mathbb{C} X$, $X_- = X$, and $\{0\}_+ = \{0\}$, while `BanachNest.rightAnnihilatorSubspace l1IntNest` is not norm-dense in $X^*$ (every functional in $\mathcal{D}_2(\mathcal{N})$ vanishes on a non-empty tail of coordinate vectors and therefore has operator norm distance at least $1$ from the summation functional $x \mapsto \sum_{k \in \mathbb{Z}} x_k$).
- **Effect on the paper**: None. Lemma 2.4 and Section 3 only use norm-density of $\mathcal{D}_1(\mathcal{N})$ (`BanachNest.dense_leftDenseSubspace`) together with the inclusion of rank-one nest operators $x \otimes f \in \mathrm{Alg}\,\mathcal{N}$ into $\mathcal{D}_1(\mathcal{N}) \times \mathcal{D}_2(\mathcal{N})$ (`mem_leftDenseSubspace_and_rightAnnihilatorSubspace_of_smulRight_mem` in `ContinuousEndLemmas.lean`), never norm-density of $\mathcal{D}_2(\mathcal{N})$.

---

### 2. Properness and Equivalence $\mathcal{D}_1(\mathcal{N}) = X \iff X_- \neq X$ (`main.tex:193,486-487`)

- **Source passage**: *"Clearly, $\mathcal{D}_1(\mathcal{N}) = X$ if and only if $X_- \neq X$"* (`main.tex:193`), and properness of $\mathcal{D}_1(\mathcal{N})$ when $X_- = X$ (`main.tex:486-487`).
- **Statement discrepancy**: The implication $X_- \neq X \implies \mathcal{D}_1(\mathcal{N}) = X$ always holds (`BanachNest.leftDenseSubspace_eq_top_of_predSubspace_ne_top`), as does the converse on separable spaces. On non-separable Banach spaces, however, every vector has countable support while a nest may terminate in $X$ along an uncountable cofinality such as $\omega_1$.
- **Formal counterexample (`Papers/arxiv_1311_5276/Errata.lean`)**:
  `Papers.arxiv_1311_5276.errata_leftDenseSubspace_eq_top_pred_eq_top_l2_omega1` constructs the coordinate nest `l2IntOmega1Nest` on the complex Hilbert space $X = \ell^2(\mathbb{Z} \oplus_{\mathrm{lex}} \omega_1)$ ($M_i = \{x \mid \forall j \ge i, x_j = 0\}$) and proves that `BanachNest.IsNest l2IntOmega1Nest`, $2 \le \mathrm{rank}_\mathbb{C} X$, $X_- = X$, and $\{0\}_+ = \{0\}$, yet every vector $x \in \ell^2(\mathbb{Z} \oplus_{\mathrm{lex}} \omega_1)$ has countable support bounded below some $\alpha < \omega_1$, forcing $\mathcal{D}_1(\mathcal{N}) = X$.
- **Effect on the paper**: None. Properness of $\mathcal{D}_1(\mathcal{N})$ is not used in Lemma 2.4 or Section 3.

---

### 3. Properness and Equivalence $\mathcal{D}_2(\mathcal{N}) = X^* \iff \{0\} \neq \{0\}_+$ (`main.tex:194-195,486-487`)

- **Source passage**: *"$\mathcal{D}_2(\mathcal{N}) = X^*$ if and only if $\{0\} \neq \{0\}_+$"* (`main.tex:194-195`), and properness of $\mathcal{D}_2(\mathcal{N})$ when $\{0\}_+ = \{0\}$ (`main.tex:486-487`).
- **Statement discrepancy**: The implication $\{0\} \neq \{0\}_+ \implies \mathcal{D}_2(\mathcal{N}) = X^*$ always holds (`BanachNest.rightAnnihilatorSubspace_eq_top_of_succSubspace_ne_bot`), whereas the converse can fail on non-separable spaces whose dual elements have countable support along an anti-well-ordered tail $\omega_1^{\mathrm{op}}$.
- **Formal counterexample (`Papers/arxiv_1311_5276/Errata.lean`)**:
  `Papers.arxiv_1311_5276.errata_rightAnnihilatorSubspace_eq_top_succ_eq_bot_l2_omega1` constructs the coordinate nest `l2Omega1DualIntNest` on $X = \ell^2(\omega_1^{\mathrm{op}} \oplus_{\mathrm{lex}} \mathbb{Z})$ ($M_i = \{x \mid \forall j > i, x_j = 0\}$) and proves that `BanachNest.IsNest l2Omega1DualIntNest`, $2 \le \mathrm{rank}_\mathbb{C} X$, $X_- = X$, and $\{0\}_+ = \{0\}$, yet every $f \in X^*$ evaluates nonzero on only countably many basis vectors $e_i$ (by Bessel's inequality), placing $f \in M_\alpha^\perp$ for some $\alpha < \omega_1$ and forcing $\mathcal{D}_2(\mathcal{N}) = X^*$.
- **Effect on the paper**: None. Properness of $\mathcal{D}_2(\mathcal{N})$ is not used in Lemma 2.4 or Section 3.
