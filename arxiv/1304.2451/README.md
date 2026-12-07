# Formalization of *Multihomogeneous Normed Algebras and Polynomial Identities* (`arXiv:1304.2451v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Leandro Cioletti, José Antônio Freitas, and Dimas José Gonçalves, *Multihomogeneous Normed Algebras and Polynomial Identities* (`arXiv:1304.2451v1`, `main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Multihomogeneous Normed Algebras and Polynomial Identities*
- **Author(s)**: Leandro Cioletti, José Antônio Freitas, Dimas José Gonçalves
- **Copyright**: Copyright © 2013 Leandro Cioletti, José Antônio Freitas, Dimas José Gonçalves (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1304.2451 (`arXiv:1304.2451`, `arXiv:1304.2451v1`); arXiv math.RA (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

The paper works with non-unital associative algebras over $F \in \{\mathbb{R}, \mathbb{C}\}$. The formalization proves every definition, proposition, lemma, theorem, corollary, example, and finite-field remark in natural generality under standard Lean axioms:

- **Normed-algebra setting (Proposition 1, Lemma 8)**: generalized to any `[NormedField F]`.
- **Complete-field & quotient closedness (Theorem 3, Proposition 9)**: generalized to any `[NontriviallyNormedField F] [CompleteSpace F]`.
- **Grabiner's theorem & nilpotency corollaries (Theorem 4, Corollaries 5–6)**: generalized to any `[NontriviallyNormedField F] [CharZero F]` (`[CompleteSpace F]` added for Corollary 6); Corollaries 5 and 6 omit the redundant `IsPI F A` hypothesis because nilness of $C(A)$ or $C(F\langle X\rangle / \mathrm{Id}(A))$ already yields a monomial polynomial identity of $A$.
- **Multihomogeneous invariance (Theorem 7)**: generalized to any `[Field F] [Infinite F]`, paired with the explicit `ZMod 2` counterexample showing that infinitude of the field is essential.

All declarations for this paper live strictly inside `namespace Papers.arxiv_1304_2451`.

## Module Map

- [Papers/arxiv-1304.2451.lean](Papers/arxiv_1304_2451/) — root export umbrella.
- [Papers/arxiv_1304_2451/Defs.lean](Papers/arxiv_1304_2451/Defs.lean) — `NonUnitalAlgebraNorm`, `WithAlgebraNorm`, tuple multidegrees `tupleToMultidegree` / `tupleMultidegreePart`, Definition 2 (`IsMultihomogeneousNorm`), `idIdeal`, and the quotient normed-space instance.
- [Papers/arxiv_1304_2451/Basic.lean](Papers/arxiv_1304_2451/Basic.lean) — $\ell^1$ MN-algebra witness (`l1FreeNorm`), Proposition 1 (`identities_of_completion_of_isPI`), truncation/padding identities, Lemma 8 (`tendsto_multidegreePart_of_isMultihomogeneousNorm`), and Proposition 9 (`isClosed_idIdeal`).
- [Papers/arxiv_1304_2451/Main.lean](Papers/arxiv_1304_2451/Main.lean) — Theorem 3 (`identities_in_banach_quotient`, `exists_banach_PI_algebra_with_same_identities`), Theorem 4 (`banach_nil_isNilpotent`), Corollary 5 (`isNilpotent_of_isPrincipalNil_completion`), Corollary 6 (`isNilpotent_of_isPrincipalNil_completion_quotient`), Theorem 7 (`multidegreePart_satisfiesPoly_of_infinite`), finite-field counterexample, and joint non-vacuity/sharpness witnesses.
- `## Formalization Notes` — statement discrepancy log (`None.`).

Shared paper-independent foundations promoted to `PaperLib/`:

- [PaperLib/Analysis/BanachAlgebra/NilNilpotent.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BanachAlgebra/NilNilpotent.lean) — Grabiner's theorem (`IsPrincipalNil.isNilpotent_of_complete`, `IsPrincipalNil.exists_lift_ofFin_eq_zero_of_complete`) and non-degenerate / sharpness witnesses (`StrictUpper3Real`, `StrictUpperDirectSumReal`, `ℝ`).
- [PaperLib/Algebra/PolynomialIdentity/NonUnitalHomogeneous.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/PolynomialIdentity/NonUnitalHomogeneous.lean) — multihomogeneous components (`multidegreePart`, `multidegreeSubmodule`, `instModuleFiniteMultidegreeSubmodule`), non-unital $T$-ideal quotient reciprocity (`ordinaryTIdeal_quotient_eq`), infinite-field multihomogeneous invariance (`SatisfiesPoly.multidegreePart_of_infinite`), and `ZMod 2` counterexample.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_1304_2451.*`) | Notes |
|:--- |:--- |:--- |
| Normed algebra (`L262–L267`) | `NonUnitalAlgebraNorm`, `WithAlgebraNorm` | Unbundled algebra norm & canonical normed wrapper |
| Proposition 1 (`identities-of-C(A)`, `L189–L191`, `L326–L332`) | `ordinaryTIdeal_completion_eq`, `isPI_completion_iff`, `identities_of_completion_of_isPI` | Unconditional `Id(C(A)) = Id(A)` + PI preservation |
| Multihomogeneous components (`L198–L202`, `L297–L307`) | `tupleToMultidegree`, `tupleMultidegreePart`, `tupleMultidegreeSubmodule` | Supports both `ℕ →₀ ℕ` and `Fin m → ℕ` |
| Definition 2 (`L204–L212`) | `IsMultihomogeneousNorm`, `isMultihomogeneousNorm_iff_tuple` | Multihomogeneous norm and MN-algebra definition |
| $\ell^1$ MN-algebra example (`L214–L217`) | `l1FreeNorm`, `isMultihomogeneousNorm_l1FreeNorm`, `instNontrivialWithL1FreeNorm` | Nontrivial MN-algebra witness |
| Theorem 3 (`identities-in-banach`, `L150–L152`, `L194–L195`, `L226–L232`, `L388–L394`) | `ordinaryTIdeal_quotient_idIdeal_eq`, `ordinaryTIdeal_completion_quotient_eq`, `identities_in_banach_quotient`, `exists_banach_PI_algebra_with_same_identities` | Quotient reciprocity + Banach PI existence |
| Theorem 4 (`banachnilnilpotente`, `L236–L238`) | `banach_nil_isNilpotent`, `banach_nil_exists_prod_eq_zero` | Grabiner (1969) over characteristic-zero nontrivially normed fields |
| Corollary 5 (`CAnilthenAnilpot`, `L244–L246`, `L397–L402`) | `isNilpotent_of_isPrincipalNil_completion` | Generalized by omitting redundant `IsPI` hypothesis |
| Corollary 6 (`quotnilthenAnilp`, `L250–L256`, `L404–L408`) | `isNilpotent_of_isPrincipalNil_completion_quotient` | Generalized by omitting redundant `IsPI` hypothesis |
| Theorem 7 (`identpolhomopol`, `L311–L315`) & Remark (`L320`) | `multidegreePart_satisfiesPoly_of_infinite`, `tupleMultidegreePart_satisfiesPoly_of_infinite`, `finite_field_multihomogeneous_counterexample` | Giambruno–Zaicev Thm 1.3.2 + `ZMod 2` sharpness |
| Padding/truncation (`L334–L339`) & Lemma 8 (`multihomogenous-convergence`, `L342–L355`) | `tupleMultidegreePart_eq_truncate`, `tupleMultidegreePart_eq_pad`, `tendsto_multidegreePart_of_isMultihomogeneousNorm`, `tendsto_tupleMultidegreePart_of_isMultihomogeneousNorm` | Component continuity under multihomogeneous norms |
| Proposition 9 (`prop-multigraded`, `L357–L377`) & quotient norm (`L220–L224`, `L379–L382`) | `isClosed_idIdeal`, `isClosed_idIdeal_and_ne_bot_of_isPI`, `quotient_norm_eq` | Closed nonzero $T$-ideal and infimum quotient norm |
| Joint non-vacuity & sharpness checks | `strictUpper3Real_joint_witness`, `grabiner_sharpness_witnesses` | Jointly satisfied on `StrictUpper3Real` with `l1FreeNorm ℝ` |
