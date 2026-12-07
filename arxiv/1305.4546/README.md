# Gröbner–Shirshov Bases for Some Lie Algebras (`arXiv:1305.4546`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Gröbner-Shirshov bases for some Lie algebras*
- **Author(s)**: Yuqun Chen, Yu Li, Qingyan Tang
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1305.4546 (`arXiv:1305.4546v1`); arXiv math.RA (2013)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Yuqun Chen, Yu Li, and Qingyan Tang, *"Gröbner-Shirshov bases for some Lie algebras"* (`arXiv:1305.4546`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization builds general Lyndon–Shirshov / Gröbner–Shirshov basis infrastructure for free Lie algebras over arbitrary commutative rings in `PaperLib/Algebra/Lie/LyndonShirshov/` and applies it to every definition, lemma, theorem, corollary, and remark of the paper inside `namespace Papers.arxiv_1305_4546`:

1. **Composition–Diamond Lemma for Lie Algebras over Commutative Rings (Section 2)**:
   - Associative Lyndon–Shirshov words (`FreeMonoid.IsALSW`), non-associative Lyndon–Shirshov words (`FreeMagma.IsNLSW`), standard bracketing (`FreeMonoid.stdBracket`), and Chen–Fox–Lyndon factorization (`FreeMonoid.cflFactor`).
   - Embedding `FreeLieAlgebra.toMonoidAlgebra : FreeLieAlgebra R X →ₗ[R] MonoidAlgebra R (FreeMonoid X)`, `R`-bases `FreeLieAlgebra.lyndonShirshovBasis` and `FreeLieAlgebra.nlswBasis`, injectivity (`FreeLieAlgebra.toMonoidAlgebra_injective`), and leading-word characterization (`FreeLieAlgebra.isALSW_leadingWord_toMonoidAlgebra`).
   - Lie special normal words (`FreeLieAlgebra.specialNormalWord`), composition–diamond equivalence over arbitrary commutative rings (`FreeLieAlgebra.composition_diamond_tfae`) and fields (`FreeLieAlgebra.composition_diamond_field_tfae`), and the `R`-module basis of `FreeLieAlgebra R X ⧸ LieIdeal.lieSpan R _ S` (`FreeLieAlgebra.IsLieGrobnerShirshovBasis.basisQuotient`).
2. **Gröbner–Shirshov Basis for Kukin's Lie Algebra `A_P` and Word Problem Undecidability (Section 3)**:
   - Construction of Kukin's Lie algebra `KukinLieAlgebra K relU relV` over any commutative ring `K` for a presented semigroup/monoid `P`, and proof over any field or nontrivial commutative ring (`[Nontrivial K]`) that `kukinGSBSet K relU relV` is a Gröbner–Shirshov basis (`isLieGrobnerShirshovBasis_kukinGSBSet`, `isLieGrobnerShirshovBasis_kukinGSBSet_field`, `isLieGrobnerShirshovBasis_kukinGSBSet_int`).
   - Word equivalence `kukin_word_eq_iff` (`u = v` in `P` iff `⌊z u⌋ = ⌊z v⌋` in `A_P`), many-one / one-one reduction (`kukin_wordProblem_manyOneReducible`, `kukin_wordProblem_oneOneReducible`), and undecidability of the word problem for finitely presented Lie algebras over any nontrivial commutative ring (`[Nontrivial K]`) (`kukin_wordProblem_undecidable`, `kukin_wordProblem_undecidable_int`).
3. **Gröbner–Shirshov Basis, `ℤ`-Freeness, and Iterated Semidirect Product Decomposition of Drinfeld–Kohno Lie Algebras `L_n` (Section 4)**:
   - Presentation `DrinfeldKohnoLie K n` and equivalence (`drinfeldKohnoEquiv`) with the reduced presentation `DrinfeldKohnoGSBLie K n` on `{t_{i,j} | 1 ≤ i < j ≤ n - 1}` for all `n : ℕ`.
   - Proof that `drinfeldKohnoGSBSet K n` is a Gröbner–Shirshov basis over any nontrivial commutative ring `K` (`[Nontrivial K]`) and over `ℤ` (`isLieGrobnerShirshovBasis_drinfeldKohnoGSBSet`, `isLieGrobnerShirshovBasis_drinfeldKohnoGSBSet_int`).
   - Explicit `K`-basis `drinfeldKohnoBasis` (for `[Nontrivial K]`), explicit `ℤ`-basis `drinfeldKohnoBasisInt`, and freeness of `DrinfeldKohnoLie K n` as a `K`-module for every commutative ring `K` (`moduleFree_drinfeldKohnoLie`).
   - Iterated semidirect product decomposition `L_n ≅ F_{n-2} ⋊ (F_{n-3} ⋊ (⋯ ⋊ F_1))` of free Lie algebras over any commutative ring `K` (`isIteratedFreeSemiDirect_drinfeldKohnoLie`, `isIteratedFreeSemiDirect_drinfeldKohnoLie_int`).

## Module Map

### Paper Modules (`Papers/arxiv_1305_4546/`)

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_1305_4546.lean` | Barrel entry point | Re-exports all paper modules |
| `Papers/arxiv_1305_4546/KukinDefs.lean` | Section 3 (pp. 7–8) | `KukinGen`, `embedWord`, `leftNormed`, `kukinMonoidRels`, `KukinLieAlgebra`, `kukinGSBSet`, `isLieMonicSet_kukinGSBSet` |
| `Papers/arxiv_1305_4546/KukinGSB.lean` | Section 3, Theorem 3.1 | `isLieGrobnerShirshovBasis_kukinGSBSet`, `isLieGrobnerShirshovBasis_kukinGSBSet_field`, `isLieGrobnerShirshovBasis_kukinGSBSet_int` |
| `Papers/arxiv_1305_4546/KukinWordProblem.lean` | Section 3, Corollary 3.2 | `kukin_word_eq_iff`, `kukin_wordProblem_oneOneReducible`, `kukin_wordProblem_manyOneReducible`, `kukin_wordProblem_undecidable` |
| `Papers/arxiv_1305_4546/DrinfeldKohnoDefs.lean` | Section 4 (pp. 10–11) | `DKFullGen`, `DrinfeldKohnoLie`, `DKGen`, `drinfeldKohnoGSBSet`, `DrinfeldKohnoGSBLie`, `drinfeldKohnoEquiv` |
| `Papers/arxiv_1305_4546/DrinfeldKohnoGSB.lean` | Section 4, Theorem 4.2 | `isLieMonicSet_drinfeldKohnoGSBSet`, `isLieGrobnerShirshovBasis_drinfeldKohnoGSBSet`, `isLieGrobnerShirshovBasis_drinfeldKohnoGSBSet_int` |
| `Papers/arxiv_1305_4546/DrinfeldKohnoBasis.lean` | Section 4, Corollary 4.3 | `DKIrrIdx`, `drinfeldKohnoBasis`, `drinfeldKohnoBasisInt`, `moduleFree_drinfeldKohnoLie` |
| `Papers/arxiv_1305_4546/DrinfeldKohnoSemiDirect.lean` | Section 4, Corollary 4.4 & final Remark | `dkSubalg`, `dkSubalgLieEquivFreeLieAlgebra`, `dkSubalg_directSum`, `dkTailSubalgEquivSemiDirect`, `isIteratedFreeSemiDirect_drinfeldKohnoLie` |

### Reusable Library Modules (`PaperLib/Algebra/Lie/LyndonShirshov/`)

| Module | Mathematical content |
|:--- |:--- |
| `PaperLib/Algebra/Lie/LyndonShirshov/ShirshovOrder.lean` | Shirshov lexicographic word order `FreeMonoid.ShirshovLex` and prefix-comparison properties |
| `PaperLib/Algebra/Lie/LyndonShirshov/ShirshovWords.lean` | Associative/non-associative Lyndon–Shirshov words (`IsALSW`, `IsNLSW`), standard bracketing, Chen–Fox–Lyndon factorization, and Shirshov special contexts |
| `PaperLib/Algebra/Lie/LyndonShirshov/FreeBasis.lean` | Universal enveloping / monoid algebra embedding `FreeLieAlgebra.toMonoidAlgebra`, Lyndon–Shirshov bases, injectivity, and leading-word theory |
| `PaperLib/Algebra/Lie/LyndonShirshov/LieContexts.lean` | Linear Lie contexts `FreeLieAlgebra.evalCtx`, special normal words, and Lie Gröbner–Shirshov definitions |
| `PaperLib/Algebra/Lie/LyndonShirshov/SingletonReduction.lean` | Shirshov elimination and singleton reduction for Lie ideals |
| `PaperLib/Algebra/Lie/LyndonShirshov/CompositionDiamond.lean` | Composition–Diamond lemma (`composition_diamond_tfae`, `composition_diamond_field_tfae`) and quotient `R`-basis (`IsLieGrobnerShirshovBasis.basisQuotient`) |
| `PaperLib/Algebra/Lie/LyndonShirshov/CompositionDiamondWitnesses.lean` | Non-vacuity witnesses for Lie Gröbner–Shirshov bases (empty set, abelianization, and non-GSB example) |

## Formalization Notes

- **Nontriviality for commutative-ring Gröbner–Shirshov bases**: The Gröbner–Shirshov basis and word-equivalence generalizations to arbitrary commutative rings `K` (`isLieGrobnerShirshovBasis_kukinGSBSet`, `kukin_word_eq_iff`, `kukin_wordProblem_undecidable`, `isLieGrobnerShirshovBasis_drinfeldKohnoGSBSet`) include `[Nontrivial K]` so that `1 ≠ 0` and leading terms of monic relations do not collapse. The freeness and iterated semidirect product results (`moduleFree_drinfeldKohnoLie`, `isIteratedFreeSemiDirect_drinfeldKohnoLie`) hold for every commutative ring `K`, handling `Subsingleton K` separately.
- **Range of `n` in Section 4**: The formalization defines `DrinfeldKohnoLie K n` and proves all Section 4 results for every `n : ℕ` (generalizing the paper's `n > 2` assumption; for `n ≤ 2`, `L_n` is trivial and isomorphic to `FreeLieAlgebra K Empty`).
- **Complete composition verification**: In `DrinfeldKohnoGSB.lean`, all nine intersection composition families `(1..3) ∧ (1..3)` and all inclusion compositions are verified explicitly, completing the five families left to the reader in the source proof of Theorem 4.2.
- **Duplicate LaTeX label in Section 4**: The source TeX uses `\label{cor1}` for both Corollary 4.3 and Corollary 4.4; these correspond to `DrinfeldKohnoBasis.lean` and `DrinfeldKohnoSemiDirect.lean`, respectively.

## Verification

All modules compile with zero `sorry`s and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), verified by `lake build` and `lake exe axioms --module Papers.arxiv_1305_4546`.
