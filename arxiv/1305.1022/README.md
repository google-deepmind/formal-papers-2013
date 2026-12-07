# A New Approach to Decoding of Rational Irreducible Goppa code (`arXiv:1305.1022v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ahmed Drissi and Ahmed Asimi, *A New Approach to Decoding of Rational Irreducible Goppa code* (`arXiv:1305.1022v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All sound sections of the preprint — Sections II, III (rational binary Goppa codes, three-way characterization, minimum distance and square-free doubling, syndrome linearity and extended syndrome periodicity), IV (circular Newton identity and matrix form), V (elementary circulant matrices and Galois-Fourier diagonalization over `𝔽_{2^m}`), and VII (circulant-matrix rank, Hankel uniqueness, and Galois-Fourier recovery for binary Vandermonde systems) — are proved in full in `namespace Papers.arxiv_1305_1022`, with explicit boundary-hypothesis clarifications backed by compiling counterexamples. Both the `𝔽_{2^m} → 𝔽₂^m` linear-system splitting claimed in Section VI and the coordinate-split decoding algorithm of Section VIII are formally refuted under all standing hypotheses of the paper (both structurally and concretely on a nontrivial irreducible binary Goppa code over `GF(8)`).

## Source & Attribution

- **Title**: *A New Approach to Decoding of Rational Irreducible Goppa code*
- **Author(s)**: Ahmed Drissi, Ahmed Asimi
- **Copyright**: Copyright © 2013 Ahmed Drissi, Ahmed Asimi (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1305.1022v2 (`arXiv:1305.1022v2`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All observations below refer to the arXiv preprint `arXiv:1305.1022v2` (sections, theorems, lemmas, and propositions as numbered in the preprint).

### Refuted Claims (Sections VI and VIII)

Two key claims in `arXiv:1305.1022v2` are false as stated under all standing hypotheses of the paper and are formally refuted under standard Lean axioms (with joint standing-hypothesis non-vacuity verified by `Papers.arxiv_1305_1022.gf8_goppa_standing_hypotheses_nonvacuous`):

- **Section VI ("FOR $F_{2^m}$ TO $F_2^m$", `arXiv:1305.1022v2`)**: Disproved by `Papers.arxiv_1305_1022.sectionVI_splitting_iff_entries_in_primeSubfield`, `Papers.arxiv_1305_1022.sectionVI_vandermonde_splitting_refuted`, and `Papers.arxiv_1305_1022.gf8_sectionVI_splitting_refuted`. Given an `𝔽₂`-basis `(ω₁, ..., ωₘ)` of `𝔽_{2^m}`, a matrix `A` with entries in `𝔽_{2^m}`, and `s = A v`, expanding `vⱼ = ∑_λ vⱼ^λ ω_λ` and `sᵢ = ∑_λ sᵢ^λ ω_λ` with `vⱼ^λ, sᵢ^λ ∈ 𝔽₂` yields the valid identity `sᵢ = ∑_λ (∑_j a_{ij} vⱼ^λ) ω_λ`, but does **not** imply `sᵢ^λ = ∑_j a_{ij} vⱼ^λ` (i.e., `A v^λ = s^λ`) because `∑_j a_{ij} vⱼ^λ` lies in `𝔽_{2^m}` rather than `𝔽₂`.
- **Section VIII ("Our decoding algorithm", `arXiv:1305.1022v2`)**: Disproved by `Papers.arxiv_1305_1022.paperDecodingAlgorithm_frobenius_invariant`, `Papers.arxiv_1305_1022.paperDecodingAlgorithm_fails_of_sq_mem`, and `Papers.arxiv_1305_1022.gf8_sectionVIII_decoding_algorithm_refuted`. The decoding algorithm takes the `𝔽₂`-coordinate sequences `(Sⱼ^λ)` of the extended syndromes `Sⱼ ∈ 𝔽_{2^m}` in the natural basis `{1, α, ..., α^{m-1}}`, forms `Q^λ(X) = ∑_{t=0}^{2^m - 2} S_{2^m - 2 - t}^λ X^t ∈ 𝔽₂[X]`, sets `eᵢ^λ = 1` iff `Q^λ(αᵢ) ≠ 0`, and outputs `eᵢ = 1` iff `(eᵢ^1, ..., eᵢ^m) ≠ 0`. Because every `Q^λ` has coefficients in `𝔽₂`, `Q^λ(x²) = (Q^λ(x))²`, so the output is necessarily Frobenius-invariant (`êᵢ = êⱼ` whenever `αⱼ = αᵢ²`) and fails to recover any weight-`1` error at a support point `αᵢ ∉ 𝔽₂` whose square `αᵢ²` also lies in the support `L` (in particular on the nontrivial irreducible binary Goppa code `Γ(GF(8)ˣ, X² + X + 1)` with a weight-`1` error within both `⌊r/2⌋ = 1` and `r = 2`).

Downstream results not formalized (depend on refuted Section VI splitting and Section VIII decoding algorithm): Correctness of the coordinate-split decoding algorithm of Section VIII (directly refuted above; Section IX contains only concluding remarks and no further formal statements).

### Boundary-Hypothesis Clarifications and Explanatory Notes

1. **Nonzero support (`0 ∉ L` / `xⱼ ≠ 0`) for index-`0` periodicity and circulant identities (Sections III.4, IV, VII)**:
   - In Section III.4 (`arXiv:1305.1022v2`), the extended syndrome sequence `Sⱼ = ∑ᵢ (eᵢ / g(αᵢ)) αᵢʲ` satisfies `S_{j + 2^m - 1} = Sⱼ` unconditionally for every `j ≥ 1` (`extendedSyndrome_add_period_of_pos`), and for all `j ≥ 0` when `αᵢ ≠ 0` for all `i` (`extendedSyndrome_add_period_of_ne_zero`). When `0 ∈ L`, periodicity fails at `j = 0` because `0^0 = 1 ≠ 0 = 0^{2^m - 1}` (`extendedSyndrome_zero_period_counterexample`).
   - Similarly, the matrix form of Newton's identity in Section IV (Lemma, `syndromeCirculantMatrix_mulVec_paddedLocatorVec`) requires `xⱼ ≠ 0` for all `j` (and `k < 2^m - 1` so that `(0, ..., 0, 1, σ₁, ..., σₖ)ᵀ` fits in length `2^m - 1`); including `x₁ = 0` yields `C_S w ≠ 0` (`matrix_newton_identity_zero_counterexample`).
   - Likewise, the rank identity `rg(C_S) = k` in Section VII, Lemma 1 (`rank_syndromeCirculantMatrix_eq_hammingNorm`) requires nonzero support `L ⊆ 𝔽_{2^m}ˣ`; with `L = (0)` and `v = (1)` over `GF(4)`, `C_S` is a permutation matrix of rank `3 ≠ 1` (`rank_syndromeCirculantMatrix_zero_support_counterexample`).
2. **Index `i = 0` in Section VII, Proposition 1**:
   - The statement of Section VII, Proposition 1 prints `Q(αⁱ) σ(αⁱ) = 0; ∀ i = 1, ..., 2^m - 2`, whereas its proof includes `i = 0` (`Q(1) σ(1) = 0`) and concludes `for all i = 0, 1, ..., 2^m - 2`. We formalize the full range `i : Fin (2 ^ m - 1)` (`syndromeCirculantMatrix_mulVec_eq_zero_iff`) and verify via `proposition1_drop_zero_index_counterexample` that omitting `i = 0` breaks the reverse implication.
3. **Section VI splitting and Section VIII decoding algorithm**:
   - Detailed in **Refuted Claims (Sections VI and VIII)** above. As an explanatory note, evaluating the *unsplit* `𝔽_{2^m}`-valued polynomial `Q(X) = ∑_{t=0}^{2^m - 2} S_{2^m - 2 - t} X^t ∈ 𝔽_{2^m}[X]` directly at `L i` (without decomposing `Sⱼ` into `𝔽₂`-basis coordinates) satisfies `Q(L i) = eᵢ g(L i)⁻¹ (L i)⁻¹` on distinct nonzero support `L ⊆ 𝔽_{2^m}ˣ` (`eval_syndromePoly_at_support`, `directSyndromeDecoder_extendedSyndrome_eq`), recovering every error vector `e` directly from exact extended syndromes.

## Module and Result Map

| Source section (`arXiv:1305.1022v2`) | Lean module | Key declarations (`Papers.arxiv_1305_1022.*`) |
| :--- | :--- | :--- |
| §II: `(X - α)⁻¹ mod g` | `GoppaCode.lean` | `invLinearMod`, `sub_eval_eq_X_sub_C_mul_sum`, `X_sub_C_mul_invLinearMod`, `degree_invLinearMod_lt` |
| §III.1–2: Goppa code & Theorem | `GoppaCode.lean` | `rationalGoppaCode`, `goppaControlMatrix`, `codewordLocatorPoly`, `goppaCode_characterization`, `rationalGoppaCode_eq_goppaCode` |
| §III.3: Correction capacity | `GoppaCode.lean` | `isUnit_goppaControlMatrix_submatrix`, `natDegree_add_one_le_hammingMinDist`, `unique_decoding_of_le_half_natDegree`, `exists_sq_eq_derivative_of_finite_charTwo`, `rationalGoppaCode_sq_eq_self_of_squarefree`, `two_mul_natDegree_add_one_le_hammingMinDist_of_squarefree`, `unique_decoding_of_le_natDegree_of_squarefree` |
| §III.4: Syndromes | `GoppaCode.lean` | `goppaSyndrome`, `extendedSyndrome`, `goppaSyndrome_add_codeword`, `extendedSyndrome_add_period_of_pos`, `extendedSyndrome_add_period_of_ne_zero`, `extendedSyndrome_zero_period_counterexample` |
| §IV: Newton identities (Theorem & Lemma) | `CirculantNewton.lean` | `newtonPowerSum`, `elemSymm`, `rootLocatorPoly`, `circular_newton_identity`, `syndromeCirculantMatrix`, `paddedLocatorVec`, `syndromeCirculantMatrix_mulVec_paddedLocatorVec`, `matrix_newton_identity_zero_counterexample` |
| §V: Circulant matrices (Lemmas 1–4) | `CirculantNewton.lean` | `elemCirculantMatrix`, `single_vecMul_elemCirculantMatrix_pow` (Lem. 1), `elemCirculantMatrix_pow_self` (Lem. 1), `rowCirculant_eq_sum_smul_elemCirculantMatrix_pow` (Lem. 2), `dftMatrix`, `dftInvMatrix`, `isUnit_dftMatrix`, `dftMatrix_inv_eq` (Lem. 3), `elemCirculantMatrix_eq_dft_diagonal`, `rowCirculant_eq_dft_diagonal`, `rank_rowCirculant_eq_card_eval_ne_zero` (Lem. 4) |
| §VI: `𝔽_{2^m} → 𝔽₂^m` | `DecodingRefutation.lean` | `basisCoordSplit`, `mulVec_eq_sum_basisCoordSplit`, `sectionVI_splitting_iff_entries_in_primeSubfield`, `sectionVI_vandermonde_splitting_refuted`, `gf8_sectionVI_splitting_refuted` |
| §VII: Binary Vandermonde solver (Lemmas 1–2, Propositions 1–2) | `VandermondeSolver.lean` | `binarySyndrome`, `syndromePoly`, `binaryVector_eq_one_iff_eval_codewordLocatorPoly_eq_zero`, `syndromeCirculantMatrix_eq_vandermonde_mul_diag_mul`, `rank_syndromeCirculantMatrix_eq_hammingNorm` (Lem. 1), `rank_syndromeCirculantMatrix_zero_support_counterexample`, `isUnit_syndromeHankelMatrix`, `unique_paddedLocatorVec_solution` (Lem. 2), `syndromeCirculantMatrix_mulVec_eq_zero_iff` (Prop. 1), `proposition1_drop_zero_index_counterexample`, `eval_syndromePoly_ne_zero_iff_eval_codewordLocatorPoly_eq_zero`, `filter_eval_codewordLocatorPoly_eq_filter_eval_syndromePoly`, `card_filter_eval_syndromePoly_eq_hammingNorm`, `binaryVector_eq_one_iff_eval_syndromePoly_ne_zero` (Prop. 2) |
| §VIII: Decoding algorithm | `DecodingRefutation.lean` | `paperDecodingAlgorithm`, `paperDecodingAlgorithm_frobenius_invariant`, `paperDecodingAlgorithm_fails_of_sq_mem`, `gf8_sectionVIII_decoding_algorithm_refuted`, `directSyndromeDecoder`, `directSyndromeDecoder_extendedSyndrome_eq`, `gf8_goppa_standing_hypotheses_nonvacuous` |

## Upstream Reuse

This package builds directly on canonical shared carriers and theorems:

- `PaperLib.InformationTheory.Coding.AlternantGoppa`: `InformationTheory.goppaCode`, `InformationTheory.goppaCode_sq_eq_self_of_binary_squarefree`, `InformationTheory.gf8_goppaPoly_ne_zero`.
- `PaperLib.LinearAlgebra.Matrix.CirculantSpectral`: `Matrix.rowCirculant`, `Matrix.circulantPoly`, `Matrix.rowCirculant_mulVec_pow`.
- `TauCeti.InformationTheory.Coding.Basic` and `TauCeti.InformationTheory.Coding.MinimumDistance.Basic`: `TauCeti.LinearCode`, `Set.hammingMinDist`.
- `Mathlib`: `GaloisField`, `IsPrimitiveRoot`, `Matrix.vandermonde`, `Multiset.esymm`, `Multiset.prod_X_sub_X_eq_sum_esymm`, `hammingNorm`, `hammingDist`, `Module.Basis`.
