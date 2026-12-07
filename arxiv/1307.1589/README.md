# A Counterexample to a Question of Hof, Knill and Simon (`arXiv:1307.1589v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sébastien Labbé, *"A counterexample to a question of Hof, Knill and Simon"* (`arXiv:1307.1589v1`; *Electronic Journal of Combinatorics* 21(3) (2014), #P3.11), proved entirely under standard Lean axioms.

## Formalization Notes

1. **Section 3.2 (`article.tex:680`) and proof of Proposition 19 (`article.tex:893`), `arXiv:1307.1589v1` — erasing morphism at $k = 0$**:
   - **Compiled claim**: In Section 3.2 (`article.tex:680`), immediately after Proposition 15 characterizes $\mathrm{Stab}(\mathbf{x}_\gamma) = \{\varphi : \exists k \ge 0,\; \varphi(ac) = \gamma^k(ac) \text{ and } \varphi(ab) = \gamma^k(ab)\}$, the text states: *"If $k=0$, then $\varphi$ is the identity morphism."* The proof of Proposition 19 (`article.tex:893`) likewise states: *"We may suppose that $k\geq 1$ since $\varphi$ is not the identity."*
   - **Note**: Under the paper's standing convention—which explicitly admits erasing morphisms in $\mathrm{Stab}(\mathbf{x}_\gamma)$, such as $\gamma_0 : a \mapsto \varepsilon,\; b \mapsto acacab,\; c \mapsto acab$ (`article.tex:683-688`) and $\gamma_0^2$ (`article.tex:712-717`)—there is a second morphism satisfying $\varphi \circ \pi = \gamma^0 \circ \pi$, namely the erasing morphism
     $$\varphi_0 : a \mapsto \varepsilon,\quad b \mapsto ab,\quad c \mapsto ac.$$
     It satisfies $\varphi_0 \in \mathrm{Stab}(\mathbf{x}_\gamma)$, $\varphi_0 \circ \pi = \gamma^0 \circ \pi$, and $\varphi_0 \neq \mathrm{Id}$.
   - **Formalization & repair**: Defined as `Papers.arxiv_1307_1589.stabK0ErasingMorphism` (`Papers/arxiv_1307_1589/Defs.lean`), with the counterexample and non-vacuity verified under standard Lean axioms by `compLeft_pi_stabK0ErasingMorphism`, `memStabilizer_xGamma_stabK0ErasingMorphism`, `stabK0ErasingMorphism_ne_id`, `not_forall_eq_id_of_compLeft_pi_eq_gamma_pow_zero`, and `nonvacuous_compLeft_pi_eq_gamma_pow_zero` (`Papers/arxiv_1307_1589/NoClassP.lean`). The sharp classification for $k = 0$ is proved in `compLeft_pi_eq_gamma_pow_zero_iff` ($\varphi \circ \pi = \gamma^0 \circ \pi \iff \varphi = \mathrm{Id} \lor \varphi = \varphi_0$). Moreover, `not_hasConjugateInClassP_stabK0ErasingMorphism` and `one_le_of_expand_eq_gamma_pow` show that $\varphi_0$ has no conjugate in class $\mathcal{P}$, so Proposition 19, Theorem 10, and the disproof of Conjecture 1 all hold without modification.

2. **Lemma 8 (`article.tex:418-431`) and empty-word point-of-symmetry boundary (`article.tex:269-276`), `arXiv:1307.1589v1` — nonerasing hypothesis for common points of symmetry**:
   - **Compiled claim**: In Section 2.2 (`article.tex:269-276`), a word $w = w_0 \cdots w_{n-1}$ is defined to be symmetric if it is the product of two palindromes, and stated to satisfy this if and only if it has a point of symmetry $0 \le a \le n - 1$. In Section 2.3 (`article.tex:418-431`), Lemma 8 states that if a morphism $\varphi$ has a conjugate in class $\mathcal{P}$, then there exists $a \in \mathbb{N}$ such that for every $\alpha \in \mathcal{A}$, $\varphi(\alpha)$ is symmetric with a point of symmetry at $a \bmod |\varphi(\alpha)|$.
   - **Note**: For the empty word $\varepsilon$ ($n = 0$), $\varepsilon = \varepsilon \cdot \varepsilon$ is a product of two palindromes (`IsSymmetricWord []`), whereas the index range $0 \le a \le n - 1$ is empty so $\varepsilon$ admits no point of symmetry (`HasPointOfSymmetry [] a` is false for all $a \in \mathbb{N}$). Consequently, if an erasing morphism $\varphi$ has a conjugate in class $\mathcal{P}$—for example, on $\{x, y\}$, the class-$\mathcal{P}$ morphism $x \mapsto \varepsilon,\; y \mapsto y$ (with $p = \varepsilon$, $q_x = \varepsilon$, $q_y = y$)—then $\varphi(x) = \varepsilon$ is symmetric but has no point of symmetry $0 \le a < |\varphi(x)| = 0$.
   - **Formalization**: In `Papers/arxiv_1307_1589/SymmetricWords.lean`, `hasPointOfSymmetry_iff_exists_palindromes` (Lemma 5) holds for all finite words without restriction, while the equivalence `isSymmetricWord_iff_exists_hasPointOfSymmetry` carries the explicit nonempty guard `w ≠ []`. For Lemma 8, `isSymmetricWord_mapLetter_of_hasConjugateInClassP` proves unconditionally that $\varphi(\alpha)$ is symmetric for every letter $\alpha$, while the common point-of-symmetry statements `exists_common_pointOfSymmetry_of_hasConjugateInClassP` and `exists_nat_common_pointOfSymmetry_of_hasConjugateInClassP` add the explicit nonerasing hypothesis `IsNonerasingMorphism φ` (alongside the standing finite-alphabet assumption `[Finite α]` from Section 2.1). The main results (Proposition 19, Theorem 10, and the disproof of Conjecture 1) handle erasing morphisms directly and do not depend on Lemma 8.

## Source & Attribution

- **Title**: *A counterexample to a question of Hof, Knill and Simon*
- **Author(s)**: Sébastien Labbé
- **Copyright**: Copyright © 2013 Sébastien Labbé (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1307.1589 (`arXiv:1307.1589v1`); DOI: https://doi.org/10.37236/3758; Electronic Journal of Combinatorics 21 (2014) #P3.11
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, lemmas, propositions, theorems, and counterexample arguments proved in `article.tex` (`arXiv:1307.1589v1`) are formalized in `namespace Papers.arxiv_1307_1589` using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

Background context cited in the paper:
- **Theorem 2** (Tan 2007) and **Theorem 3** (Labbé 2008) in Section 1 are cited binary-alphabet motivation and are not used in the proofs.
- **Proposition 9** (`article.tex:445-447`, rigidity of Sturmian fixed points, Séébold (1998) / Richomme–Séébold (2012)) is invoked in the paper only for the Sturmian fixed point `w_μ`; our formalization proves `Stab(w_μ) = ⟨μ⟩` (`memStabilizer_wMu_iff_exists_pow_mu`, `isRigidWord_wMu`) directly under standard Lean axioms.
- Section 4 also poses two open questions (whether `Stab(x_γ)` is infinitely generated and whether a counterexample with irreducible incidence characteristic polynomial exists) and notes that the non-erasing restriction of `γ₀` has a class-`P` conjugate.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_1307_1589.lean` | Public re-export umbrella for the paper |
| `Papers/arxiv_1307_1589/Defs.lean` | Core definitions (§1–§3), Lemma 4 (Fine–Wilf), `abcdcbaxyzzyx` example, Conjecture 1, and morphisms `γ`, `μ`, `π`, `φ₀` (`stabK0ErasingMorphism`), `γ₀, γ₁, γ₂, γ₃` |
| `Papers/arxiv_1307_1589/SymmetricWords.lean` | Lemmas 5, 6, 7, mirror-image conjugacy in class `P`, and Lemma 8 |
| `Papers/arxiv_1307_1589/PalindromicFixedPoint.lean` | Sequence `(p_k)`, Lemma 11, Lemma 12 (`x_γ` is palindromic), Lemma 17 word identities, primitivity of `γ` |
| `Papers/arxiv_1307_1589/Stabilizer.lean` | Lemma 13, Lemma 14, direct rigidity of `w_μ`, Proposition 15 (`Stab(x_γ)`), and Lemma 18 |
| `Papers/arxiv_1307_1589/NoClassP.lean` | Lemma 17 points of symmetry & uniqueness, Lemma 16 (`γ^k` not conjugate to class `P`), parity invariants, `k = 0` stabilizer classification (`## Formalization Notes`), `k = 1` stabilizer morphisms, odd-length case of Proposition 19 |
| `Papers/arxiv_1307_1589/ExamplesAndMatrices.lean` | Section 1 examples (`ρ`, `θ`, `τ`), Section 3.2 `k = 2` and `k = 3` stabilizer morphisms and non-generation by `{γ₀, γ₁, γ₂, γ₃}`, Section 4 incidence matrix characteristic polynomials |
| `Papers/arxiv_1307_1589/MainTheorem.lean` | Even-length case and full Proposition 19, Theorem 10, disproof of Conjecture 1, and non-rigidity of `x_γ` |

## Paper-to-Lean Correspondence

| Paper Item (`article.tex`) | Lean Declaration (`Papers.arxiv_1307_1589.*`) |
|---|---|
| Conjecture 1 (L162–166) | `HofKnillSimonCorrectedConjecture`, disproved by `not_hofKnillSimonCorrectedConjecture_ternary` |
| §1 binary examples `ρ`, `θ`, `τ` (L112–160) | `rhoMorphism`, `isInClassP_rhoMorphism`, `thetaMorphism`, `not_isInClassP_thetaMorphism`, `isInClassP_thetaMorphism_sq`, `tauMorphism`, `not_isInClassP_tauMorphism`, `not_isInClassP_tauMorphism_reverse`, `hasConjugateInClassP_tauMorphism` |
| Lemma 4 (Fine and Wilf, L254–257) | `fine_and_wilf` |
| §2.2 example `abcdcbaxyzzyx` (L277–288) | `exampleSymmetricWord`, `hasPointOfSymmetry_exampleSymmetricWord_six` |
| Lemma 5 (L290–293) | `hasPointOfSymmetry_iff_exists_palindromes`, `isSymmetricWord_iff_exists_hasPointOfSymmetry` |
| Lemma 6 (L295–299) | `hasPointOfSymmetry_of_conjugate_left`, `hasPointOfSymmetry_of_conjugate_right` |
| Lemma 7 (L301–315) | `hasBoundedPeriod_gcd_of_two_pointsOfSymmetry`, `not_isPrimitiveWord_of_two_pointsOfSymmetry` |
| §2.3 mirror-image conjugacy in class `P` (L412–413) | `isRightConjugateMorphism_reverse_of_isInClassP`, `areConjugateMorphisms_reverse_of_isInClassP` |
| Lemma 8 (L418–431; see `## Formalization Notes`) | `isSymmetricWord_mapLetter_of_hasConjugateInClassP`, `exists_common_pointOfSymmetry_of_hasConjugateInClassP`, `exists_nat_common_pointOfSymmetry_of_hasConjugateInClassP` |
| Theorem 10 (L465–469) | `theorem_main` |
| Lemma 11 (L491–526) | `pWord_succ_eq_pPrevAca`, `pWord_add_two_eq`, `palindrome_pWord`, `not_palindrome_pPrevAca_append_pWord` |
| Lemma 12 (L528–540) | `isPalindromicInfiniteWord_xGamma` |
| Lemma 13 (L590–615) | `gamma_compLeft_pi_eq_pi_compRight_mu`, `mapsInfiniteWord_pi_wMu_xGamma`, `existsUnique_mapsInfiniteWord_pi_xGamma` |
| Lemma 14 (L617–635) | `odd_or_even_length_of_memStabilizer_xGamma` |
| Rigidity of `w_μ` (L638–641, L663–665) | `isSturmianMorphism_muMorphism`, `memStabilizer_wMu_iff_exists_pow_mu`, `isRigidWord_wMu` |
| Proposition 15 (L643–676) | `memStabilizer_xGamma_iff_exists_pow_gamma`, `stabilizerSet_xGamma_eq` |
| §3.2 `k = 0` stabilizer classification (L680, L893; see `## Formalization Notes`) | `stabK0ErasingMorphism`, `not_forall_eq_id_of_compLeft_pi_eq_gamma_pow_zero`, `nonvacuous_compLeft_pi_eq_gamma_pow_zero`, `compLeft_pi_eq_gamma_pow_zero_iff`, `not_hasConjugateInClassP_stabK0ErasingMorphism` |
| §3.2 `k = 1, 2, 3` stabilizer morphisms & non-generation (L681–784) | `eq_gamma0_or_gamma1_or_gamma2_or_gamma3_of_pow_one`, `compLeft_pi_eq_gamma_sq_iff`, `mem_stabilizerSet_xGamma_k2_morphisms`, `stabK3Morphism8`, `stabK3Morphism9`, `not_inGamma0123Monoid_stabK3Morphism8`, `not_inGamma0123Monoid_stabK3Morphism9` |
| Lemma 16 (L800–811) | `not_hasConjugateInClassP_gamma_pow` |
| Lemma 17 (L816–846) | `gamma_pow_ab_eq`, `gamma_pow_ac_eq`, `isSymmetricWord_gamma_pow_ab`, `isSymmetricWord_gamma_pow_ac`, `hasPointOfSymmetry_gamma_pow_ab`, `hasPointOfSymmetry_gamma_pow_ac` |
| Lemma 18 (L853–879) | `isPrimitiveWord_mu_expand_iff`, `isPrimitiveWord_gamma_expand_of_mem_range_pi`, `isPrimitiveWord_gamma_pow_ab`, `isPrimitiveWord_gamma_pow_ac` |
| Proposition 19 (L884–953) | `not_hasConjugateInClassP_of_memStabilizer_xGamma` |
| §4 non-rigidity of `x_γ` & incidence charpolys (L961–975) | `not_isRigidWord_xGamma`, `charpoly_muIncidenceMatrix`, `charpoly_gammaIncidenceMatrix` |
