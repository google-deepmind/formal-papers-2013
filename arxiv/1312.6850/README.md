# A Note on 2-Local Representations of $C^*$-Algebras

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Antonio M. Peralta, *"A note on 2-local representations of $C^*$-algebras"*, `arXiv:1312.6850v3`.

## Formalization Notes

The notes below record one statement discrepancy encountered while formalizing Antonio M. Peralta, *"A note on 2-local representations of $C^*$-algebras"* (`arXiv:1312.6850v3`). All theorems in Sections 1–3 hold unconditionally as stated.

---

### 1. Example 3.13 (`main.tex` lines 350–540 of `arXiv:1312.6850v3`)

#### Source statement

For Pop's linear map $T : M_2(\mathbb{C}) \to M_4(\mathbb{C})$,

$$
T\!\begin{pmatrix} a & b \\ c & d \end{pmatrix}
= \begin{pmatrix}
a & 0 & b & 0 \\
0 & a & 0 & c \\
c & 0 & d & 0 \\
0 & b & 0 & d
\end{pmatrix},
$$

Example 3.13 asserts (`main.tex` line 350): *"We claim that $T$ is not a local $^*$-homomorphism."* To argue by contradiction at the test matrix

$$
X_0 = \begin{pmatrix} 1 & 1 \\ 2 & 0 \end{pmatrix},
$$

the example computes candidate images of the matrix units under a hypothetical $\ast$-homomorphism $\pi : M_2(\mathbb{C}) \to M_4(\mathbb{C})$ satisfying $\pi(X_0) = T(X_0)$ (`main.tex` lines 485–520) and concludes (`main.tex` lines 520–540) that for

$$
A_1 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \qquad
A_2 = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix},
$$

one has $\pi(A_1 A_2) \neq \pi(A_1)\,\pi(A_2)$.

#### Note

As established in Example 3.14 of the same paper (`main.tex` line 560), every matrix $X \in M_2(\mathbb{C})$ is unitarily equivalent to its transpose: there exists a unitary matrix $U \in M_2(\mathbb{C})$ such that $U^* X U = X^t$. Since $T(X)$ interleaves $X$ on rows/columns $\{1, 3\}$ and $X^t$ on rows/columns $\{2, 4\}$, the map

$$
\Phi_U(Y) := \text{interleave}(Y,\; U^* Y U)
$$

is a unital $\ast$-homomorphism $M_2(\mathbb{C}) \to M_4(\mathbb{C})$ satisfying $\Phi_U(X) = T(X)$. Consequently, Pop's map $T$ **is** a local unital $\ast$-homomorphism on all of $M_2(\mathbb{C})$.

In particular, for $X_0 = \begin{pmatrix} 1 & 1 \\ 2 & 0 \end{pmatrix}$, the real orthogonal unitary matrix

$$
U_0 = \frac{1}{\sqrt{10}} \begin{pmatrix} -1 & -3 \\ -3 & 1 \end{pmatrix}
$$

satisfies $U_0^* X_0 U_0 = X_0^t$, and the basis-matrix formulas derived in `main.tex` lines 485–520 coincide entrywise with the genuine unital $\ast$-homomorphism $\pi = \Phi_{U_0}$, which satisfies $\pi(A_1 A_2) = \pi(A_2) = \pi(A_1)\,\pi(A_2)$ rather than $\pi(A_1 A_2) \neq \pi(A_1)\,\pi(A_2)$.

#### Lean counterexamples and verified statements

- **Disproof of the non-local-$\ast$-homomorphism claim (pointwise on all of $M_2(\mathbb{C})$)**: `Papers.arxiv_1312_6850.popMap_isLocalStarHom` (`Papers/arxiv_1312_6850/Examples.lean`) and `Papers.arxiv_1312_6850.popMap_isLocalStarHom_pred` (`Papers/arxiv_1312_6850/MainResults.lean`) prove that for every $X \in M_2(\mathbb{C})$ there exists a unital $\ast$-homomorphism $\Phi : M_2(\mathbb{C}) \to M_4(\mathbb{C})$ with `popMap X = Φ X`.
- **Explicit witness at $X_0 = \begin{pmatrix} 1 & 1 \\ 2 & 0 \end{pmatrix}$**: `Papers.arxiv_1312_6850.popMap_witness_starAlgHom` (`Papers/arxiv_1312_6850/Examples.lean`) constructs $\Phi_0 = \text{popUnitaryStarAlgHom } U_0$ and verifies both `Φ₀ X₀ = popMap X₀` and `Φ₀ (A₁ * A₂) = Φ₀ A₁ * Φ₀ A₂`.
- **Verified valid properties of Pop's map in Example 3.13**: `Papers.arxiv_1312_6850.popMap_one`, `Papers.arxiv_1312_6850.popMap_isJordanStarHom`, `Papers.arxiv_1312_6850.popMap_not_mul`, `Papers.arxiv_1312_6850.popMap_not_preservesZeroProducts`, `Papers.arxiv_1312_6850.popMap_not_preservesZeroProducts_pred`, and `Papers.arxiv_1312_6850.popMap_not_isTwoLocalHom` verify all remaining assertions of Example 3.13 (that $T$ is a unital Jordan $\ast$-homomorphism which is neither multiplicative, zero-product preserving, nor 2-local).

## Source & Attribution

- **Title**: A note on 2-local representations of $C^*$-algebras
- **Author**: Antonio M. Peralta
- **Source**: https://arxiv.org/abs/1312.6850 (`arXiv:1312.6850v3`, submitted 24 December 2013; revised 30 July 2014)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Public-Domain Dedication & Disclaimer of Warranties**: The source preprint was dedicated to the public domain by the author via the Creative Commons Public Domain Dedication (https://creativecommons.org/licenses/publicdomain/) and is provided without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-1312.6850*` (together with `README.md`) are an AI-generated formalization adapted from `arXiv:1312.6850v3`. No endorsement by or affiliation with the original author is implied.

## Scope & Foundations

Every formalizable definition, lemma, proposition, theorem, corollary, remark, problem equivalence, and concrete example in `arXiv:1312.6850v3` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms, external axiomatized theorems, or unproven conjecture hypotheses are used.

The formalization works throughout on general (not necessarily unital, not necessarily finite-dimensional) complex `NonUnitalCStarAlgebra` and unital `CStarAlgebra` carriers, concrete von Neumann algebras `VonNeumannAlgebra H`, double-centralizer multiplier algebras `𝓜(ℂ, A)`, enveloping von Neumann algebras `CStarAlgebra.envelopingVonNeumann A` (isometrically identified with the Banach bidual `StrongDual ℂ (StrongDual ℂ A)` via the Sherman–Takeda theorem), continuous-function spaces `C₀(L, ℂ)`, and matrix algebras `Matrix (Fin n) (Fin n) ℂ`.

In Example 3.13, a single statement discrepancy in a $4 \times 4$ matrix product calculation is documented in `## Formalization Notes` and accompanied by compiling witnesses (`Papers.arxiv_1312_6850.popMap_isLocalStarHom` and `Papers.arxiv_1312_6850.popMap_witness_starAlgHom`) showing that Pop's map $M_2(\mathbb{C}) \to M_4(\mathbb{C})$ is in fact a local $\ast$-homomorphism while still failing zero-product preservation and 2-locality.

## Mathematical Overview & Module Map

### Companion Reusable Infrastructure (`PaperLib/Analysis/`)

- `PaperLib/Analysis/BanachAlgebra/NonUnitalGKZ.lean`: Żelazko's non-unital spectral-selection theorem (`LinearMap.map_mul_of_forall_mem_quasispectrum`), multiplicativity and automatic $\ast$-preservation of complex-linear local homomorphisms into $\mathbb{C}$ (`LinearMap.toNonUnitalStarAlgHomOfLocalComplex`), point-evaluation characterization of nonzero characters and local homomorphisms on $C_0(L, \mathbb{C})$ (`ZeroAtInftyContinuousMap.existsUnique_eval_of_ne_zero`, `ZeroAtInftyContinuousMap.existsUnique_eval_of_local_ne_zero`), and the real-scalar $C([0, 1], \mathbb{R})$ integral counterexample (`realUnitIntervalIntegral`).
- `PaperLib/Analysis/VonNeumannAlgebra/LocalHom.lean`: Borel spectral step-function norm approximation of self-adjoint operators in a von Neumann algebra, Pop's multiplicativity theorem for bounded local homomorphisms on commutative von Neumann algebras (`VonNeumannAlgebra.pop_localHom_mul_of_comm`), and Jordan ($\ast$-)homomorphism consequences on arbitrary von Neumann algebras (`VonNeumannAlgebra.localHom_map_sq`, `VonNeumannAlgebra.localStarHom_isJordanStarHom`).
- `PaperLib/Analysis/CStarAlgebra/EnvelopingVNA.lean` & `PaperLib/Analysis/CStarAlgebra/BidualMultiplier.lean`: universal representation and enveloping von Neumann algebra `CStarAlgebra.envelopingVonNeumann A`, isometric embedding `CStarAlgebra.envelopingMultiplierRep` of the multiplier algebra `𝓜(ℂ, A)` and its two-sided idealizer characterization (`CStarAlgebra.envelopingMultiplier_mem_range_iff`), non-unital Kaplansky density, Grothendieck–Takeda Jordan decomposition of dual functionals, the Sherman–Takeda bidual isomorphism `CStarAlgebra.shermanTakedaEquiv`, Arens regularity (`CStarAlgebra.arensMul_eq_arensMulRev`), and the ultraweakly continuous enveloping bitranspose `CStarAlgebra.envelopingBitranspose` (preserving squares of Jordan maps and `star` of $\ast$-maps).
- `PaperLib/Analysis/CStarAlgebra/ZeroProduct.lean`: the Alaminos–Brešar–Extremera–Villena weighted multiplicativity identity $T(1)\,T(x y) = T(x)\,T(y)$ for bounded zero-product preserving maps from unital $C^*$-algebras into normed algebras (`CStarAlgebra.map_one_mul_map_mul_of_mul_eq_zero`), multiplicativity of bounded Jordan zero-product preservers (`CStarAlgebra.map_mul_of_jordan_of_mul_eq_zero`), and $M_2(\mathbb{C})$ sharpness witnesses.

### Paper Modules (`Papers/arxiv-1312.6850/`, namespace `Papers.arxiv_1312_6850`)

| Source section / item (`arXiv:1312.6850v3`) | Module | Key Lean declarations (in `Papers.arxiv_1312_6850`) |
|:--- |:--- |:--- |
| Section 2: Jordan product, quadratic operator $U_a$, Jordan ($\ast$-)homomorphisms & automatic continuity | `Defs.lean`, `MainResults.lean` | `jordanMul`, `quadraticOp`, `IsJordanHom`, `IsJordanStarHom`, `IsJordanStarHom.continuous`, `IsJordanHom.envelopingBitranspose`, `IsJordanStarHom.envelopingBitranspose` |
| Section 2: JB$^*$-triple product, Jordan triple identity, $\| \{x,x,x\} \| = \|x\|^3$, odd triple powers, triple cube root $a^{[1/3]}$ | `Defs.lean` | `tripleProd`, `tripleProd_jordan_identity`, `norm_tripleProd_self`, `oddTriplePow`, `tripleProd_oddTriplePow`, `tripleCubeRoot`, `tripleCubeRoot_mul_star_mul`, `tripleCubeRoot_mul_tripleCubeRoot_eq_zero` |
| Sections 1 & 3: Local / 2-local ($\ast$-)homomorphisms, orthogonality, zero products, Lemma 3.1 | `Defs.lean` | `IsLocalHom`, `IsLocalStarHom`, `IsTwoLocalHom`, `IsTwoLocalStarHom`, `IsLocalStarHom.continuous`, `IsLocalHom.comp_hom`, `IsLocalStarHom.comp_starHom`, `IsLocalStarHom.map_nonneg` |
| Proposition 3.2, Corollary 3.3, real $C([0,1],\mathbb{R})$ remark | `MainResults.lean`, `NonUnitalGKZ.lean` | `IsLocalHom.evalCompNonUnitalStarAlgHom`, `IsLocalHom.existsUnique_eval_of_eval_comp_ne_zero`, `IsLocalHom.toNonUnitalStarAlgHomZeroAtInfty`, `IsLocalHom.toNonUnitalStarAlgHomOfCommCodomain`, `IsLocalHom.isJordanStarHom_of_commCodomain`, `realUnitIntervalIntegral` |
| Proposition 3.4, Corollary 3.5, Lemma 3.6 | `Defs.lean`, `MainResults.lean` | `IsTwoLocalHom.isJordanHom`, `IsTwoLocalStarHom.isJordanStarHom`, `IsLocalHom.isJordanHom_vonNeumann`, `IsLocalStarHom.isJordanStarHom_vonNeumann`, `IsTwoLocalStarHom.isOrthogonalityPreserving`, `IsTwoLocalHom.preservesZeroProducts` |
| Proposition 3.7: zero-product preservation of $T^{**}\rvert_{M(A)}$ | `MainResults.lean` | `bidualMultiplierMap`, `PreservesZeroProducts.bidualMultiplierMap`, `PreservesZeroProducts.arensMul_bidualMultiplier` |
| Compact-$G_\delta$ & range projections, Theorem 3.8, Remark 3.11 | `MainResults.lean`, `ZeroProduct.lean` | `IsCompactGDeltaProj`, `IsRangeProj`, `IsJordanHom.map_mul_of_preservesZeroProducts`, `IsJordanHom.toNonUnitalAlgHomOfPreservesZeroProducts`, `IsJordanHom.envelopingBitranspose_idempotent_identities`, `IsJordanHom.map_mul_mid_of_mul_eq_zero`, `IsJordanHom.envelopingBitranspose_map_mul` |
| Theorem 3.9, Corollary 3.10, Problem 3.12 | `MainResults.lean` | `IsTwoLocalHom.map_mul`, `IsTwoLocalHom.toNonUnitalAlgHom`, `IsTwoLocalStarHom.toNonUnitalStarAlgHom`, `IsTwoLocalRep.toNonUnitalAlgHom`, `IsTwoLocalStarRep.toNonUnitalStarAlgHom`, `IsTwoLocalStarHom.exists_nonUnitalStarAlgHom_iff_isLinearMap`, `IsTwoLocalHom.exists_continuous_nonUnitalAlgHom_iff_isLinearMap` |
| Examples 3.13 & 3.14, plus $C_0(\mathbb{R}, \mathbb{C})$ shift | `Examples.lean`, `MainResults.lean` | `popMap`, `popMap_isJordanStarHom`, `popMap_isLocalStarHom_pred`, `popMap_witness_starAlgHom`, `popMap_not_isTwoLocalHom`, `exists_unitary_conj_eq_transpose`, `matrixTwoTransposeMap`, `matrixTwoTransposeMap_isLocalStarHom_pred`, `realShiftStarAlgHom` |
