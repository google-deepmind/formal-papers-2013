# Remarks on the Tensor Degree of Finite Groups

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ahmad M. A. Alghamdi and Francesco G. Russo, *"Remarks on the tensor degree of finite groups"*, [`arXiv:1309.5983v2`](https://arxiv.org/abs/1309.5983v2), *Filomat* 28 (2014), 1929–1933.

## Formalization Notes

All citations below refer to the compiled LaTeX body of Ahmad M. A. Alghamdi and Francesco G. Russo, *"Remarks on the tensor degree of finite groups"* (`arXiv:1309.5983v2`, `main.tex`). Each item is witnessed by a compiling Lean counterexample on finite groups satisfying every standing and local assumption of the paper in [`ErrataCounterexamples.lean`](Papers/arxiv_1309_5983/ErrataCounterexamples.lean), alongside its repaired Lean formulation in [`OrbitSum.lean`](Papers/arxiv_1309_5983/OrbitSum.lean) or [`Bounds.lean`](Papers/arxiv_1309_5983/Bounds.lean).

---

### 1. Theorem 1.1(a): Subgroup-Denominator Mismatch (`main.tex` lines 77, 132–135)

- **Compiled statement (`arXiv:1309.5983v2`, line 77)**:
  $$\frac{d(H, K)}{|J(G, H, K)|} + \frac{|C_K^\otimes(H)|}{|H|}\left(1 - \frac{1}{|J(G, H, K)|}\right) \le d^\otimes(H, K).$$
  The proof (lines 132–135) also writes $|C_K^\otimes(H)| / |C_K(H)| \ge 1 / |J(G, H, K)|$ in line 132, uses $|C_K^\otimes(H)|$ when counting singleton orbits inside $H$ in line 133, and writes $|G|$ in place of $|H|$ in the intermediate display on line 134 before returning to $|H|$ on line 135.
- **Statement note**: Partitioning the $k_K(H)$ $K$-conjugacy classes in $H$ separates out the singleton classes of elements $h \in C_H^\otimes(K) \le H$ (rather than $C_K^\otimes(H) \le K$). Thus the quotient $|C_K^\otimes(H)| / |H|$ pairs a subgroup of $K$ in the numerator with $|H|$ in the denominator.
- **Counterexample (`Papers.arxiv_1309_5983.erratum_theorem_one_one_a`)**: In $G = C_2 \times C_4$ with normal subgroups $H = C_2 \times \{1\}$ and $K = \{1\} \times C_4$ (so $G = H K$), we have $d(H, K) = 1$, $|J(G, H, K)| = 2$, $|C_K^\otimes(H)| = 2$, $|H| = 2$, and $d^\otimes(H, K) = 3/4$. The literal left-hand side evaluates to
  $$\frac{1}{2} + \frac{2}{2}\left(1 - \frac{1}{2}\right) = 1 \not\le \frac{3}{4}.$$
- **Formalized statement**: Both consistent pairings hold (`Papers.arxiv_1309_5983.theorem_one_one_a_left` with $|C_H^\otimes(K)| / |H|$, and by symmetry `Papers.arxiv_1309_5983.theorem_one_one_a_right` with $|C_K^\otimes(H)| / |K|$). Both attain exact equality ($3/4 = 3/4$) on $(C_2 \times C_4, C_2 \times \{1\}, \{1\} \times C_4)$ (`Papers.arxiv_1309_5983.theorem_one_one_zmodTwoProdFour_eq`).

### 2. Theorem 1.1(b): Subgroup-Denominator Mismatch (`main.tex` lines 78, 137–140)

- **Compiled statement (`arXiv:1309.5983v2`, line 78)**:
  $$d^\otimes(H, K) \le d(H, K) - \left(1 - \frac{1}{p}\right)\left(\frac{|C_K(H)| - |C_K^\otimes(H)|}{|H|}\right),$$
  where $p$ is the smallest prime divisor of $|G|$ (implicitly assuming $|G| > 1$, and using $|K : C_K^\otimes(h_i)| \ge p$ for $h_i \in C_H(K) \setminus C_H^\otimes(K)$ in line 137).
- **Statement note**: Counting elements in $C_H(K) \setminus C_H^\otimes(K) \subseteq H$ yields $(|C_H(K)| - |C_H^\otimes(K)|) / |H|$ rather than $(|C_K(H)| - |C_K^\otimes(H)|) / |H|$.
- **Counterexample (`Papers.arxiv_1309_5983.erratum_theorem_one_one_b`)**: On $(C_2 \times C_4, C_2 \times \{1\}, \{1\} \times C_4)$ with $p = 2$, $|C_K(H)| = 4$, $|C_K^\otimes(H)| = 2$, and $|H| = 2$, the literal right-hand side equals
  $$1 - \left(1 - \frac{1}{2}\right)\left(\frac{4 - 2}{2}\right) = \frac{1}{2},$$
  whereas $d^\otimes(H, K) = 3/4 \not\le 1/2$.
- **Formalized statement**: `Papers.arxiv_1309_5983.theorem_one_one_b_left` proves the bound with $(|C_H(K)| - |C_H^\otimes(K)|) / |H|$, and `Papers.arxiv_1309_5983.theorem_one_one_b_right` proves the symmetric form with $(|C_K(H)| - |C_K^\otimes(H)|) / |K|$; both are bundled in `Papers.arxiv_1309_5983.theorem_one_one_repaired` and `Papers.arxiv_1309_5983.theorem_one_one_of_smallest_prime_divisor`, and both attain equality on $(C_2 \times C_4, C_2 \times \{1\}, \{1\} \times C_4)$.

### 3. Lemma 2.1: Ambient vs. Subgroup Centralizer Index (`main.tex` line 115)

- **Compiled statement (`arXiv:1309.5983v2`, line 115)**: Under $G = H K$, Lemma 2.1 states that $C_K(h_i) / C_K^\otimes(h_i)$ is isomorphic to a subgroup of $J(G, H, K)$ and then writes $|C_G(h_i) : C_G^\otimes(h_i)| \le |J(G, H, K)|$ (with subscript $G$ instead of $K$; the proof on lines 121–124 bounds $|C_K(h_i) : C_K^\otimes(h_i)|$).
- **Statement note**: The ambient index $|C_G(h_i) : C_G^\otimes(h_i)|$ in $G$ can strictly exceed $|J(G, H, K)|$ even when $G = H K$.
- **Counterexample (`Papers.arxiv_1309_5983.erratum_lemma_two_one`)**: On $G = C_2 \times C_4$ with $H = C_2 \times \{1\}$ and $K = \{1\} \times C_4$ ($G = H K$), the $K$-conjugacy orbit of $h = ((1 \bmod 2), 0)$ is a singleton $\{h\}$, $|C_G(h)| = 8$, and $|C_G^\otimes(h)| \le 2$ (detected via the bilinear map $((a_1, b_1), (a_2, b_2)) \mapsto (a_1 a_2, a_1 (b_2 \bmod 2))$ out of $G \otimes G$), so $|C_G(h) : C_G^\otimes(h)| \ge 4 > 2 = |J(G, H, K)|$ for every choice of orbit representative.
- **Formalized statement**: `Papers.arxiv_1309_5983.quotientTensorCentralizerElemEquivRange`, `Papers.arxiv_1309_5983.quotientTensorCentralizerElemEmbed`, `Papers.arxiv_1309_5983.index_tensorCentralizerElem_le_natCard_tensorKernel`, and `Papers.arxiv_1309_5983.lemma_two_one` establish the embedding $C_K(h) / C_K^\otimes(h) \hookrightarrow J(G, H, K)$ and the index bound $|C_K(h) : C_K^\otimes(h)| \le |J(G, H, K)|$ for all normal $H, K \trianglelefteq G$ (without needing $G = H K$).

### 4. Non-Abelian Exterior Product Generating Set (`main.tex` line 84)

- **Compiled statement (`arXiv:1309.5983v2`, line 84)**: Defines
  $$H \wedge K = (H \otimes K) / \nabla(H \cap K) = \langle (x \otimes y)\nabla(H \cap K) \mid x, y \in H \cap K \rangle = \langle x \wedge y \mid x, y \in H \cap K \rangle.$$
- **Statement note**: The quotient $(H \otimes K) / \nabla(H \cap K)$ is generated by pure exterior tensors $h \wedge k$ with $(h, k) \in H \times K$, rather than elements with both factors restricted to $H \cap K$.
- **Counterexample (`Papers.arxiv_1309_5983.erratum_exterior_closure_inter`)**: On $G = C_2 \times C_2$ with $H = C_2 \times \{1\}$ and $K = \{1\} \times C_2$, we have $H \cap K = \{1\}$ (so $\langle x \wedge y \mid x, y \in H \cap K \rangle = 1$), whereas $H \wedge K \cong H \otimes K \cong C_2$ with $((1 \bmod 2), 0) \wedge (0, (1 \bmod 2)) \neq 1$.
- **Formalized statement**: `Subgroup.NonabelianExterior` defines $H \wedge K = (H \otimes K) / \nabla(H \cap K)$ generated by all `Subgroup.NonabelianExterior.wedge h k` for $h \in H, k \in K$.

### 5. Conjugation Convention, Compatibility Condition, and Tensor Relations (`main.tex` lines 57–60)

- **Compiled statement (`arXiv:1309.5983v2`, lines 57–60)**: Line 57 defines right conjugation $x^y = y^{-1} x y$, line 58 states the compatibility law $(h_2^{k_1})^{h_1} = ((h_2^{h_1^{-1}})^{k_1})^{h_1}$ (and symmetrically for $k_2$), and line 60 defines $H \otimes K$ by the relations $h_1 h_2 \otimes k_1 = (h_2^{h_1} \otimes k_1^{h_1})(h_1 \otimes k_1)$ and $k_1 k_2 \otimes h_1 = (k_1 \otimes h_1)(h_1^{k_1} \otimes k_2^{k_1})$ together with the commutator homomorphism $\kappa_{H, K}(h \otimes k) = [h, k]$.
- **Statement note**:
  1. Under $x^y = y^{-1} x y$, setting $k_1 = 1$ in $(h_2^{k_1})^{h_1} = ((h_2^{h_1^{-1}})^{k_1})^{h_1}$ yields $h_1^{-1} h_2 h_1 = h_2$, which fails whenever $h_1$ and $h_2$ do not commute.
  2. The first relation $h_1 h_2 \otimes k_1 = (h_2^{h_1} \otimes k_1^{h_1})(h_1 \otimes k_1)$ corresponds to left conjugation ${}^y x = y x y^{-1}$ with left commutators $[x, y] = x y x^{-1} y^{-1}$, whereas the second relation $k_1 k_2 \otimes h_1 = (k_1 \otimes h_1)(h_1^{k_1} \otimes k_2^{k_1})$ mixes $K \otimes H$ and $H \otimes K$ factors. Combined with $x^y = y^{-1} x y$, the commutator map $h \otimes k \mapsto [h, k]$ fails to preserve either relation under both $[x, y] = x y x^{-1} y^{-1}$ and $[x, y] = x^{-1} y^{-1} x y$.
- **Counterexamples (`Papers.arxiv_1309_5983.erratum_compatible_action_literal`, `Papers.arxiv_1309_5983.erratum_tensor_relations_kappa`)**: Concrete permutations in $S_3$ ($H = K = S_3$) witness failure of line 58 (at $k_1 = 1$), and concrete permutations in $S_4$ ($H = K = S_4$) witness failure of both relations in line 60 under $\kappa$ for both left and right commutators.
- **Formalized statement**: `Group.IsCompatibleActionPair`, `Group.IsNonabelianTensorMap`, `Group.NonabelianTensorProduct`, and `Subgroup.tensorKappaHom` use left conjugation `Subgroup.conjActionOn` ($x \mapsto g x g^{-1}$) paired consistently with the left commutator `⁅h, k⁆ = h * k * h⁻¹ * k⁻¹`.

### 6. Class-Count Formula $d(H, K) = k_K(H) / |H|$ Without Normality (`main.tex` line 71)

- **Compiled statement (`arXiv:1309.5983v2`, line 71)**: States $d(H, K) = k_K(H) / |H|$ for subgroups $H, K \le G$ noted as "(not necessarily normal this time)", where $k_K(H)$ is the number of $K$-conjugacy classes constituting $H$.
- **Statement note**: When $K$ does not normalize $H$, $H$ is not a union of $K$-conjugacy classes of $G$, and neither restricting $K$-conjugacy equivalence to $H$ nor counting $K$-conjugacy classes of $G$ intersecting $H$ satisfies $d(H, K) = k_K(H) / |H|$.
- **Counterexample (`Papers.arxiv_1309_5983.erratum_commProb_nonnormal_conjOrbitCount`)**: On $G = S_3$ with non-normal $H = \langle (0\;1) \rangle$ and normal $K = S_3$, we have $d(H, K) = 2/3$, whereas both interpretations of $k_K(H)$ equal $2$ and yield $k_K(H) / |H| = 2/2 = 1$.
- **Formalized statement**: `Papers.arxiv_1309_5983.relCommProb_eq_conjOrbitCount_div` proves $d(H, K) = k_K(H) / |H|$ under `[H.Normal]` (without requiring `[K.Normal]`).

## Source & Attribution

- **Title**: *Remarks on the tensor degree of finite groups*
- **Author(s)**: Ahmad M. A. Alghamdi and Francesco G. Russo
- **Copyright**: Copyright © 2013–2014 Ahmad M. A. Alghamdi and Francesco G. Russo (retained under the source license; no explicit copyright notice appears in the LaTeX source).
- **Source**: [`https://arxiv.org/abs/1309.5983v2`](https://arxiv.org/abs/1309.5983v2) (`arXiv:1309.5983v2`, dated 2013-09-23); published as *Filomat* 28 (2014), 1929–1933, DOI `10.2298/FIL1409929A`.
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), [`https://creativecommons.org/licenses/by/3.0/`](https://creativecommons.org/licenses/by/3.0/) (legal code: [`https://creativecommons.org/licenses/by/3.0/legalcode`](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties or representations of any kind (see Sections 5 and 6 of the [CC BY 3.0 legal code](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-1309.5983.lean` and `Papers/arxiv-1309.5983/*.lean`, together with `README.md`) is an AI-generated formalization adapted from the source preprint. Mathematical definitions, theorems, lemmas, and proofs were translated and formalized in Lean 4, with repaired statements and finite-group counterexamples documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, lemmas, theorems, corollaries, and proofs of Sections 1 and 2 of `main.tex` (`arXiv:1309.5983v2`) inside `namespace Papers.arxiv_1309_5983`, built on the canonical Brown–Loday non-abelian tensor product $H \otimes K$, non-abelian exterior product $H \wedge K$, central extensions $1 \to J(G, H, K) \to H \otimes K \to [H, K] \to 1$ and $1 \to M(G, H, K) \to H \wedge K \to [H, K] \to 1$, tensor/exterior centralizers $C_K^\otimes(h)$, $C_K^\otimes(H)$, $C_K^\wedge(h)$, $C_K^\wedge(H)$, and relative commutativity degree `Group.relCommProb`.
- **Statement Notes & Generalizations**: Six statement discrepancies in `arXiv:1309.5983v2` (affecting Theorem 1.1(a)–(b), Lemma 2.1, the generating set of $H \wedge K$, the right-conjugation compatibility and tensor relations, and the non-normal orbit-count identity for $d(H, K)$) are documented in `## Formalization Notes` and witnessed by compiling finite-group counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_1309_5983/ErrataCounterexamples.lean). The formalized proofs of Lemma 2.1, Corollary 2.2, and Theorem 1.2 also generalize the paper by removing the unneeded assumption $G = HK$.

## Module & Section Map

| Source location (`main.tex`, `arXiv:1309.5983v2`) | Lean file & declarations (`namespace Papers.arxiv_1309_5983`) | Mathematical content |
|:--- |:--- |:--- |
| Sec. 1, lines 66–67 | [`Defs.lean`](Papers/arxiv_1309_5983/Defs.lean): `tensorCentralizerSelf`, `tensorCentralizerSelf_le_centralizer`, `tensorCenter`, `tensorCenter_eq_iInf`, `tensorCenter_le_center` | Elementwise tensor centralizer $C_G^\otimes(x) \le C_G(x)$ and tensor center $Z^\otimes(G) \le Z(G)$ |
| Sec. 1, lines 71–72 | [`Defs.lean`](Papers/arxiv_1309_5983/Defs.lean): `relTensorDegree`, `relTensorDegree_eq_sum_natCard_tensorCentralizerElem`, `tensorDegree`, `tensorDegree_eq_one_iff` | Relative/absolute tensor degree and $d^\otimes(G) = 1 \iff Z^\otimes(G) = G$ |
| Sec. 1, lines 87–91 | [`Defs.lean`](Papers/arxiv_1309_5983/Defs.lean): `exteriorCentralizerSelf`, `exteriorCentralizerSelf_le_centralizer`, `exteriorCenter`, `exteriorCenter_eq_iInf`, `exteriorCenter_le_center`, `relExteriorDegree`, `exteriorDegree`, `exteriorDegree_eq_one_iff` | Elementwise exterior centralizer $C_G^\wedge(x) \le C_G(x)$, exterior center $Z^\wedge(G) \le Z(G)$, relative/absolute exterior degree, and $d^\wedge(G) = 1 \iff Z^\wedge(G) = G$ |
| Sec. 1, lines 71–72 & Sec. 2, Lemma 2.1 (lines 112–124) | [`OrbitSum.lean`](Papers/arxiv_1309_5983/OrbitSum.lean): `conjActionSetoid`, `conjOrbitCount`, `relCommProb_eq_conjOrbitCount_div`, `commProb_eq_conjOrbitCount_div`, `relTensorDegree_eq_sum_orbit`, `relTensorDegree_eq_sum_fin_conjOrbitCount`, `quotientTensorCentralizerElemEquivRange`, `quotientTensorCentralizerElemEmbed`, `index_tensorCentralizerElem_le_natCard_tensorKernel`, `lemma_two_one` | $d(H, K) = k_K(H) / \lvert H \rvert$ (repaired with $H \trianglelefteq G$), orbit-sum formulas for $d^\otimes(H, K)$ and $d^\wedge(H, K)$, and embedding $C_K(h) / C_K^\otimes(h) \hookrightarrow J(G, H, K)$ (repaired ambient index, proved without $G = HK$) |
| Sec. 1–2, Theorem 1.1 (lines 76–79, 132–141) | [`Bounds.lean`](Papers/arxiv_1309_5983/Bounds.lean): `theorem_one_one_a_left`, `theorem_one_one_a_right`, `theorem_one_one_b_left`, `theorem_one_one_b_right`, `theorem_one_one_repaired`, `theorem_one_one_of_smallest_prime_divisor`, `theorem_one_one_self` | Repaired lower and upper bounds relating $d^\otimes(H, K)$ and $d(H, K)$ (both via `(Nat.card G).minFac` and via any minimal prime divisor $p \mid \lvert G \rvert$), plus $H = K = G$ specialization |
| Sec. 2, Corollary 2.2 (lines 146–149) | [`Bounds.lean`](Papers/arxiv_1309_5983/Bounds.lean): `corollary_two_two` | $d(H, K) / \lvert J(G, H, K) \rvert \le d^\otimes(H, K) \le d(H, K)$ and equality when $J(G, H, K) = 1$ (without $G = HK$) |
| Sec. 1–2, Theorem 1.2 (lines 93, 98–101, 155–163) | [`Bounds.lean`](Papers/arxiv_1309_5983/Bounds.lean): `relTensorDegree_le_relExteriorDegree`, `relExteriorDegree_le_relCommProb`, `theorem_one_two`, `theorem_one_two_self` | Comparison chain $d^\otimes(H, K) \le d^\wedge(H, K) \le d(H, K)$ via orbit sums and $\nabla(H \cap K)$, plus equality when $J(G, H, K) = 1$ |
| Finite-group witnesses | [`Examples.lean`](Papers/arxiv_1309_5983/Examples.lean): `tensorDegree_permFin3`, `tensorKernel_permFin3_alternating_eq_bot`, `tensorDegree_zmodTwoProd`, `theorem_one_one_zmodTwoProdFour_eq` | Non-vacuity and strictness on $S_3$ ($5/12 < 1/2 = 1/2$), trivial-kernel witness $J(S_3, S_3, A_3) = \bot$ ($2/3$), strict chain on $C_2 \times C_2$ ($7/16 < 5/8 < 1$), and exact Theorem 1.1 sharpness on $(C_2 \times C_4, C_2 \times \{1\}, \{1\} \times C_4)$ |
| Source discrepancy witnesses | [`ErrataCounterexamples.lean`](Papers/arxiv_1309_5983/ErrataCounterexamples.lean): `erratum_theorem_one_one_a`, `erratum_theorem_one_one_b`, `erratum_lemma_two_one`, `erratum_exterior_closure_inter`, `erratum_compatible_action_literal`, `erratum_tensor_relations_kappa`, `erratum_commProb_nonnormal_conjOrbitCount` | Finite-group counterexamples for all six source discrepancies |
| Umbrella module | [`../arxiv-1309.5983.lean`](Papers/arxiv_1309_5983/) | Re-exports all five submodules |
