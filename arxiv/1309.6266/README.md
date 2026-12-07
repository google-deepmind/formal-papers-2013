# Energy of Signed Digraphs (`arXiv:1309.6266v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of S. Pirzada and Mushtaq A. Bhat,
*Energy of signed digraphs* (`arXiv:1309.6266v1`, `math.CO`, 2013).

## Formalization Notes

The notes below record mathematical discrepancies between claims or intermediate derivations in the
compiled source (`main.tex`, `arXiv:1309.6266v1`) and the exact
statements verified in Lean 4 under standard Lean axioms.

### 1. Root Sign in Example 2.2 (`main.tex`, line 91)

- **Compiled statement**: Example 2.2 computes the characteristic polynomial of the `10`-vertex
  sidigraph in Figure 1 as $\phi_S(x) = x^7(x^3 + 1)$ and lists its eigenvalues as
  $0^7, 1, \frac{1 \pm \sqrt{3}\,\iota}{2}$, concluding $E(S) = 2$.
- **Note**: The real root of $x^3 + 1 = 0$ is $-1$, not $+1$ (whereas $+1$ is a root of
  $x^3 - 1 = 0$). The energy value $E(S) = |-1| + |1/2| + |1/2| = 2$ remains valid.
- **Lean witness & repair** (`Papers/arxiv_1309_6266/ZeroEnergyExamples.lean`):
  `SignedDigraph.fig1Sidigraph_charpoly` proves $\phi_S(x) = x^7(x^3 + 1)$,
  `SignedDigraph.fig1Sidigraph_eigenvalues_neg_one_not_one` proves
  $(-1 : \mathbb{C}) \in \mathrm{Spec}(S)$ and $(1 : \mathbb{C}) \notin \mathrm{Spec}(S)$, and
  `SignedDigraph.fig1Sidigraph_energy` proves $E(S) = 2$.

### 2. Skew-Symmetric Spectrum and Cospectrality in Example 2.4 (`main.tex`, line 162)

- **Compiled statement**: Example 2.4 introduces ${\bf S}_n$ as *"the skew symmetric sidigraph on
  $n \ge 2$ vertices"*, writes $\phi_{{\bf S}_n}(x) = x^{n-2}(x^2 + (n - 1))$ with eigenvalues
  $0^{n-2}, \pm \iota \sqrt{n - 1}$, and concludes *"Thus all skew symmetric sidigraphs are
  cospectral with energy equal to zero."*
- **Note**: Every skew-symmetric sidigraph indeed has zero energy, because its eigenvalues
  have zero real part. However, the characteristic polynomial $x^{n-2}(x^2 + (n - 1))$ is specific
  to the skew-symmetric star `skewStar n`; arbitrary skew-symmetric sidigraphs of order $n \ge 4$
  need not share this polynomial and need not be cospectral. (Remark 5.5 `(I)` on line 396 repeats
  the same eigenvalue list for general skew-symmetric sidigraphs, though its McClelland equality
  $E(S) = 0 = \sqrt{\frac{1}{2} n (a + c_2^+ - c_2^-)}$ holds for every skew-symmetric sidigraph.)
- **Counterexample & repair** (`Papers/arxiv_1309_6266/ZeroEnergyExamples.lean`):
  `SignedDigraph.skewComplete 4` is a `4`-vertex loopless skew-symmetric tournament whose
  characteristic polynomial is $x^4 + 6x^2 + 1$ (`SignedDigraph.skewComplete_four_charpoly`),
  and `SignedDigraph.not_isCospectral_skewComplete_four_skewStar_four` proves that
  `skewComplete 4` is not cospectral with `skewStar 4`. `SignedDigraph.skewStar_charpoly` proves
  $\phi_{{\bf S}_n}(x) = x^{n-2}(x^2 + (n - 1))$ for the skew-symmetric star, and
  `SignedDigraph.IsSkewSymmetric.energy_eq_zero` proves $E(S) = 0$ in general.

### 3. Exponent Swap in Example 2.6 (`main.tex`, line 168)

- **Compiled statement**: Example 2.6 states that a sidigraph $S$ on $n$ vertices with a unique
  cycle of length $r$ ($2 \le r \le n$) has characteristic polynomial
  $\phi_S(x) = x^n + (-1)^{[s]} x^r = x^r(x^{n-r} + (-1)^{[s]})$.
- **Note**: The exponents $r$ and $n - r$ are swapped (compare Corollary 6.4 on line 530,
  which correctly uses $\phi_{P_n^l}(x) = x^{n-l}\phi_{{\bf C}_l}(x)$). By Theorem 1.1, the only
  non-empty linear subdigraph has order $r$, contributing to $c_r = (-1)^1 (-1)^{1 - [s]}$, i.e.,
  to the $x^{n-r}$ term rather than $x^r$. Thus the true characteristic polynomial is
  $x^{n-r}(x^r + (-1)^{[s]}) = x^n + (-1)^{[s]} x^{n-r}$.
- **Counterexample & repair** (`Papers/arxiv_1309_6266/ZeroEnergyExamples.lean` and
  `Papers/arxiv_1309_6266/StrongComponents.lean`):
  `SignedDigraph.unicyclicTailCycle_four_three_charpoly_ne_swapped` proves on $P_4^3$ ($n = 4$,
  unique negative `3`-cycle) that $\phi_{P_4^3}(x) = x(x^3 + 1) \ne x^3(x + 1)$.
  `SignedDigraph.charpoly_of_uniqueDirectedCycle` and `SignedDigraph.unicyclicTailCycle_charpoly`
  establish the corrected formula $x^{n-l}(x^l - c(C_0))$.

### 4. Linear Subdigraph Type Pairing and Non-Necessity in Remark 2.8, Lemma 2.9, and Theorem 2.10 (`main.tex`, lines 180–198)

- **Compiled statements**:
  1. Remark 2.8 defines linear subdigraphs contributing $+1$ as types $(a)$ (odd $p$, $s(L) < 0$)
     and $(b)$ (even $p$, $s(L) > 0$), and those contributing $-1$ as types $(c)$ (odd $p$,
     $s(L) > 0$) and $(d)$ (even $p$, $s(L) < 0$), yet Remark 2.8, Lemma 2.9, and Theorem 2.10 `(III)`
     state that $c_i = 0$ (and nilpotency) corresponds to
     $|\text{type } a \cup \text{type } d| = |\text{type } b \cup \text{type } c|$.
  2. Theorem 2.10 asserts that $E(S) = 0$ holds if and only if $S$ is `(I)` acyclic, `(II)`
     skew-symmetric, or `(III)` nilpotent / satisfies the type-equality condition, claiming in its
     proof that a real matrix has purely imaginary eigenvalues if and only if it is skew-symmetric.
- **Discrepancies**:
  1. Since $+1$ arises from types `(a)` and `(b)` while $-1$ arises from types `(c)` and `(d)`,
     $c_i = \#(a \cup b) - \#(c \cup d)$, so $c_i = 0$ if and only if
     $\#(a \cup b) = \#(c \cup d)$, not $\#(a \cup d) = \#(b \cup c)$. Both implications of Lemma 2.9
     fail under the $(a, d)$ vs $(b, c)$ pairing.
  2. A real matrix can have all eigenvalues on the imaginary axis (so $E(S) = 0$) without being
     acyclic, skew-symmetric, or nilpotent; thus `(I)`–`(III)` in Theorem 2.10 are sufficient but
     not necessary.
- **Counterexamples & repairs** (`Papers/arxiv_1309_6266/StrongComponents.lean`):
  - `cexTypeADNotNilpotent` (`Fin 4`) satisfies `#(a ∪ d) = #(b ∪ c)` for all $1 \le k \le 4$
    (`cexTypeADNotNilpotent_typeAD_eq_BC`) yet has $c_4 = -2 \ne 0$ and is not nilpotent
    (`typeAD_eq_BC_not_nilpotent`).
  - `cexNilpotentNotTypeAD` (`Fin 4`) has nilpotent adjacency matrix $M^4 = 0$ while
    $\#(a \cup d) \ne \#(b \cup c)$ at $k = 4$ (`nilpotent_not_typeAD_eq_BC`).
  - `cexZeroEnergyCounter` (`Fin 3`) has characteristic polynomial $x(x^2 + 1)$ and energy $0$,
    while being neither acyclic, skew-symmetric, nor satisfying `(III)`
    (`zeroEnergy_not_acyclic_skew_or_typeEq`).
  - Amended theorems: `SignedDigraph.skewCharpolyCoeff_eq_type_diff`,
    `SignedDigraph.isNilpotent_iff_isAcyclic_or_typeAB_eq_CD`,
    `SignedDigraph.energy_eq_zero_of_acyclic_or_skew_or_typeEq`, and the exact necessity and
    sufficiency characterization `SignedDigraph.energy_eq_zero_iff_forall_roots_re_eq_zero`.

### 5. Odd-Order Cycle Energy Factor in Section 3 (`main.tex`, line 218 vs lines 248, 255)

- **Compiled text**: In the intermediate calculation for odd order $n = 2k + 1$ (`main.tex`, line
  218), the final expression reads $2\csc\frac{\pi}{2n}$, whereas the summary displays on lines 248
  and 255 correctly give $\csc\frac{\pi}{2n}$ (matching $1 + 2(-\frac{1}{2} + \frac{1}{2\sin(\pi/(2n))}) = \csc\frac{\pi}{2n}$).
- **Lean witness & formulas** (`Papers/arxiv_1309_6266/CycleEnergies.lean`):
  `SignedDigraph.posCycle_energy_odd` and `SignedDigraph.negCycle_energy_odd` prove
  $E(C_n) = E({\bf C}_n) = \csc(\pi / (2n))$ for odd $n \ge 1$, and
  `SignedDigraph.posCycle_three_energy` witnesses $E(C_3) = 2 \ne 2\csc(\pi / 6) = 4$.

### 6. Missing Modulus in Corollary 3.5 and Theorem 3.8 Proof (`main.tex`, lines 287–288, 307–310)

- **Compiled statements**: Corollary 3.5 states
  $E(S) = \frac{1}{\pi} \int_{-\infty}^{\infty} \frac{1}{x^2} \log\bigl(x^n \phi_S(\frac{\iota}{x})\bigr)\,dx$
  (printed with $\phi_G$) without taking the absolute value $|x^n \phi_S(\iota/x)|$, and the proof
  of Theorem 3.8 writes $\mathrm{p.v.}\int_{-\infty}^{+\infty} \log(\iota^n) \frac{dx}{x^2} = 0$.
- **Discrepancies**: When $x^n \phi_S(\iota/x) < 0$ on a punctured neighborhood of $0$, the principal
  branch complex logarithm has imaginary part $\pi$, so $x^{-2}\log(x^n \phi_S(\iota/x))$ fails to
  be Lebesgue integrable on $\mathbb{R}$. Furthermore, when $4 \nmid n$, $\log(\iota^n) \ne 0$ and
  $\mathrm{p.v.}\int_{-\infty}^{\infty} x^{-2} \log(\iota^n)\,dx$ diverges.
- **Counterexample & repair** (`Papers/arxiv_1309_6266/CoulsonMonotonicity.lean`):
  For $S = {\bf C}_2$, $x^2 \phi_{{\bf C}_2}(\iota/x) = x^2 - 1 < 0$ on $(-1, 1)$, so the
  unamended complex-logarithm integrand has imaginary part $\pi / x^2$ on $(0, 1)$ and is not
  integrable (`coulson_complex_log_not_integrable`). Taking the real logarithm of the modulus,
  $\frac{1}{x^2} \log \lVert x^n \phi_S(\iota/x)\rVert$, eliminates the branch-cut singularity and the
  $\iota^n$ phase factor (`SignedDigraph.integrable_coulsonLogNormIntegrand`,
  `SignedDigraph.coulson_log_norm_formula`, `SignedDigraph.coulson_log_cStar_formula`, and
  `SignedDigraph.energy_lt_of_cStarLT`).

### 7. Heterogeneous Matchings in Theorem 5.6 and Remark 5.7 (`main.tex`, lines 401–404)

- **Compiled statements**: Theorem 5.6 states that $E(S) = a$ if and only if
  $S = (\frac{a}{2}\overleftrightarrow{K_2}, +)$ or $S = (\frac{a}{2}\overleftrightarrow{K_2}, -)$
  plus isolated vertices; Remark 5.7 states the analogous homogeneous condition for undirected
  signed simple graphs ($\Sigma = (\frac{q}{2}K_2, +)$ or $(\frac{q}{2}K_2, -)$ plus isolated
  vertices).
- **Note**: Every symmetric matching whose components are disjoint symmetric $K_2$'s
  achieves $E(S) = a$ regardless of whether individual $K_2$ components are positive or negative
  (their eigenvalues are $\pm 1$ in both cases). Furthermore, Remark 5.7 writes
  $(\frac{q}{2} K_2, +)$ or $(\frac{q}{2} K_2, -)$ for an undirected signed simple graph with
  $q$ edges, whereas $\frac{q}{2}$ disjoint $K_2$ components have only $q/2$ edges rather than
  $q$ edges. For general loopless sidigraphs (and undirected signed simple graphs), equality
  $E(S) = a$ (resp. $E(\Sigma) = 2q$) holds if and only if $S$ is symmetric and every vertex has
  out-degree at most $1$ — i.e., a vertex-disjoint union of $\frac{a}{2}$ (resp. $q$) positive
  and negative $\overleftrightarrow{K_2}$ (resp. $K_2$) components plus isolated vertices.
- **Counterexample & repair** (`Papers/arxiv_1309_6266/EnergyBounds.lean`):
  `cexMixedMatching` and `cexMixedMatchingSg` (`Fin 4`) form a loopless symmetric matching with one
  positive $K_2$ and one negative $K_2$, $a = 4$ ($q = 2$), and $E = 4$, while being heterogeneous
  and isomorphic to neither `posMatching 2` nor `negMatching 2` (`cexMixedMatching_energy`,
  `cexMixedMatching_isHeterogeneous`, `not_nonempty_iso_cexMixedMatching_posMatching`,
  `not_nonempty_iso_cexMixedMatching_negMatching`, `cexMixedMatchingSg_energy`). The exact
  characterizations are proved in `SignedDigraph.energy_eq_arcCount_iff` and
  `SignedSimpleGraph.energy_eq_two_mul_edges_iff`.

### 8. Skew-Symmetric Factor Scope in Corollary 6.5 (`main.tex`, lines 533–534)

- **Compiled statement**: Corollary 6.5 states that if $S$ has order $n$ and eigenvalues
  $|\Im z_j| \le \frac{1}{\sqrt{n-1}}$, then
  $E((S \otimes {\bf S}_m) \times \overleftrightarrow{K_2}) = 2nm$ for $2 \le m \le n$, appealing in
  its proof to Example 2.4's spectrum $0^{m-2}, \pm \iota \sqrt{m - 1}$ for ${\bf S}_m$.
- **Note**: As in Example 2.4, the eigenvalue bound $|\Im w| \le \sqrt{m - 1}$ holds for
  the skew-symmetric star `skewStar m` (which gives $|\Im z \cdot \Im w| \le 1$ when $m \le n$),
  but fails for arbitrary skew-symmetric sidigraphs of order $m \ge 4$.
- **Counterexample & repair** (`Papers/arxiv_1309_6266/Equienergetic.lean`):
  `cexCor65Sidigraph` (`Fin 4`, loopless) satisfies $|\Im z| \le 1/\sqrt{3}$ for all eigenvalues
  (`cexCor65Sidigraph_im_eigenvalues_le`), yet pairing it with `skewComplete 4` gives
  $E((S \otimes \mathrm{skewComplete}\ 4) \times \overleftrightarrow{K_2}) > 32 = 2 \cdot 4 \cdot 4$
  (`cexCor65Sidigraph_kronecker_skewComplete_four_energy_gt`). The general sharp criterion
  (`SignedDigraph.energy_kronecker_skewSymm_cartesian_completeTwo`, assuming $|\Im z \cdot \Im w| \le 1$)
  and the `skewStar m` statement (`SignedDigraph.energy_kronecker_skewStar_cartesian_completeTwo`)
  are both formalized.

## Source & Attribution

- **Title**: *Energy of signed digraphs*
- **Author(s)**: S. Pirzada, Mushtaq A. Bhat
- **Copyright**: Copyright © 2013 S. Pirzada, Mushtaq A. Bhat (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1309.6266 (`arXiv:1309.6266v1`); arXiv math.CO (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples (including the signed digraphs depicted in Figures 1 and 2), lemmas,
propositions, theorems, and corollaries across Sections 1–6 of the compiled preprint
(`main.tex`, `arXiv:1309.6266v1`) are formalized inside
`namespace Papers.arxiv_1309_6266` and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Section 7 consists solely of three prose open
problems, which are not assumed anywhere in the formalization.

Where the compiled preprint contains mathematical discrepancies (such as the root typo in
Example 2.2, the skew-symmetric spectrum over-generalization in Example 2.4 and Corollary 6.5,
the swapped cycle-length exponent in Example 2.6, the `(a, d)` vs `(b, c)` pairing and
non-necessity in Remark 2.8 / Lemma 2.9 / Theorem 2.10, the leading-`2` typo in Section 3's
odd-order cycle derivation, the missing modulus in Corollary 3.5 and Theorem 3.8, and the
homogeneous-sign restriction in Theorem 5.6 and Remark 5.7), the formalization proves the
amended theorems alongside compiling counterexamples documented in `## Formalization Notes`.
Explicit finiteness (`[Fintype V]`) and looplessness (`SignedDigraph.IsLoopless`) hypotheses are
included where required by finite spectral, NEPS, or zero-trace arguments.

## Module Map

- **`Papers/arxiv_1309_6266/Defs.lean`** (Section 1, Definition 2.1): `SignedDigraph`,
  `SignedSimpleGraph`, adjacency matrices, `SignedDigraph.charpoly`, `SignedDigraph.eigenvalues`,
  `matrixEnergy`, `SignedDigraph.energy`, `SignedDigraph.cartesianProd`,
  `SignedDigraph.kroneckerProd`, `SignedDigraph.directSum`, `SignedDigraph.directSumFamily`,
  `SignedSimpleGraph.toSymmSignedDigraph`, standard families (`posCycle`, `negCycle`, `skewStar`,
  `skewComplete`, `unicyclicTailCycle`, `completeTwo`), `LinearSubdigraph`, and the directed Sachs
  coefficient theorem (`SignedDigraph.skewCharpolyCoeff_eq_sum_linearSubdigraphs`, Theorem 1.1).
- **`Papers/arxiv_1309_6266/CycleBalance.lean`** (Theorems 1.2–1.3): `BasicFigure`, undirected
  Sachs theorem (`SignedSimpleGraph.skewCharpolyCoeff_eq_sum_basicFigures`), and Acharya's
  spectral criterion for cycle balance (`SignedDigraph.isCycleBalanced_iff_isCospectral_toUnsigned`,
  `SignedSimpleGraph.isBalanced_iff_cospectral_toUnsigned`).
- **`Papers/arxiv_1309_6266/ZeroEnergyExamples.lean`** (Examples 2.2–2.6, Figures 1–2):
  `SignedDigraph.fig1Sidigraph`, `SignedDigraph.fig1Sidigraph_charpoly`,
  `SignedDigraph.fig1Sidigraph_eigenvalues_neg_one_not_one`, `SignedDigraph.fig1Sidigraph_energy`,
  `SignedDigraph.IsAcyclic.charpoly_eq_X_pow`, `SignedDigraph.IsAcyclic.energy_eq_zero`,
  `SignedDigraph.IsSkewSymmetric.energy_eq_zero`, `SignedDigraph.skewStar_charpoly`,
  `SignedDigraph.skewComplete_four_charpoly`,
  `SignedDigraph.not_isCospectral_skewComplete_four_skewStar_four`,
  `SignedDigraph.posCycle_charpoly`, `SignedDigraph.negCycle_charpoly`,
  `SignedDigraph.unicyclicTailCycle_charpoly`,
  `SignedDigraph.unicyclicTailCycle_four_three_charpoly_ne_swapped`,
  `SignedDigraph.unicyclicTailCycle_energy`, `SignedDigraph.fig2S1`, `SignedDigraph.fig2S2`,
  `SignedDigraph.fig2S1_isCospectral_fig2S2`, and `SignedDigraph.not_nonempty_iso_fig2S1_fig2S2`.
- **`Papers/arxiv_1309_6266/StrongComponents.lean`** (Example 2.6, Theorem 2.7 – Theorem 2.10):
  `SignedDigraph.charpoly_of_uniqueDirectedCycle`, `SignedDigraph.cyclicCore`,
  `SignedDigraph.charpoly_eq_prod_scc`, `SignedDigraph.energy_eq_sum_scc`,
  `LinearSubdigraphType`, `SignedDigraph.skewCharpolyCoeff_eq_type_diff`,
  `SignedDigraph.isNilpotent_iff_isAcyclic_or_typeAB_eq_CD`,
  `SignedDigraph.energy_eq_zero_of_acyclic_or_skew_or_typeEq`,
  `SignedDigraph.energy_eq_zero_iff_forall_roots_re_eq_zero`, and Section 2 counterexamples
  (`typeAD_eq_BC_not_nilpotent`, `nilpotent_not_typeAD_eq_BC`,
  `zeroEnergy_not_acyclic_skew_or_typeEq`).
- **`Papers/arxiv_1309_6266/CycleEnergies.lean`** (Section 3, Theorems 3.1–3.2):
  closed-form cycle energies (`posCycle_energy_mod4_zero`, `posCycle_energy_odd`,
  `posCycle_energy_mod4_two`, `negCycle_energy_mod4_zero`, `negCycle_energy_odd`,
  `negCycle_energy_mod4_two`, `negCycle_four_energy`, `posCycle_three_energy`), strict
  monotonicity (`negCycle_energy_strictMono`) and unicyclic maximality
  (`unicyclic_nonBalanced_energy_le_negCycle`), and cycle comparisons
  (`posCycle_energy_eq_negCycle_of_odd`, `negCycle_energy_gt_posCycle_iff`,
  `negCycle_energy_lt_posCycle_iff`).
- **`Papers/arxiv_1309_6266/CoulsonCalculus.lean`**: polynomial root-sum identities and improper
  integral calculus lemmas supporting Section 3.
- **`Papers/arxiv_1309_6266/CoulsonIntegral.lean`** (Theorem 3.3, Example 3.4):
  Cauchy principal value Coulson integral formula (`SignedDigraph.coulson_integral_formula`) and
  `negCycle 4` evaluation (`SignedDigraph.coulson_negCycle_four`).
- **`Papers/arxiv_1309_6266/CoulsonMonotonicity.lean`** (Corollary 3.5 – Theorem 3.8):
  repaired log-norm Coulson formula (`SignedDigraph.coulson_log_norm_formula`), non-integrability
  witness (`coulson_complex_log_not_integrable`), uniform-cycle-length polynomial
  (`SignedDigraph.charpoly_of_isUniformCycleLength`), quasi-order `CStarLE`/`CStarLT`, and strict
  energy monotonicity (`SignedDigraph.energy_lt_of_cStarLT`).
- **`Papers/arxiv_1309_6266/SchurKronecker.lean`** (Lemma 4.1, Theorem 4.5 `(I)`–`(II)`):
  complex Schur unitary triangularization (`exists_unitary_isUpperTriangular`), multi-factor
  Kronecker eigenvalues (`eigenvalues_sum_multiKronecker_pow`), and two-factor Kronecker and
  Cartesian spectra (`SignedDigraph.eigenvalues_kroneckerProd`,
  `SignedDigraph.eigenvalues_cartesianProd`).
- **`Papers/arxiv_1309_6266/Neps.lean`** (Definition 4.2 – Theorem 4.8):
  NEPS construction (`IsNEPSBasis`, `SignedDigraph.neps`), arc disjointness
  (`SignedDigraph.neps_singleton_arcs_disjoint`), matrix/eigenvalue formulas (`adjMatrix_neps`,
  `eigenvalues_neps`), cycle balance preservation (`isCycleBalanced_neps`), counterexample to the
  converse (`remark_4_7_converse_false`), and Cartesian equivalences
  (`cartesianProd_cycleBalanced_tfae`, `cartesianProd_two_cycleBalanced_tfae`).
- **`Papers/arxiv_1309_6266/WalkMoments.lean`** (Theorem 5.1 – Remark 5.5):
  signed walk counts (`adjMatrix_pow_apply_eq_posWalkCount_sub_negWalkCount`), closed-walk power
  sums (`sum_eigenvalues_pow_eq_closedWalkCount_sub`), second-moment bounds
  (`sum_eigenvalues_re_sq_sub_im_sq`, `sum_eigenvalues_re_sq_add_im_sq_le_arcCount`), and
  McClelland-type inequality (`SignedDigraph.energy_le_mcclelland`,
  `SignedSimpleGraph.energy_le_mcclelland`) with equality families (`posMatching`, `negMatching`,
  `SignedDigraph.IsSkewSymmetric.energy_eq_mcclelland`).
- **`Papers/arxiv_1309_6266/EnergyBounds.lean`** (Theorem 5.6 – Remark 5.7):
  sharp arc-count upper bound (`SignedDigraph.energy_le_arcCount`), exact equality
  characterizations (`SignedDigraph.energy_eq_arcCount_iff`,
  `SignedSimpleGraph.energy_eq_two_mul_edges_iff`), and heterogeneous matching counterexamples
  (`cexMixedMatching`, `cexMixedMatchingSg`).
- **`Papers/arxiv_1309_6266/Equienergetic.lean`** (Theorem 6.1 – Theorem 6.7):
  equienergetic non-cospectral families (`energy_cartesianProd_completeTwo`,
  `negCycle_posCycle_cartesianProd_completeTwo_equienergetic_noncospectral`,
  `negCycle_posCycle_odd_equienergetic_noncospectral`,
  `unicyclicTailCycle_three_four_equienergetic_noncospectral`), Kronecker–Cartesian formula and
  counterexample (`energy_kronecker_skewStar_cartesian_completeTwo`,
  `cexCor65Sidigraph_kronecker_skewComplete_four_energy_gt`), and excluded energy values
  (`matrixEnergy_int_zero_trace_ne_two_pow_odd_rpow`,
  `matrixEnergy_int_zero_trace_ne_nonintegral_rat_rpow`, `SignedDigraph.energy_ne_two_pow_odd_rpow`,
  `SignedDigraph.energy_ne_nonintegral_rat_rpow`).
- **`## Formalization Notes`**: statement discrepancies in `arXiv:1309.6266v1` together
  with compiling Lean counterexamples and amended theorems.

### Supporting Reusable Modules

- **`PaperLib/Combinatorics/Digraph/Components.lean`**: directed graph (`Digraph`), strongly
  connected components (`Digraph.SCC`), topological ordering (`exists_scc_order_sinks_first_fintype`),
  and arc counting (`Digraph.arcCount`).
- **`PaperLib/Combinatorics/SignedGraph/Basic.lean`**: signed edge/arc label type `Graph.Sign`.
- **`PaperLib/Combinatorics/SkewSpectrum/MatchingSachs.lean`**: characteristic polynomial signed
  coefficient expansion via principal minors (`Matrix.skewCharpolyCoeff`,
  `Matrix.charpoly_eq_sum_skewCharpolyCoeff`).
