# Lifting Automorphisms of Quotients by Central Subgroups (`arXiv:1304.4632v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ben Kane and Andrew Shallue, *Lifting Automorphisms of Quotients by Central Subgroups* (`arXiv:1304.4632v1`, `main.tex`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Ben Kane and Andrew Shallue, *Lifting Automorphisms of Quotients by Central Subgroups* (`arXiv:1304.4632v1`, `main.tex`), together with Lean 4 counterexamples on genuine carriers and the sharpened statements formalized in `Papers.arxiv_1304_4632`.

---

### 1. Section 2, Corollary 1: Missing Direct-Product Independence and Uniform Modulus `#N`

- **Compiled location**: `main.tex`, lines 342–369 (`Section 2`, Corollary 1).
- **Note**: For a non-cyclic central subgroup $N = \langle z_1, \dots, z_t \rangle \le G$, Corollary 1 states that homomorphic lifts of $\varphi \in \mathrm{End}(G/N)$ correspond bijectively to solutions of the block-diagonal congruence system
  $$\mathrm{diag}(M, \dots, M)\,\mathbf{v} \equiv (\mathbf{w}_1, \dots, \mathbf{w}_t)^T \pmod{\#N}$$
  (or over $\mathbb{Z}$ when $N$ is infinite). Two hypotheses/moduli are needed for this correspondence to be bijective:
  1. The cyclic subgroups $\langle z_1 \rangle, \dots, \langle z_t \rangle$ must form an internal direct product ($N = \prod_{s=1}^t \langle z_s \rangle$, `iSupIndep (fun s ↦ Subgroup.zpowers (z s))`) so that each element of $N$ has a unique exponent tuple modulo $(\mathrm{orderOf}(z_s))_{s}$.
  2. Each block $s$ must be solved modulo the individual generator order $\mathrm{orderOf}(z_s)$ rather than uniformly modulo $\#N$ (or over $\mathbb{Z}$ when $N$ is infinite despite having finite-order generators).
- **Compiling counterexamples** (`Papers/arxiv_1304_4632/ErrataCounterexamples.lean`):
  - `cor1_finite_counterexample`: Take $G_1 = \langle x_1, x_2 \mid x_1^4, x_2^2, [x_1, x_2] \rangle \cong C_4 \times C_2$ and $N_1 = \langle x_1^2, x_2 \rangle \cong C_2 \times C_2$ ($\#N_1 = 4$). The identity automorphism $\mathrm{id}_{G_1/N_1}$ has $16$ homomorphic lifts to $G_1$, whereas Corollary 1's $\pmod{4}$ block-diagonal system has $64$ solutions.
  - `cor1_infinite_counterexample`: Take $G_2 = \langle x_1, x_2 \mid x_2^2, [x_1, x_2] \rangle \cong \mathbb{Z} \times C_2$ and $N_2 = G_2 = \langle x_1, x_2 \rangle$. Then $N_2$ is central and infinite, yet $\mathrm{id}_{G_2} \in \mathrm{End}(G_2)$ cannot be represented by an integer solution to $M_2 \mathbf{v} = 0$ over $\mathbb{Z}$ because the equation $2 v_{1,1} = 0$ over $\mathbb{Z}$ forces $v_{1,1} = 0$ (missing $x_2 \mapsto x_2$).
- **Amended formalization**: `liftEquivDirectProductMatrix` (`Papers/arxiv_1304_4632/HomomorphicLifts.lean`) assumes `N = ⨆ s, Subgroup.zpowers (z s)` and `iSupIndep (fun s ↦ Subgroup.zpowers (z s))`, and establishes a bijection with tuples `(v s : α → ZMod (orderOf (z s)))` solving $M v_s = w_s \pmod{\mathrm{orderOf}(z_s)}$ for each $s$.

---

### 2. Section 3, Theorem 4: Missing `#N/p` Factor on `w_{m+1}`

- **Compiled location**: `main.tex`, line 468 vs. line 510 (`Section 3`, Theorem 4).
- **Note**: In the finite case, line 473 scales the $(m+1)$-st row of $M'$ by $\#N/p$, and line 510 correctly derives the condition
  $$-\frac{\#N}{p} w_{m+1} + \frac{\#N}{p}\sum_{j=1}^n m_{m+1,j} v_j \neq 0 \pmod{\#N}.$$
  However, line 468 defines $w_{m+1}^{(k)} := w_{m+1} + k\frac{\#N}{p}$ instead of $\frac{\#N}{p}(w_{m+1} + k)$.
- **Compiling counterexample** (`Papers/arxiv_1304_4632/AutomorphicLifts.lean`):
  - `thm4_rhs_factor_counterexample`: Take $G = C_4 = \langle x_1 \mid x_1^4 \rangle = N$ with $z = x_1$, $\overline{x}_1 = z$ ($w_2 = -1$), and $p = 2$. Then $\mathrm{id}_{C_4} \in \mathrm{AutLift}(N, \mathrm{id})$ exists, whereas the unscaled line-468 equation $2 v \equiv -1 + 2 \equiv 1 \pmod{4}$ has no solutions in $\mathbb{Z}/4\mathbb{Z}$.
- **Amended formalization**: `autLiftEquivMatrixPrimePow` (`Papers/arxiv_1304_4632/AutomorphicLifts.lean`) uses the scaled right-hand side `((Nat.card N / p : ℕ) : ZMod (Nat.card N)) * (wm1 + (k + 1))`.

---

### 3. Section 3, Theorem 4: Smallest-Prime Criterion for Composite `#N`

- **Compiled location**: `main.tex`, lines 467–476, 487–495, and 508–514 (`Section 3`, Theorem 4).
- **Note**: When $N$ is finite cyclic, lines 467 and 508 replace $\mathrm{order}(\psi(z)) = \#N$ by the single condition $\psi(z)^{\#N/p} \neq 1$ for $p$ the smallest prime dividing $\#N$. This equivalence holds when $\#N = p^s$ is a prime power ($s \ge 1$), but fails when $\#N$ has more than one distinct prime factor: elements of order dividing $\#N/q$ for a larger prime $q \mid \#N$ also satisfy $y^{\#N/p} \neq 1$.
- **Compiling counterexamples**:
  - `thm4_composite_order_counterexample` (`Papers/arxiv_1304_4632/AutomorphicLifts.lean`): In $C_6$ (smallest prime $p = 2$), $y = z^3$ satisfies $y^{6/2} = z^9 = z^3 \neq 1$ yet has order $2 \neq 6$.
  - `thm4_composite_counterexample` (`Papers/arxiv_1304_4632/ErrataCounterexamples.lean`): On $G_3 = \langle x_1 \mid x_1^6 \rangle = N_3 \cong C_6$, $\mathrm{id}_{G_3/N_3}$ has $2$ automorphic lifts (multiplication by $1$ and $5$), whereas Theorem 4's $\pmod{6}$ matrix system at $p = 2$ has $3$ solutions ($1, 3, 5 \in \mathbb{Z}/6\mathbb{Z}$).
- **Repaired formalization** (`Papers/arxiv_1304_4632/AutomorphicLifts.lean`):
  - `autLiftEquivMatrixPrimePow`: proves the exact $p - 1$ matrix-equation decomposition when $\#N = p^s$ with $p$ prime and $s \ge 1$.
  - `autLiftEquivMatrixFin` and `autLiftEquivMatrixFin_forall_prime`: prove the general finite cyclic characterizations requiring $-w_{m+1} + M_{m+1}\mathbf{v} \in (\mathbb{Z}/(\#N)\mathbb{Z})^\times$, equivalently $\frac{\#N}{q}(-w_{m+1} + M_{m+1}\mathbf{v}) \not\equiv 0 \pmod{\#N}$ for every prime $q \mid \#N$.

---

### 4. Section 3, Corollary 2: Non-Cyclic Direct-Product Modulus and Independence

- **Compiled location**: `main.tex`, lines 517–550 (`Section 3`, Corollary 2).
- **Note**: Like Section 2's Corollary 1, Corollary 2 omits the internal direct-product independence condition on $\langle z_1 \rangle, \dots, \langle z_t \rangle$ and writes all block equations uniformly modulo $\#N$ (or over $\mathbb{Z}$ when infinite) rather than modulo $\mathrm{orderOf}(z_s)$ in block $s$. (Line 528 also writes $z_i' = \prod_{j=1}^t z_j^{w_{i,m+j}^{(k)}}$, swapping indices relative to the block indexing at line 344.)
- **Compiling counterexample** (`Papers/arxiv_1304_4632/ErrataCounterexamples.lean`):
  - `cor2_finite_counterexample`: On $(G_1, N_1)$ with $G_1 \cong C_4 \times C_2$ and $N_1 = \langle x_1^2, x_2 \rangle \cong C_2 \times C_2$ ($\#N_1 = 4$), $N_1$ has $6$ ordered generating pairs and $\mathrm{id}_{G_1/N_1}$ has $8$ automorphic lifts, yet Corollary 2's $\pmod{4}$ block system has $0$ solutions across all $6$ ordered generating pairs under both the literal `(i, m+j)` RHS (`cor2Rhs`) and block-coordinate RHS (`cor2RhsBlock`), because $2 v_{i,1} \equiv 0 \pmod{4}$ forces both coordinates of $p_1$ (respectively $p_2$) in $N_1$ to vanish.
- **Amended formalization**: `autLiftEquivDirectProductMatrix` and `autLiftEquivDirectProductMatrixSigma` (`Papers/arxiv_1304_4632/AutomorphicDirectProduct.lean`) formalize the repaired non-cyclic correspondence under `iSupIndep (fun s ↦ Subgroup.zpowers (z s))` with block-$s$ modulus `orderOf (z s)`.

---

### 5. Section 4, Schulte Presentation: Generator Modulus and Divisibility Condition for Centrality

- **Compiled location**: `main.tex`, lines 583–591 vs. line 716 (`Section 4`).
- **Discrepancies**:
  1. **Modulus for the primitive root $a$ (line 584 vs. line 716)**: Line 584 describes $a$ as a generator of $(\mathbb{Z}/p^{n-2}\mathbb{Z})^\times$, whereas line 716 uses $(\mathbb{Z}/p^{n-1}\mathbb{Z})^\times$. When $n = 3$, a generator of $(\mathbb{Z}/p\mathbb{Z})^\times$ need not generate $(\mathbb{Z}/p^2\mathbb{Z})^\times$ (and in general the parameter $a$ in Schulte's presentation acts via $\mathrm{Aut}(C_{p^{n-1}}) \cong (\mathbb{Z}/p^{n-1}\mathbb{Z})^\times$).
  2. **Missing divisibility assumption $p \mid j \lor p \mid k$ for $\langle x_3^{p-1} \rangle \subseteq Z(A)$ (lines 585–590)**: The text leaves $j, k \in \mathbb{Z}$ arbitrary in the presentation of $A$ ("integers which can be determined explicitly") and infers $\langle x_3^{p-1} \rangle \subseteq Z(A)$ directly from the commutator relations. Without requiring $p \mid j$ or $p \mid k$ (in fact $j \equiv 0 \pmod{p}$ holds for the canonical automorphism generators of $\mathrm{Aut}(G)$), the relations do not imply $x_3^{p-1} \in Z(A)$.
- **Compiling counterexamples**:
  - `line584_generator_counterexample` (`Papers/arxiv_1304_4632/ErrataCounterexamples.lean`): For $p = 11$ and $n = 3$, $a = 118$ generates $(\mathbb{Z}/11\mathbb{Z})^\times$ (order $10$), yet $118^{10} \equiv 1 \pmod{121}$, so $118$ does not generate $(\mathbb{Z}/121\mathbb{Z})^\times$ (order $110$).
  - `schulteZ_not_mem_center_counterexample` (`Papers/arxiv_1304_4632/SchultePresentation.lean`): For $(p, n, a, a^{-1}, j, k) = (3, 3, 2, 2, 1, 2)$, $2$ generates $(\mathbb{Z}/9\mathbb{Z})^\times$ and $2 \cdot 2 \equiv 1 \pmod{3}$, yet an explicit transitive homomorphism into $S_9$ separates $x_2 \cdot x_3^2$ from $x_3^2 \cdot x_2$, showing $x_3^2 \notin Z(A)$.
- **Amended formalization**: `schulteZ_mem_center` (`Papers/arxiv_1304_4632/SchultePresentation.lean`), `schulteAutEquivMulAut`, `center_schulteAutGroup_eq_zpowers` (`Papers/arxiv_1304_4632/SchulteStructure.lean`), and `mapQuotient_center_schulteAutGroup_surjective` (`Papers/arxiv_1304_4632/InnNotCharacteristic.lean`) assume `IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1))` and `(j : ZMod p) = 0 ∨ (k : ZMod p) = 0` (and `map_schulteInnSubgroup_eq_innerAut` uses `(j : ZMod p) = 0`). The final theorem `not_characteristic_innerAut_metacyclicGroup` exhibits an explicit primitive root modulo $p^{n-1}$ with $j = k = 0$ and holds unconditionally for every odd prime $p$ and $n \ge 3$.

## Source & Attribution

- **Title**: *Lifting Automorphisms of Quotients by Central Subgroups*
- **Author(s)**: Ben Kane, Andrew Shallue
- **Copyright**: Copyright © 2013 Ben Kane, Andrew Shallue (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1304.4632 (`arXiv:1304.4632v1`); arXiv math.GR (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: All 14 numbered/unnumbered formalizable results (2 definitions, 5 lemmas, 5 theorems, 2 corollaries) plus Example 1, the concluding Remark of Section 3, and the main application `not_characteristic_innerAut_metacyclicGroup` in `main.tex` are formalized inside `namespace Papers.arxiv_1304_4632` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`PresentedGroup`, `FreeGroup`, `MulAut`, `ModularMaximalCyclicGroup`, `Subgroup.Characteristic`, `Subgroup.normalClosure`, `SemidirectProduct`, `Sylow`, `IsPrimitiveRoot`, `Matrix`, `ZMod`, `iSupIndep`, `MulAut.mapQuotient`, `MulAut.innerAut`, `FreeGroup.expSum`, `PresentedGroup.wordEvalMap`, `Group.IsHopfian`).
- **Statement discrepancies & repairs**: Five statements in the source preprint omit necessary hypotheses or contain scaling/index discrepancies (detailed with compiling counterexamples and sharp amended theorems in `## Formalization Notes`): Section 2 Corollary 1, Section 3 Theorem 4 (`#N/p` scaling and composite `#N`), Section 3 Corollary 2, and Section 4's parameter hypotheses in Schulte's presentation (`a` primitive modulo $p^{n-1}$ and $p \mid j \lor p \mid k$ for $x_3^{p-1} \in Z(A)$). The main Section 4 application (`not_characteristic_innerAut_metacyclicGroup`) holds unconditionally for every odd prime $p$ and $n \ge 3$.

## Module Map

Root module: [`Papers/arxiv_1304_4632.lean`](Papers/arxiv_1304_4632/) (`Papers.arxiv_1304_4632`).

| Module | Contents |
|:--- |:--- |
| [`HomomorphicLifts.lean`](Papers/arxiv_1304_4632/HomomorphicLifts.lean) | Section 2: relator extension (`ExtendsToHom`), homomorphic and automorphic lifts (`IsLift`, `Lift`, `AutLift`), tuple bijection (`liftEquivTuple`), exponent-sum matrix (`relExpMatrix`), Example 1, cyclic matrix bijection (`liftEquivMatrixZMod` / `Int` / `Fin`), and repaired direct-product Corollary 1 (`liftEquivDirectProductMatrix`). |
| [`AutomorphicLifts.lean`](Papers/arxiv_1304_4632/AutomorphicLifts.lean) | Section 3 (Part 1): Hopficity of finitely generated abelian groups (`isHopfian_of_isMulCommutative_fg`), automorphic lift criterion (`lift_bijective_iff_map_eq`), squarefree kernel splitting (`nonempty_autLift_iff_nonempty_lift_of_squarefree`), cyclic matrix characterizations (`autLiftEquivMatrixInt`, `autLiftEquivMatrixFin`, `autLiftEquivMatrixFin_forall_prime`, `autLiftEquivMatrixPrimePow`), and $C_4$/$C_6$ counterexamples. |
| [`AutomorphicDirectProduct.lean`](Papers/arxiv_1304_4632/AutomorphicDirectProduct.lean) | Section 3 (Part 2): block-augmented matrix `blockAugExpMatrix`, coordinate extraction `directProductCoord`, repaired non-cyclic Corollary 2 (`autLiftEquivDirectProductMatrix`, `autLiftEquivDirectProductMatrixSigma`), and the Section 3 Remark (`autLift_remark_infinite_genPairs`, `autLift_remark_infinite_rhs`, `autLift_remark_finite_genPairs`). |
| [`MetacyclicGroup.lean`](Papers/arxiv_1304_4632/MetacyclicGroup.lean) | Section 4: metacyclic $p$-group $G$ of order $p^n$ (`MetacyclicGroup`), explicit isomorphism with `ModularMaximalCyclicGroup p (n - 3)` (`metacyclicGroupEquivModular`), cardinality $p^n$ (`card_metacyclicGroup`), generator orders (`orderOf_metacyclicX`, `orderOf_metacyclicY`), and non-commutativity (`metacyclicGroup_nonabelian`). |
| [`SchultePresentation.lean`](Papers/arxiv_1304_4632/SchultePresentation.lean) | Section 4: Schulte's 6-relation presentation (`SchulteAutGroup`), proof of $z = x_3^{p-1} \in Z(A)$ when $p \mid j \lor p \mid k$ (`schulteZ_mem_center`), and permutation counterexample when $p \nmid j \land p \nmid k$ (`schulteZ_not_mem_center_counterexample`). |
| [`SchulteAutomorphismIso.lean`](Papers/arxiv_1304_4632/SchulteAutomorphismIso.lean) | Section 4: explicit parameterization of $\mathrm{Aut}(G)$ via `ModularMaximalCyclicGroup p (n - 3)` (`mulAutModularEquiv`) and exact cardinality $(p-1)p^n$ (`card_mulAut_metacyclicGroup`). |
| [`SchulteStructure.lean`](Papers/arxiv_1304_4632/SchulteStructure.lean) | Section 4: normal form in $A$, isomorphism $A \simeq^* \mathrm{Aut}(G)$ (`schulteAutEquivMulAut`), inner-automorphism subgroup $I$ (`map_schulteInnSubgroup_eq_innerAut`), quotient $A/Z \simeq^* (C_p \times C_p) \rtimes C_{p-1}$ (`schulteQuotZEquiv`), trivial center of $A/Z$ (`center_schulteQuotZ_eq_bot`), and $Z(A) = \langle z \rangle$ (`center_schulteAutGroup_eq_zpowers`). |
| [`SchulteSubgroupK.lean`](Papers/arxiv_1304_4632/SchulteSubgroupK.lean) | Section 4: normal subgroup $K = \langle x_1, x_2 \rangle$, Heisenberg normal form and $K^p = 1$, cyclic $A/K$ and exponent bounds, explicit $6 \times 3$ exponent matrix solution count $p^{n-3}$ (`card_schulteMatrixSolutions`), and central/centralizer structure of $K$. |
| [`InnNotCharacteristic.lean`](Papers/arxiv_1304_4632/InnNotCharacteristic.lean) | Section 4: Sylow $p$-subgroup $KZ/Z$ characteristic in $A/Z$ (`characteristic_schulteKZQuot`), $p^{n-3}$ lifts and surjectivity of $\mathrm{Aut}(A) \to \mathrm{Aut}(A/Z)$ (`mapQuotient_center_schulteAutGroup_surjective`), $Z(K) = Z \cap K$, swap automorphism of $A/Z$ (`schulteQuotSwapAut`), and main theorem `not_characteristic_innerAut_metacyclicGroup`. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_1304_4632/ErrataCounterexamples.lean) | Concrete `PresentedGroup`, `ZMod`, and `Matrix` counterexamples to Section 2 Corollary 1 (`cor1_finite_counterexample`, `cor1_infinite_counterexample`), Section 3 Theorem 4 (`thm4_composite_counterexample`), Section 3 Corollary 2 (`cor2_finite_counterexample`), and the line-584 modulus condition (`line584_generator_counterexample`). |

## Compiled Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Lemma 1 (L215–218) | `normalClosure_le_ker_iff` | Faithful |
| Definition 1 (L221–226) | `ExtendsToHom`, `extendHom`, `extendHom_of` | Faithful |
| Lemma 2 (L228–241) | `extendsToHom_iff` | Faithful |
| Definition 2 (lift, L245–248) | `IsLift`, `Lift`, `AutLift` | Faithful |
| Theorem 1 (L251–270) | `liftEquivTuple`, `liftEquivTuplePresented` | Faithful |
| Example 1 (L281–295) | `example1Rels`, `example1_relExpMatrix` | Faithful |
| Theorem 2 (L306–338) | `liftEquivMatrixZMod`, `liftEquivMatrixInt`, `liftEquivMatrixFin` | Faithful |
| Section 2, Corollary 1 (L346–373) | `liftEquivDirectProductMatrix`, `cor1_finite_counterexample`, `cor1_infinite_counterexample` | Repaired (see `## Formalization Notes`) |
| Lemma 3 (L381–387) | `surjective_injective_of_isMulCommutative_fg`, `isHopfian_of_isMulCommutative_fg` | Faithful |
| Lemma 4 (L389–410) | `lift_bijective_iff_map_eq`, `exists_autLift_iff_map_eq`, `lift_bijective_iff_zpowers_eq`, `lift_bijective_iff_orderOf_eq` | Faithful |
| Theorem 3 (L416–438) | `nonempty_autLift_iff_nonempty_lift_of_squarefree` | Faithful |
| Theorem 4 (L487–515) | `autLiftEquivMatrixInt`, `autLiftEquivMatrixPrimePow`, `autLiftEquivMatrixFin`, `autLiftEquivMatrixFin_forall_prime`, `thm4_rhs_factor_counterexample`, `thm4_composite_order_counterexample`, `thm4_composite_counterexample` | Repaired (see `## Formalization Notes`) |
| Section 3, Corollary 2 (L530–550) | `autLiftEquivDirectProductMatrix`, `autLiftEquivDirectProductMatrixSigma`, `cor2_finite_counterexample` | Repaired (see `## Formalization Notes`) |
| Section 3 Remark (L552–556) | `autLift_remark_infinite_genPairs`, `autLift_remark_infinite_rhs`, `autLift_remark_finite_genPairs` | Faithful |
| Section 4 setup: $G, A, Z, I$ (L565–595) | `MetacyclicGroup`, `card_metacyclicGroup`, `SchulteAutGroup`, `schulteZ_mem_center`, `schulteAutEquivMulAut`, `schulteQuotZEquiv`, `center_schulteAutGroup_eq_zpowers`, `map_schulteInnSubgroup_eq_innerAut`, `schulteZ_not_mem_center_counterexample`, `line584_generator_counterexample` | Repaired (see `## Formalization Notes`) |
| Theorem 5 (L608–747) | `characteristic_schulteKZQuot`, `exists_coset_reps_in_schulteK`, `card_lift_center_schulteAutGroup`, `lift_center_schulteAutGroup_bijective`, `card_autLift_center_schulteAutGroup`, `mapQuotient_center_schulteAutGroup_surjective` | Faithful (under repaired Section 4 hypotheses) |
| Lemma 5 ($Z(K) = Z \cap K$, L726–743) | `center_schulteK_eq_center_inf`, `center_schulteK_eq_subgroupOf_center`, `commute_schulteK_iff` | Faithful |
| Swap automorphism & main result (L569, L601–605, L749–767) | `schulteQuotSwapAut`, `not_characteristic_schulteInnQuot`, `not_characteristic_schulteInnSupCenter`, `not_characteristic_schulteInnSubgroup`, `not_characteristic_innerAut_metacyclicGroup` | Faithful (main theorem unconditional) |
