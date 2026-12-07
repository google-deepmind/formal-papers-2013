# On the Tensor Degree of Finite Groups (`arXiv:1303.1364`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Peyman Niroomand and Francesco G. Russo, *On the tensor
degree of finite groups* (`arXiv:1303.1364`, *Ars Combinatoria* 131 (2017), 273–283), built on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside
`namespace Papers.arxiv_1303_1364`.

## Formalization Notes

The notes below record verified statement discrepancies and proof-text notes encountered while
formalizing Peyman Niroomand and Francesco G. Russo, *On the tensor degree of finite groups*
(`arXiv:1303.1364`, *Ars Combinatoria* 131 (2017), 273–283) in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). All four statement discrepancies below are locally
repaired under their sharp hypotheses and paired with compiling refutation/counterexample theorems
in `namespace Papers.arxiv_1303_1364`.

### Note

#### 1. Theorem 4.3(iii) and Corollary 4.4(i) (`main.tex:322,364`): Case $p = 2$ for $E_1(p)$

- **Source text**: `main.tex:301` defines $E_1 = \langle a, b, c \mid a^p = b^p = c^p = 1,\;
  [a,c] = [b,c] = 1,\; [a,b] = c \rangle$ (`TauCeti.HeisenbergGroup (ZMod p)`), and
  `main.tex:322,364` state without restricting $p \ne 2$ that
  $d^\otimes(E_1) = (2p^2 + p - 2)/p^5$ and $d^\wedge(E_1) = (p^3 + p^2 - 1)/p^5$.
- **Mathematical observation**: Every group of exponent $2$ is abelian
  (`Papers.arxiv_1303_1364.isMulCommutative_of_pow_two_eq_one`). For $p = 2$, the
  Heisenberg presentation $E_1(2) = \mathrm{Heisenberg}(\mathbb{Z}/2\mathbb{Z})$ is isomorphic to
  the dihedral group $D_8$ (`DihedralGroup 4`, of exponent $4$), giving
  $d^\otimes(E_1(2)) = 5/16 \ne 1/4$ and $d^\wedge(E_1(2)) = 7/16 \ne 11/32$ (while
  $d(E_1(2)) = 5/8$).
- **Formalization**:
  - Refutations at $p = 2$:
    - `Papers.arxiv_1303_1364.tensorDegree_heisenbergGroup_zmod_two` ($d^\otimes(E_1(2)) = 5/16$)
      and `Papers.arxiv_1303_1364.tensorDegree_heisenbergGroup_zmod_two_ne_printed`
    - `Papers.arxiv_1303_1364.exteriorDegree_heisenbergGroup_zmod_two` ($d^\wedge(E_1(2)) = 7/16$)
      and `Papers.arxiv_1303_1364.exteriorDegree_heisenbergGroup_zmod_two_ne_printed`
  - Adjusted formulations:
    - For all odd primes $p \ne 2$, the exact formulas hold:
      `Papers.arxiv_1303_1364.tensorDegree_heisenbergGroup_zmod`,
      `Papers.arxiv_1303_1364.exteriorDegree_heisenbergGroup_zmod`,
      `Papers.arxiv_1303_1364.heisenbergGroup_zmod_degree_chain`.
    - For all primes $p \ge 2$ (including $p = 2$), the strict comparison chain
      $d^\otimes(E_1(p)) < d^\wedge(E_1(p)) < d(E_1(p))$ holds:
      `Papers.arxiv_1303_1364.tensorDegree_lt_exteriorDegree_lt_commProb_heisenbergGroup_zmod`.

#### 2. Theorem 4.3(iv) (`main.tex:323-325,357`): Exponent in Numerator for Extraspecial $p$-Groups

- **Source text**: For an extraspecial $p$-group $H$ of order $p^{2m+1}$ not isomorphic to
  $E_1(p)$, $Q_8$, or $D_8$, `main.tex:324` states $d^\otimes(H) = (2p^m - 1)/p^{4m}$ and
  `main.tex:357` repeats this expression after noting $H/H' \simeq C_p^{(2m)}$.
- **Mathematical observation**: Since $Z^\otimes(H) = Z(H) = H'$ (`main.tex:310`) and
  $H/H' \simeq C_p^{(2m)}$ has order $p^{2m}$, Proposition 3.1 and Proposition 4.1 yield
  $d^\otimes(H) = d^\otimes(C_p^{(2m)}) = (2 p^{2m} - 1) / p^{4m}$. For every $m \ge 1$ and prime
  $p \ge 2$, $2 p^{2m} - 1 > 2 p^m - 1$, so the printed numerator $2p^m - 1$ never matches.
- **Formalization**:
  - Universal refutation: `Papers.arxiv_1303_1364.tensorDegree_isExtraspecialPGroup_ne_printed`.
  - Concrete counterexamples:
    - `Papers.arxiv_1303_1364.extraspecialPlus_two_two_counterexample` on `ExtraspecialPlus 2 2`
      ($p = 2$, $m = 2$, $|H| = 32$): $d^\otimes(H) = 31/256 \ne 7/256$.
    - `Papers.arxiv_1303_1364.extraspecialPlus_three_two_counterexample` on
      `ExtraspecialPlus 3 2` ($p = 3$, $m = 2$, $|H| = 243$): $d^\otimes(H) = 161/6561 \ne 17/6561$.
  - Adjusted formulation: `Papers.arxiv_1303_1364.tensorDegree_isExtraspecialPGroup` establishes
    $d^\otimes(H) = (2 p^{2m} - 1)/p^{4m}$.

#### 3. Corollary 4.4(iii) (`main.tex:366`): Exterior Degree vs. Commutativity Degree of $D_{2^n}$

- **Source text**: `main.tex:366` states $d^\wedge(D_{2^n}) = d(D_{2^n}) = (2^{n-2}+3)/2^n$ for
  $n > 3$, $d^\wedge(D_8) = d(D_8) = 5/8$, and $d^\otimes(D_{2^n}) < d^\wedge(D_{2^n}) = d(D_{2^n})$
  for all $n \ge 3$.
- **Mathematical observation**: While $D_{2^n}$ has $d(D_{2^n}) = (2^{n-2}+3)/2^n$ (and $5/8$ for
  $D_8$), its exterior degree is strictly smaller: $d^\wedge(D_{2^n}) = (2^{n-1}+3)/2^{n+1}$ (and
  $7/16$ for $D_8$), because $D_{2^n}$ has non-trivial Schur multiplier $M(D_{2^n}) \simeq C_2$
  and is not right unidegree.
- **Formalization**:
  - Refutations: `Papers.arxiv_1303_1364.exteriorDegree_dihedralGroup_four_ne_commProb` ($n = 3$)
    and `Papers.arxiv_1303_1364.exteriorDegree_dihedralGroup_ne_commProb` ($n \ge 3$).
  - Adjusted formulations: `Papers.arxiv_1303_1364.exteriorDegree_dihedralGroup_four`,
    `Papers.arxiv_1303_1364.exteriorDegree_dihedralGroup`,
    `Papers.arxiv_1303_1364.dihedralGroup_four_degree_chain`,
    `Papers.arxiv_1303_1364.dihedralGroup_degree_chain`, and
    `Papers.arxiv_1303_1364.tensorDegree_lt_exteriorDegree_lt_commProb_dihedralGroup`
    ($d^\otimes(D_{2^n}) < d^\wedge(D_{2^n}) < d(D_{2^n})$ for all $n \ge 3$).

#### 4. Corollary 4.4(iv) (`main.tex:368`): Threshold $n \ge 2$ for Elementary Abelian $C_p^{(n)}$

- **Source text**: `main.tex:367-368` writes $d^\otimes(C_p^{(n)}) < d^\wedge(C_p^{(n)}) <
  d(C_p^{(n)})$ for all $n \ge 1$ and all primes $p \ge 2$.
- **Mathematical observation**: When $n = 1$, $C_p$ is cyclic, so $C_p \wedge C_p = 1$ and
  $d^\wedge(C_p) = (p + 1 - 1)/p = 1 = d(C_p)$; hence $d^\wedge(C_p) < d(C_p)$ fails at $n = 1$.
  Both strict inequalities hold whenever $n \ge 2$ (and $d^\otimes < d^\wedge$ holds for all
  $n \ge 1$).
- **Formalization**:
  - Counterexample at $n = 1$: `Papers.arxiv_1303_1364.exteriorDegree_eq_commProb_fin_one_zmod`
    on `Fin 1 → Multiplicative (ZMod p)`.
  - Adjusted formulations: `Papers.arxiv_1303_1364.tensorDegree_lt_exteriorDegree_elementaryAbelian`
    ($n \ge 1$) and `Papers.arxiv_1303_1364.exteriorDegree_lt_commProb_elementaryAbelian`
    ($n \ge 2$).

### Minor Proof-Text and Numbering Notes

The compiled statements of the following results are true as written and are formalized directly;
only intermediate expressions or internal cross-references in the LaTeX text have minor slips:

1. **Equation `(1)` (`main.tex:77`)**: The BJR identity prints $((x \otimes h)^{-1})^k$ where the
   conjugating element on the right-hand side is $y$ rather than $k$.
2. **Proof of Proposition 2.6 (`main.tex:181`)**: The fiber cardinality factor for
   $\pi \times \pi : G^* \times G^* \to G \times G$ is $|M(G)|^2$ rather than $|M(G)|$, matching
   $|G^*|^2 = |G|^2 |M(G)|^2$ (`Papers.arxiv_1303_1364.tensorDegree_eq_commProb_of_isSchurCover`).
3. **Numbering after Theorem 2.7 (`main.tex:204`)**: The prose at `main.tex:202` calls Theorem 2.7
   "Theorem 2.7", while the following `corollary` environment at `main.tex:204` is numbered
   Corollary 2.8 in compiled LaTeX.
4. **Proof of Proposition 3.3 (`main.tex:251,257-259`)**: Factoring $-(1 - 1/p)$ from the
   intermediate line at `main.tex:258` yields the stronger numerator $|Z(G)| - |Z^\otimes(G)| + 1$
   rather than $|Z(G)| - |Z^\otimes(G)| - 1$; because $+1 \ge -1$, both the sharper bound
   (`Papers.arxiv_1303_1364.tensorDegree_le_sub_of_tensorCentralizer_ne_sharp`) and the printed
   statement (`Papers.arxiv_1303_1364.tensorDegree_le_sub_of_tensorCentralizer_ne`) hold and
   both imply the $Z^\otimes(G) = 1$ specialization (`main.tex:253`,
   `Papers.arxiv_1303_1364.tensorDegree_le_sub_of_tensorCenter_eq_bot`).
5. **Proof of Theorem 3.4 (`main.tex:276`)**: The display omits a factor of $1/|G|$ in front of
   $\sum_{x \in G} |C_G(x)|/|G|$ and repeats $\frac{|Z(G)|}{|G|}$ inside the parentheses on the
   right; the resulting inequality $d(G) \le 1/p + (1 - 1/p)|Z(G)|/|G|$ is true and proved
   directly (`Papers.arxiv_1303_1364.commProb_le_inv_minFac_add`).
6. **Proof of Corollary 4.4(i) (`main.tex:372`)**: Refers to "Theorem 4.3 (ii)" instead of
   Theorem 4.3(iii).

## Source & Attribution

- **Title**: *On the tensor degree of finite groups*
- **Author(s)**: Peyman Niroomand, Francesco G. Russo
- **Copyright**: Copyright © 2013 Peyman Niroomand, Francesco G. Russo (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1303.1364v1 (`arXiv:1303.1364v1`); Ars Combinatoria 131 (2017), 273-283
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All definitions, structural propositions, inequalities, quotient/center bounds,
  elementary abelian formulas, and extraspecial/dihedral/quaternion/Heisenberg calculations from
  Sections 1–4 of `arXiv:1303.1364` are formalized in full. Where four printed claims in Section 4
  had side-condition or arithmetic discrepancies (Theorem 4.3(iii)–(iv) and Corollary 4.4(i),
  (iii), (iv)), the sharp amended statements, universal refutations, and concrete counterexample
  theorems are all formalized and documented in `## Formalization Notes`.
- **Canonical carriers**: Built directly over `NonabelianTensorSquare` and
  `NonabelianExteriorSquare` (`PaperLib.GroupTheory.ExteriorPower.{NonabelianTensorSquare,MillerIsomorphism}`),
  `commProb` (`Mathlib.GroupTheory.CommutingProbability`), `Group.SchurMultiplier`,
  `IsExtraspecialPGroup` and `ExtraspecialPlus` (`PaperLib.GroupTheory.PGroup.{Extraspecial,ExtraspecialNerve.Models}`),
  `DihedralGroup`, `QuaternionGroup`, and `TauCeti.HeisenbergGroup`.

## Module Structure

- [Papers/arxiv_1303_1364.lean](Papers/arxiv_1303_1364/) — Umbrella module re-exporting the
  formalization.
- [Defs.lean](Papers/arxiv_1303_1364/Defs.lean) — Exterior/tensor centralizers (`exteriorCentralizer`,
  `tensorCentralizer`), tensor center (`tensorCenter`), exterior/tensor degrees (`exteriorDegree`,
  `tensorDegree`), unidegree/unicentral predicates (`IsRightUnidegree`, `IsLeftUnidegree`,
  `IsLeftAndRightUnidegree`, `IsUnicentral`), and `IsSchurCover`.
- [Basic.lean](Papers/arxiv_1303_1364/Basic.lean) — Section 1 & basic properties: normality of $C_G^\wedge(x)$ and
  $C_G^\otimes(x)$ in $C_G(x)$, $Z^\otimes(G) \le Z(G)$, conjugation/isomorphism invariance,
  summation formulas, $d^\wedge(G) = 1$ for cyclic groups, $Z^\otimes(G) = 1$ for finite abelian
  groups, and $d^\otimes(G) = 1 \iff \mathrm{Subsingleton}\ G$.
- [Inequalities.lean](Papers/arxiv_1303_1364/Inequalities.lean) — Section 2: Lemma 2.1 (`natCard_ker_commutatorHom_eq_mul`,
  `index_tensorCentralizer_le_card_ker_commutatorHom`,
  `index_tensorCentralizer_le_card_schurMultiplier_mul_card_nabla`), Lemma 2.2
  (`tensorDegree_eq_inv_card_mul_sum_conjClasses_rep`), Theorem 2.3
  (`tensorDegree_ge_of_ker_commutatorHom`, `tensorDegree_le_of_smallestPrime`,
  `tensorDegree_bounds_of_smallestPrime`), Corollaries 2.4–2.5
  (`tensorDegree_ge_of_schurMultiplier_mul_nabla`, `tensorDegree_bounds_of_isMulCommutative`,
  `tensorDegree_asymptotic_of_isMulCommutative`, `tensorDegree_tendsto_of_isMulCommutative`),
  Proposition 2.6 (`tensorDegree_eq_commProb_of_isSchurCover`,
  `exists_isSchurCover_alternating_fin_five`), Theorem 2.7 (`tensorDegree_le_exteriorDegree`,
  `exteriorDegree_le_commProb`, `tensorDegree_le_exteriorDegree_le_commProb`), and Corollary 2.8
  (`isUnicentral_of_isRightUnidegree`, `center_eq_tensorCenter_of_isLeftUnidegree`,
  `isUnicentral_and_center_eq_tensorCenter_of_isLeftAndRightUnidegree`).
- [QuotientsBounds.lean](Papers/arxiv_1303_1364/QuotientsBounds.lean) — Section 3: Proposition 3.1
  (`natCard_tensorCentralizer_le_quotient`, `tensorDegree_le_quotient`,
  `tensorDegree_eq_quotient_of_le_tensorCenter`), Corollary 3.2 (`tfae_le_tensorCenter` and
  pairwise equivalences), Proposition 3.3 (`tensorDegree_le_sub_of_tensorCentralizer_ne_sharp`,
  `tensorDegree_le_sub_of_tensorCentralizer_ne`, `tensorDegree_le_sub_of_tensorCenter_eq_bot`),
  and Theorem 3.4 (`commutator_le_tensorCentralizer_of_mem_center`,
  `exists_not_mem_center_tensorCentralizer_ne`, `commProb_le_inv_minFac_add`,
  `commProb_le_inv_minFac_of_center_inf_commutator_eq_bot`,
  `tensorDegree_le_inv_minFac_of_tensorCenter_eq_bot`, with $S_3$ non-vacuity witness
  `exists_not_isMulCommutative_tensorCenter_eq_bot`).
- [ElementaryAbelian.lean](Papers/arxiv_1303_1364/ElementaryAbelian.lean) — General elementary abelian degree formulas
  (`tensorDegree_elementaryAbelian`, `exteriorDegree_elementaryAbelian`, Proposition 4.1 &
  Corollary 4.4(iv)) and Lemma 4.2 for general extraspecial $p$-groups
  (`tensorCenter_eq_center_of_isExtraspecialPGroup`).
- [DihedralQuaternion.lean](Papers/arxiv_1303_1364/DihedralQuaternion.lean) — Concrete crossed-bilinear /
  crossed-alternating calculations for Lemma 4.2, Theorem 4.3(i)–(iii), and Corollary 4.4(i)–(iii)
  on $D_{2^n}$, $Q_{2^n}$, and $E_1(p)$ (`tensorCenter_dihedralGroup`, `tensorDegree_dihedralGroup`,
  `exteriorDegree_dihedralGroup`, `commProb_dihedralGroup`, `tensorCenter_quaternionGroup_two`,
  `tensorDegree_quaternionGroup`, `exteriorDegree_quaternionGroup`, `commProb_quaternionGroup`,
  `tensorCenter_heisenbergGroup_zmod`, `tensorDegree_heisenbergGroup_zmod`,
  `exteriorDegree_heisenbergGroup_zmod`, `commProb_heisenbergGroup_zmod`, plus $D_{2^n}$ formalization note
  disproofs).
- [DegreeComparisons.lean](Papers/arxiv_1303_1364/DegreeComparisons.lean) — Concrete `Fin n → Multiplicative (ZMod p)`
  evaluations, strict comparison chains for $E_1(p)$ (all primes $p$, with $p = 2$ formalization note
  refutations and exponent-$2$ commutativity lemma), $Q_{2^n}$, $D_{2^n}$, and $C_p^{(n)}$
  (with $n = 1$ formalization note counterexample).
- [Computations.lean](Papers/arxiv_1303_1364/Computations.lean) — Adjusted formulation
  (`tensorDegree_isExtraspecialPGroup`), universal refutation
  (`tensorDegree_isExtraspecialPGroup_ne_printed`), and concrete counterexamples
  (`extraspecialPlus_two_two_counterexample`, `extraspecialPlus_three_two_counterexample`) for
  Theorem 4.3(iv), plus Section 3 non-vacuity witnesses on `DihedralGroup 4` and
  `TauCeti.HeisenbergGroup (ZMod 3)`.
- `## Formalization Notes` — Statement discrepancies and formalization notes.

## Source Correspondence

| Paper Reference | Main Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Sec. 1 definitions | `exteriorCentralizer`, `tensorCentralizer`, `tensorCenter`, `exteriorDegree`, `tensorDegree` | Faithful |
| Sec. 1 properties | `exteriorDegree_eq_one_iff_exteriorCenter_eq_top`, `exteriorDegree_eq_one_of_isCyclic`, `tensorDegree_eq_one_iff_subsingleton` | Faithful |
| Lemma 2.1 | `natCard_ker_commutatorHom_eq_mul`, `index_tensorCentralizer_le_card_ker_commutatorHom`, `index_tensorCentralizer_le_card_schurMultiplier_mul_card_nabla` | Faithful |
| Lemma 2.2 | `tensorDegree_eq_inv_card_mul_sum_conjClasses`, `tensorDegree_eq_inv_card_mul_sum_conjClasses_rep` | Faithful |
| Theorem 2.3 | `tensorDegree_ge_of_ker_commutatorHom`, `tensorDegree_le_of_smallestPrime`, `tensorDegree_bounds_of_smallestPrime` | Faithful |
| Corollary 2.4 | `tensorDegree_ge_of_schurMultiplier_mul_nabla` | Faithful |
| Corollary 2.5 | `tensorDegree_bounds_of_isMulCommutative`, `tensorDegree_asymptotic_of_isMulCommutative`, `tensorDegree_tendsto_of_isMulCommutative` | Faithful |
| Proposition 2.6 | `tensorDegree_eq_commProb_of_isSchurCover`, `exists_isSchurCover_alternating_fin_five` | Faithful |
| Theorem 2.7 | `tensorDegree_le_exteriorDegree`, `exteriorDegree_le_commProb`, `tensorDegree_le_exteriorDegree_le_commProb` | Faithful |
| Corollary 2.8 | `isUnicentral_of_isRightUnidegree`, `center_eq_tensorCenter_of_isLeftUnidegree`, `isUnicentral_and_center_eq_tensorCenter_of_isLeftAndRightUnidegree` | Faithful |
| Proposition 3.1 | `natCard_tensorCentralizer_le_quotient`, `tensorDegree_le_quotient`, `tensorDegree_eq_quotient_of_le_tensorCenter` | Faithful |
| Corollary 3.2 | `tfae_le_tensorCenter`, `le_tensorCenter_iff_tensorDegree_eq_quotient`, `le_tensorCenter_iff_nonempty_nonabelianTensorSquare_quotient_mulEquiv` | Faithful |
| Proposition 3.3 | `tensorDegree_le_sub_of_tensorCentralizer_ne_sharp`, `tensorDegree_le_sub_of_tensorCentralizer_ne`, `tensorDegree_le_sub_of_tensorCenter_eq_bot` | Faithful |
| Theorem 3.4 | `tensorDegree_le_inv_minFac_of_tensorCenter_eq_bot`, `commProb_le_inv_minFac_of_center_inf_commutator_eq_bot` | Faithful |
| Proposition 4.1 | `tensorDegree_elementaryAbelian`, `tensorDegree_fin_zmod`, `tensorDegree_of_mulEquiv_fin_zmod` | Faithful |
| Lemma 4.2 | `tensorCenter_eq_center_of_isExtraspecialPGroup`, `tensorCenter_heisenbergGroup_zmod`, `tensorCenter_dihedralGroup`, `tensorCenter_quaternionGroup_two` | Faithful |
| Theorem 4.3(i)–(ii) | `tensorDegree_quaternionGroup_two`, `tensorDegree_quaternionGroup`, `tensorDegree_dihedralGroup_four`, `tensorDegree_dihedralGroup` | Faithful |
| Theorem 4.3(iii) | `tensorDegree_heisenbergGroup_zmod`, `tensorDegree_heisenbergGroup_zmod_two`, `tensorDegree_heisenbergGroup_zmod_two_ne_printed` | Repaired ($p \ne 2$); see `## Formalization Notes` |
| Theorem 4.3(iv) | `tensorDegree_isExtraspecialPGroup`, `tensorDegree_isExtraspecialPGroup_ne_printed`, `extraspecialPlus_two_two_counterexample`, `extraspecialPlus_three_two_counterexample` | Repaired ($(2p^{2m}-1)/p^{4m}$); see `## Formalization Notes` |
| Corollary 4.4(i) | `heisenbergGroup_zmod_degree_chain`, `tensorDegree_lt_exteriorDegree_lt_commProb_heisenbergGroup_zmod`, `exteriorDegree_heisenbergGroup_zmod_two_ne_printed` | Repaired ($p \ne 2$ formula; chain all $p$); see `## Formalization Notes` |
| Corollary 4.4(ii) | `quaternionGroup_two_degree_chain`, `quaternionGroup_degree_chain`, `tensorDegree_lt_exteriorDegree_eq_commProb_quaternionGroup` | Faithful |
| Corollary 4.4(iii) | `dihedralGroup_four_degree_chain`, `dihedralGroup_degree_chain`, `tensorDegree_lt_exteriorDegree_lt_commProb_dihedralGroup`, `exteriorDegree_dihedralGroup_ne_commProb` | Repaired ($d^\wedge < d$); see `## Formalization Notes` |
| Corollary 4.4(iv) | `tensorDegree_lt_exteriorDegree_elementaryAbelian`, `exteriorDegree_lt_commProb_elementaryAbelian`, `exteriorDegree_eq_commProb_fin_one_zmod` | Repaired ($n \ge 2$); see `## Formalization Notes` |
