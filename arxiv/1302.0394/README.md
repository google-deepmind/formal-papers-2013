# The Weight Distributions of Some Cyclic Codes with Three or Four Nonzeros over $\mathbb{F}_3$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement discrepancies in `arXivcyclic.tex` (`arXiv:1302.0394v1`, Xiaogang Liu and Yuan Luo, *"The weight distributions of some cyclic codes with three or four nonzeros over $\mathbb{F}_3$"*), together with the compiling counterexamples on genuine finite-field carriers and the amended statements formalized in `Papers/arxiv_1302_0394/`.

---

### 1. Corollary `RQ02` (`arXivcyclic.tex`, Section 2.3, lines 389–394)

- **Source statement**: States without local hypotheses on $(\alpha_0, \alpha_1, \alpha_2)$ or $m$ that the rank $r_2'$ of the symmetric matrix $H_2'$ associated with $f_2'(x) = \alpha_0 x^2 + \alpha_1 x^{p+1} + \alpha_2 x^{p^2+1}$ takes values in $\{m, m - 1, m - 2, m - 3, m - 4\}$.
- **Note**: Corollary `RQ02` specializes Lemma `RQ002` (lines 383–386) at $d = 2$. Lemma `RQ002` assumes both $(\alpha_0, \dots, \alpha_d) \ne (0, \dots, 0)$ (in the preceding sentence on line 383) and $d \le \lfloor m / 2 \rfloor$ (which at $d = 2$ requires $m \ge 4$). Without $(\alpha_0, \alpha_1, \alpha_2) \ne (0, 0, 0)$, the zero tuple yields $H_2' = 0$ of rank $0 \notin \{5, 4, 3, 2, 1\}$ for $m = 5$; without $m \ge 4$, over $\mathbb{F}_{3^3}$ ($m = 3$), $m - 4 = -1 < 0$ and the nonzero tuple $(0, 1, -1)$ satisfies $\mathrm{Tr}_{\mathbb{F}_{27}/\mathbb{F}_3}(x^4 - x^{10}) = \mathrm{Tr}((x^4) - (x^4)^3) = 0$ for all $x \in \mathbb{F}_{27}$, giving rank $0$ while $\{3, 2, 1, 0, -1\}$ contains a negative integer.
- **Counterexamples & amended theorem (`Papers/arxiv_1302_0394/Basic.lean`)**:
  - `Papers.arxiv_1302_0394.rq02_zero_counterexample`: over `GaloisField 3 5` ($m = 5$), `![0, 0, 0]` has rank $0 \notin \{5, 4, 3, 2, 1\}$.
  - `Papers.arxiv_1302_0394.rq02_small_m_counterexample`: over `GaloisField 3 3` ($m = 3$), the nonzero tuple `![0, 1, -1]` has rank $0$ while $(3 : \mathbb{Z}) - 4 < 0$.
  - `Papers.arxiv_1302_0394.rq02_rank_mem` (and `rq02_int_bounds`): proves `rank ∈ {m, m - 1, m - 2, m - 3, m - 4}` for all odd primes $p \ne 2$, $m \ge 4$, and $(\alpha_0, \alpha_1, \alpha_2) \ne (0, 0, 0)$.

---

### 2. Lemma `MS02` and Corollary `CQ02` (`arXivcyclic.tex`, Section 3.4, lines 951–977)

- **Source statements**: Both Lemma `MS02` (line 952) and Corollary `CQ02` (line 971) write *"Let $m = 2t + 1, t \ge 2$ and $q = p^m - 1$ where $p$ is an odd prime"*, and Corollary `CQ02` equates $2 n_0 = a_n$, $n_{-1,1} + n_{1,1} + 2 n_2 = a_{n-1}$, and $n_{-1,3} + n_{1,3} + 2 n_4 = a_{n-2}$ using the value-set notation `(0002)` ($N_{\varepsilon, j} = \{(\alpha, \beta, \gamma) \mid S(\alpha, \beta, \gamma) = \varepsilon i p^{(m+j)/2}\}$ for even $j$).
- **Discrepancies**:
  1. **Field cardinality vs. code length typo**: Writing $q = p^m - 1$ conflates the code length $l = p^m - 1$ with the field order $q = p^m$ (for odd prime $p$ and $t \ge 2$, $p^{2t+1} - 1$ is an even integer $\ge 242$ and therefore never a prime power, whereas the proof at line 980 explicitly uses $|X| = p^{3m} = q^3$).
  2. **Congruence $p \equiv 3 \pmod 4$ in `(0002)`**: For odd-rank quadratic forms ($r = m - j$ odd, i.e., $j \in \{0, 2, 4\}$ under $m = 2t + 1$), Lemma `FL002`(i) shows that $S(\alpha, \beta, \gamma)$ is purely imaginary ($\pm i p^{(m+j)/2}$, matching `(0002)`) only when $p \equiv 3 \pmod 4$. When $p \equiv 1 \pmod 4$ (for instance $p = 5$, $m = 5$), every quadratic Gauss sum over $\mathbb{F}_p$ is real, so $N_{\pm 1, 0}, N_{\pm 1, 2}, N_{\pm 1, 4}$ as defined in `(0002)` are empty ($n_0 = n_2 = n_4 = 0$) whereas $a_n > 0$. The geometric rank-pair count itself holds for all odd primes $p$.
- **Counterexample & amended theorems (`Papers/arxiv_1302_0394/AssociationSchemes.lean`)**:
  - `Papers.arxiv_1302_0394.cq02_mod_four_one_counterexample`: over `GaloisField 5 5` ($p = 5 \equiv 1 \pmod 4$, $m = 5 = 2 \cdot 2 + 1$), `nExpSumEven 5 (GaloisField 5 5) 0 = 0` while `0 < ef002DistCoeff 5 5 0`.
  - `Papers.arxiv_1302_0394.ms02` and `Papers.arxiv_1302_0394.cq02_rank_card`: prove the `(m, t - 1)`-set property and the paired-rank enumerator identities for all odd primes $p \ne 2$ with $|F| = p^m$ ($m = 2t + 1, t \ge 2$).
  - `Papers.arxiv_1302_0394.cq02_eq`: proves the multiplicity equations $2 n_0 = a_n$, $n_{-1,1} + n_{1,1} + 2 n_2 = a_{n-1}$, and $n_{-1,3} + n_{1,3} + 2 n_4 = a_{n-2}$ for all primes $p \equiv 3 \pmod 4$ with $|F| = p^m$ ($m = 2t + 1, t \ge 2$).

---

### 3. Theorem `C022` (`arXivcyclic.tex`, Section 4, lines 1410–1413 & Table `TAB03`, lines 1417–1447)

- **Source statement**: Theorem `C022` (line 1411) states *"Let $p = 3$ and $q = p^m$ where $m \equiv 1 \pmod 4$ satisfying $3 \nmid m$. The multiplicities of the exponential sums $R'(\alpha, \beta, \gamma, \delta)$ and the weight distribution of the cyclic code $\mathcal{C}_2$ are listed in Table `TAB03`"*, omitting the bound $m > 1$ that appears in Section 3.4 (Corollary `CQ002`, Lemma `M05`, and Theorem `C002`).
- **Note**: While the shifted exponential-sum multiplicities of Lemma `C001` (`TAB02`) and the $R'(\alpha, \beta, \gamma, \delta)$-multiplicities in Table `TAB03` hold in exact rational arithmetic (`ℚ` with integer powers $3^{m-k}$) even at $m = 1$ ($F = \mathbb{F}_3$, where $n_0 = 9$, $n_{1,1} = 8$, and $n_{-1,1} = n_2 = n_{\pm 1, 3} = n_4 = 0$), the **weight distribution of the cyclic code $\mathcal{C}_2$** in Theorem `C022` fails at $m = 1$. Specifically, for $m = 1$ ($F = \mathbb{F}_3$, primitive element $\pi = 2$), we have $\pi^{-2} = \pi^{-4} = \pi^{-10} = 1$, so the four defining nonzeros $\pi^{-1}, \pi^{-2}, \pi^{-4}, \pi^{-10}$ collapse to $\{\pi^{-1}, 1\} = \{2, 1\}$: `codeC2 (ZMod 3) 2` is the full space $\mathbb{F}_3^2$ of cardinality $9$ (not $3^{4m} = 81$) with weight distribution $(A_0, A_1, A_2) = (1, 4, 4)$, whereas Row 1 of Table `TAB03` assigns weight $3^{1-1}(3 - 1) = 2$ the multiplicity $2 \cdot 9 \cdot 3^0 + 8(3^1 - 3^0) + (3^1 - 1) = 36$ ($A_2 = 4 \ne 36$). Imposing $1 < m$ (which together with $m \equiv 1 \pmod 4$ implies $m \ge 5$) makes the four cyclotomic cosets pairwise disjoint of size $m$, so `codeC2Map` is injective and all 11 weight rows of Table `TAB03` match `Set.weightDistribution` of `codeC2`.
- **Counterexample & amended theorems (`Papers/arxiv_1302_0394/ShiftedSums.lean`, `CodeC2.lean`)**:
  - `Papers.arxiv_1302_0394.c001_tab02` (`ShiftedSums.lean`) and `Papers.arxiv_1302_0394.c022_puncturedExpSum_card_rat` (`CodeC2.lean`): prove Lemma `C001` (`TAB02`) and the $R'$-multiplicity part of Theorem `C022` (`TAB03`) unconditionally in `ℚ` for all $m \equiv 1 \pmod 4$ with $3 \nmid m$ (including $m = 1$).
  - `Papers.arxiv_1302_0394.c022_m_eq_one_counterexample` (`CodeC2.lean`): proves on `ZMod 3` ($\pi = 2$, $m = 1$) that `Nat.card (codeC2 (ZMod 3) 2) = 9` and `(A_0, A_1, A_2) = (1, 4, 4)` while `{p ≠ (0, 0) | R'(p) = 0}.ncard = 36` at target weight `codeC2Weight 1 0 = 2`.
  - `Papers.arxiv_1302_0394.c022_weightDistribution_codeC2` (`CodeC2.lean`): proves the complete weight distribution of `codeC2 F π` across all 11 rows of Table `TAB03` for $1 < m$, $m \equiv 1 \pmod 4$, and $3 \nmid m$.

## Source & Attribution

- **Title**: *The weight distributions of some cyclic codes with three or four nonzeros over $\mathbb{F}_3$*
- **Author(s)**: Xiaogang Liu, Yuan Luo
- **Copyright**: Copyright © 2013 Xiaogang Liu, Yuan Luo (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1302.0394 (`arXiv:1302.0394v1`); arXiv cs.IT / math.IT (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every compiled definition, lemma, proposition, theorem, corollary, table, and numerical example of `arXiv:1302.0394v1` is formalized inside `namespace Papers.arxiv_1302_0394` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero open-conjecture hypotheses. In particular, the cited association-scheme prerequisites of Delsarte–Goethals (1975) on alternating bilinear forms and Egawa (1985, Theorems 1 and 2) on symmetric matrices over finite fields of odd characteristic are proved from scratch under standard Lean axioms in `PaperLib/Combinatorics/AssociationScheme/`.

All codes, Hamming weights, weight distributions, quadratic forms, and association schemes are stated directly on canonical shared carriers:

- **Cyclic evaluation codes & weight distributions**: `TauCeti.LinearCode`, `TauCeti.IsCyclicCode`, `TauCeti.cyclicEvalMap`, `TauCeti.cyclicEvalCode`, `hammingNorm`, and `Set.weightDistribution`.
- **Finite-field quadratic forms & Gauss sums**: `FiniteField.traceQuadMatrix`, `Matrix.IsSymm.diagQuadChar`, `Matrix.puncturedQuadGaussSum`, `ZMod.cyclotomicCoset`, `ZMod.stdAddChar`, and `quadraticChar`.
- **Alternating & symmetric matrix association schemes**: `Matrix.altMatrixSubmodule`, `Matrix.symmSubmodule`, `IsSymmAssociationScheme`, `IsPrimitiveIdempotentBasis`, `IsFormallySelfDual`, `firstEigenmatrix`, `secondEigenmatrix`, `intersectionNumber`, `valency`, `multiplicity`, `innerDist`, and `qBinom`.

## Section-to-Module Mapping

| Source section (`arXiv:1302.0394v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Sections 2.1–2.3 & Section 3 setup | `Papers/arxiv_1302_0394/Basic.lean` | Multi-nonzero trace evaluation codes `tupleCyclicEvalCode`, canonical ternary cyclic codes `codeC1` ($\dim_{\mathbb{F}_3} = 3m$) and `codeC2` ($\dim_{\mathbb{F}_3} = 4m$), weight-to-exponential-sum identities (`C01`), quadratic Gauss-sum evaluations (`FL002`, `ES02`, `RO01`, `R0022`), cyclotomic coset sizes (`GCD002`), trace quadratic-form rank bounds (`RQ002`, repaired `RQ02`), and diagonal quadric counts (`SE01`, `SE02`). |
| Section 3.1 | `Papers/arxiv_1302_0394/Moments.lean` | Power-sum algebraic system counts (`solCountTwo`, `inhomSolCountThree`, `solCountThree`), first three exponential-sum moments (`ES001`), 10-class value-set decomposition (`expSumTriplesSet`), and moment system (`ES002`). |
| Section 3.2 | `Papers/arxiv_1302_0394/FourthMoment.lean` | Four-variable inhomogeneous and homogeneous system counts (`CM001`, `CM01`), fourth moment (`S04`), Corollary `C02`, and joint witness `moments_galoisField_three_five`. |
| Section 3.3 & early Section 3.4 | `Papers/arxiv_1302_0394/AssociationSchemes.lean` | Skew-symmetric Singleton bound and equality inner distribution (`MS04`), Egawa's symmetric-matrix association scheme (`egawa_symmMatrix_isAssociationScheme`), parameter equality with the order-$(m+1)$ alternating scheme (`PQS`), symmetric-matrix Singleton bound (`EF002`), trace quadratic-form `(m, t - 1)`-set (`MS02`), rank-pair counts (`CQ02`), and closed forms for $a_n, a_{n-1}, a_{n-2}$. |
| Section 3.4 | `Papers/arxiv_1302_0394/CodeC1.lean` | Explicit multiplicity formulas (`CQ002`), five-variable system count via fifth moment (`M05`), **Theorem `C002`** (`c002_weightDistribution` on `Set.weightDistribution` of `codeC1`), and **Example 1** (`example_codeC1_m5` over `GaloisField 3 5`: $A_{162} = 9740258$, $A_{144} = 2548260$, $A_{180} = 2038608$, $A_{108} = 14520$, $A_{216} = 7260$). |
| Section 4 (Part 1) | `Papers/arxiv_1302_0394/ShiftedSums.lean` | Table I rank-invariant correspondence (`TAB01`), unconditional **Lemma `C001`** (`c001_tab02` and `c001_tab02_block_rat` over `ℚ`), and natural-exponent evaluations of all 40 cells of Table II (`TAB02`) for $1 < m$. |
| Section 4 (Part 2) | `Papers/arxiv_1302_0394/CodeC2.lean` | Real-part identity $R' = 2\,\mathrm{Re}(S')$ (`puncturedExpSumShiftedQuadPoly_three_eq_two_mul_re`), **Theorem `C022`** (`c022_puncturedExpSum_card_rat`, `c022_puncturedExpSum_card`, and `c022_weightDistribution_codeC2` across all 11 rows of Table III / `TAB03` on `Set.weightDistribution` of `codeC2`), **Example 2** (`example_codeC2_m5` over `GaloisField 3 5`), and $m = 1$ code-weight counterexample `c022_m_eq_one_counterexample`. |

## Reusable Prerequisite Modules Added to `PaperLib/`

- `PaperLib/FieldTheory/Finite/TraceQuadraticForm.lean`: Trace quadratic forms $\mathrm{Tr}_{F/\mathbb{F}_p}(\sum_{i=0}^d c_i x^{p^i+1})$, radical bound $|\ker H| \le p^{2d}$, and rank lower bound $\mathrm{rank}(H) \ge m - 2d$.
- `PaperLib/NumberTheory/Cyclotomic/PowerCoset.lean`: Exact $p$-cyclotomic coset cardinalities for $1 + p^i \pmod{p^m - 1}$ via $\gcd(p^k + 1, p^m - 1)$.
- `PaperLib/NumberTheory/GaussSum/QuadraticForm.lean`: Quadratic Gauss sums, affine-shifted Gauss sums, punctured Gauss sums, and fiber multiplicities of $X H X^T + A X^T$ over $\mathbb{F}_p^m$ for odd prime $p$.
- `PaperLib/Combinatorics/AssociationScheme/TranslationFourier.lean`: Character-Fourier eigenmatrices on finite abelian translation association schemes, bilinear-form parameter family $P_k(i; b, c, n)$, parameter uniqueness from equal first eigenmatrices, and Delsarte's Singleton bound with equality inner distribution.
- `PaperLib/Combinatorics/AssociationScheme/AlternatingBorderRank.lean` & `AlternatingMatrixScheme.lean`: Rank-change steps and Delsarte–Goethals association scheme on $\mathrm{Alt}_m(\mathbb{F}_q)$ (including characteristic $2$).
- `PaperLib/Combinatorics/AssociationScheme/SymmetricBorderRank.lean` & `SymmetricMatrixScheme.lean`: Symmetric border-rank step counts and Egawa's association scheme on $\mathrm{Sym}_m(\mathbb{F}_q)$ ($\mathrm{char}(\mathbb{F}_q) \ne 2$) with parameter isomorphism to $\mathrm{Alt}_{m+1}(\mathbb{F}_q)$.
