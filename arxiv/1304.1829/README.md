# *On Double 3-Term Arithmetic Progressions* (`arXiv:1304.1829v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Theorem 4, Statement `(3a)` (`BJP_Nov-AVT.tex:382`, with Proof References at `L400, L403, L411`)

- **Source location**: Tom Brown, Veselin Jungić, and Andrew Poelstra, *On Double 3-Term Arithmetic Progressions*, `arXiv:1304.1829v3` (`BJP_Nov-AVT.tex`, line 382, and proof lines 400, 403, and 411).
- **Note**: In Theorem 4, item `(3a)` (`BJP_Nov-AVT.tex:381-382`) states that for every $t > 1$ there exists $T = T(t)$ such that for every $a > 1$ and every covering $\{a, a + 1, \dots, a + T - 1\} = A_1 \cup \cdots \cup A_t$, some piece $A_q = \{x_1 < x_2 < \cdots < x_p\}$ has indices $1 \le i < j < k$ satisfying
  \[
    x_1 + x_k = 2 x_j \quad \text{and} \quad i + k = 2 j,
  \]
  writing subscript $x_1$ in place of $x_i$ (the same typographical subscript $x_1$ recurs in the compactness discussion on lines 400 and 403, whereas statements `(2)`, `(2a)`, and `(3)` on lines 376, 377, and 380 write $x_i + x_k = 2 x_j$).
- **Counterexample under standing assumptions**: Taken literally with $x_1 + x_k = 2 x_j$, statement `(3a)` fails already for $t = 2$ and $a = 2$ at every $T \in \mathbb{N}$:
  - For $T \le 2$, $A_1 = A_2 = [2, 2 + T - 1]$ has cardinality at most $2$, admitting no triple $1 \le i < j < k \le |A_q|$.
  - For $T = 3$, $A_1 = \{2, 3\}$ and $A_2 = \{3, 4\}$ cover $\{2, 3, 4\}$ with $|A_1| = |A_2| = 2 < 3$.
  - For $T \ge 4$, $A_1 = \{2\} \cup [5, 2 + T - 1]$ and $A_2 = \{3, 4\}$ cover $[2, 2 + T - 1]$; $|A_2| = 2 < 3$, while in $A_1$ we have $x_1 = 2$ and $x_m = m + 3$ for all $m \ge 2$, so for every $1 \le i < j < k$ with $i + k = 2 j$ we have $k = 2 j - i \le 2 j - 1$ and hence
    \[
      x_1 + x_k = k + 5 \le 2 j + 4 < 2 j + 6 = 2 x_j.
    \]
  Meanwhile, statement `(3)` holds unconditionally at $t = 2$ (`thm4Cond3At_two`), so literal `(3a)` refutes both the implication `(3) \implies (3a)` at $t = 2$ (`BJP_Nov-AVT.tex:403`) and the $t$-by-$t$ equivalence between `(3)` and `(3a)` noted at `BJP_Nov-AVT.tex:411`. This counterexample is formalized in `Papers/arxiv_1304_1829/Equivalences.lean` (`not_thm4Cond3aLiteral`, `thm4Cond3At_two`).
- **Formalization**: Replacing $x_1 + x_k = 2 x_j$ with $x_i + x_k = 2 x_j$ (`FinsetHasDoubleThreeAP`, formalized as `Thm4Cond3a` in `Papers/arxiv_1304_1829/Equivalences.lean`) restores the six-way equivalence of Theorem 4 (`theoremFour_tfae`).

## Source & Attribution

- **Title**: *On Double 3-Term Arithmetic Progressions*
- **Author(s)**: Tom Brown, Veselin Jungić, Andrew Poelstra
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1304.1829 (`arXiv:1304.1829v3`, version `v1`, 2013-04-05); arXiv math.CO (2013)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Lean 4 (`v4.36.0`, `module` system) formalization of Tom Brown, Veselin Jungić, and Andrew Poelstra, *On Double 3-Term Arithmetic Progressions* (`arXiv:1304.1829v3`, `BJP_Nov-AVT.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems. All declarations live strictly inside `namespace Papers.arxiv_1304_1829`.

## Module Map

| Module | Contents |
| --- | --- |
| `PaperLib.Combinatorics.Words.AdditiveSquare` | Paper-independent additive powers, additive squares/cubes, ternary length-`8` abelian/additive-square theorem, and `Nat.BrownFreedmanConjecture` (`Nat.AdditiveSquareConjecture`) |
| `Papers.arxiv_1304_1829.Defs` | List/Finset/Set double `k`-APs, Problems 1 & 2, `w*(r, k)`, `w*(k; a₁, …, aᵣ)`, `w*(3, 3; d)`, Conjecture 2, and `Finset.rado_selection` compactness lemmas |
| `Papers.arxiv_1304_1829.RamseyAndBounds` | Proposition 1 (`problemOne_imp_problemTwo`), Section 2 additive-square reduction, Theorem 1 (`w*(2, 3) = 17`), Theorem 2 (`w*(3, 3) ≥ 414`), gap-bound bridges (`w*(3, 3) = w*(3, 3; 17)`, `w*(3; 3, 3) = 17`, `w*(3; 2, 2) = 7`) |
| `Papers.arxiv_1304_1829.SwarDoubleFourAP` | Verified `O(N log N)` SWAR double-`4`-AP checker (`not_listHasDoubleFourAP_of_swar`) and bit-to-lane tree partition verifier (`not_hasMonoDoubleArithProg_of_swar_and_match`) |
| `Papers.arxiv_1304_1829.WitnessColorZero` | Packed `15766`-element color-`0` list and kernel-checked `1024`-step SWAR certificates for `[1, 30829]` |
| `Papers.arxiv_1304_1829.WitnessColorOne` | Packed `15063`-element color-`1` list and kernel-checked `1024`-step SWAR certificates for `[1, 30829]` |
| `Papers.arxiv_1304_1829.TheoremThree` | Theorem 3 (`w*(2, 4) ≥ 30830`), explicit `2`-coloring `coloring30829`, and agreement with seed `[1, 10]` |
| `Papers.arxiv_1304_1829.Equivalences` | Theorem 4 (six-way `List.TFAE`), Remark 1 (`(3') ↔ (3a')` and `(2) → (3a')`), literal `(3a)` disproof (`not_thm4Cond3aLiteral`, `thm4Cond3At_two`), and Theorem 5 (`j - i = k - j ≥ m`) |
| `Papers.arxiv_1304_1829` | Top-level umbrella re-exporting all modules of the formalization |

## Formalized Results

- **Conjecture 1 & Problem 1 (`BJP_Nov-AVT.tex:76-77, 101-106`)**: `ProblemOne`, `problemOne_iff_brownFreedmanConjecture`, `problemOne_iff_additiveSquareConjecture` (`Defs.lean`).
- **Problem 2 & Proposition 1 (`BJP_Nov-AVT.tex:112-128`)**: `ProblemTwo`, `problemOne_imp_problemTwo`, `exists_infinite_colorClass_doubleThreeAP_of_problemOne` (`Defs.lean`, `RamseyAndBounds.lean`).
- **Section 2 Reduction (`BJP_Nov-AVT.tex:150-154`)**: `not_additiveSquareConjecture_of_exists_not_doubleVanDerWaerdenExists`, `exists_additiveSquareFree_word_of_step` (`RamseyAndBounds.lean`).
- **Theorem 1 (`BJP_Nov-AVT.tex:158-163`)**: `doubleVanDerWaerdenExists_two_three`, `doubleVanDerWaerden_two_three` (`w*(2, 3) = 17`), `doubleVanDerWaerdenENat_two_three` (`RamseyAndBounds.lean`).
- **Theorem 2 (`BJP_Nov-AVT.tex:165-177`)**: `not_hasMonoDoubleArithProg_three_three_413`, `not_isDoubleAPRamsey_three_three_413`, `doubleVanDerWaerdenENat_three_three_ge` (`w*(3, 3) ≥ 414`), `doubleVanDerWaerden_three_three_ge` (`RamseyAndBounds.lean`).
- **Gap-Bounded Bridges & Exact Values (`BJP_Nov-AVT.tex:210, 303-304`)**: `doubleVanDerWaerdenENat_three_three_eq_uniformGap_seventeen`, `gapDoubleVanDerWaerden_two_three_three` (`w*(3; 3, 3) = 17`), `gapDoubleVanDerWaerden_two_three_two_two` (`w*(3; 2, 2) = 7`) (`RamseyAndBounds.lean`).
- **Theorem 3 (`BJP_Nov-AVT.tex:214-217`)**: `coloring30829`, `colorClassIcc_coloring30829_10_zero`, `colorClassIcc_coloring30829_10_one`, `not_hasMonoDoubleArithProg_two_four_30829`, `doubleVanDerWaerdenENat_two_four_ge` (`w*(2, 4) ≥ 30830`), `doubleVanDerWaerden_two_four_ge` (`TheoremThree.lean`).
- **Theorem 4, Remark 1 & Theorem 5 (`BJP_Nov-AVT.tex:366-447`)**: `theoremFour_tfae` (`(1) ↔ (1a) ↔ (2) ↔ (2a) ↔ (3) ↔ (3a)`), `thm4Cond3Prime_iff_thm4Cond3aPrime`, `thm4Cond2_imp_thm4Cond3aPrime`, `theoremFive` (`Equivalences.lean`).
- **Conjectures (open statements formalized as `Prop`)**: `Nat.BrownFreedmanConjecture` (`Nat.AdditiveSquareConjecture`), `ProblemOne`, `ProblemTwo`, and `ConjectureTwo` (`w*(3, 3)` exists and `w*(2, 4)` does not exist).

## Formalization Context

- Verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- Open problems (`Conjecture 1`/`Problem 1`, `Problem 2`, `Conjecture 2`) are defined as explicit `Prop` statements and are never assumed unconditionally.
- Empirical computational search histograms and non-theorem commentary (Figures 1–3, experimental Tables 1–4 entries outside theorems, and the Section 5 `RamseyScript` overview) are outside the mathematical theorem scope, except where explicit exact entries proved in text (`w*(3; 2, 2) = 7`, `w*(3; 3, 3) = 17`, `w*(3, 3; 17) = w*(3, 3)`) are formalized alongside Theorems 1–5.
- One compiled typographical slip in Theorem 4 `(3a)` (`BJP_Nov-AVT.tex:382`, `x₁ + xₖ = 2 xⱼ` instead of `xᵢ + xₖ = 2 xⱼ`) is documented and refuted at `t = 2` in `## Formalization Notes` and `Equivalences.lean` (`not_thm4Cond3aLiteral`, `thm4Cond3At_two`).
