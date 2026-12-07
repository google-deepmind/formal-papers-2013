# Estimations of the Low Dimensional Homology of Lie Algebras with Large Abelian Ideals

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peyman Niroomand and Francesco G. Russo, *"Estimations of the low dimensional homology of Lie algebras with large abelian ideals"*, `arXiv:1302.6728v2` (published in *Bull. Belgian Math. Soc.* 21 (2014), 403–413).

## Source & Attribution

- **Title**: *Estimations of the low dimensional homology of Lie algebras with large abelian ideals*
- **Author(s)**: Peyman Niroomand, Francesco G. Russo
- **Copyright**: Copyright © 2013 Peyman Niroomand, Francesco G. Russo (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1302.6728 (`arXiv:1302.6728v2`); DOI: https://doi.org/10.36045/bbms/1407765880; Bull. Belgian Math. Soc. 21 (2014), 403-413
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, theorems, lemmas, corollaries, and proofs in `main.tex` are formalized inside `namespace Papers.arxiv_1302_6728` and proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

Five statement discrepancies in the compiled source text (and two minor notation slips in proof/statement exposition) are documented with concrete counterexamples and exact mathematical repairs proved under standard Lean axioms in [`Papers/arxiv_1302_6728/Errata.lean`](Papers/arxiv_1302_6728/Errata.lean) and [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_1302_6728.lean`](Papers/arxiv_1302_6728/) — Root module re-exporting the paper formalization.
- [`Papers/arxiv_1302_6728/NilpotentBounds.lean`](Papers/arxiv_1302_6728/NilpotentBounds.lean) — Batten–Moneyhun–Stitzinger bound, Witt's Möbius formula, Bosko–Stitzinger lower-central bound, Künneth formula (Lemma 2.1), abelian characterization (Lemma 2.2), Araskhan–Edalatzadeh–Salemkar bound and nilpotent formula (Lemma 2.3), Niroomand–Russo bound (Equation (1.3)), comparison theorem (Theorem 1.1), and non-vacuity witness on `SymplecticHeisenbergLie ℚ 2`.
- [`Papers/arxiv_1302_6728/MainTheorems.lean`](Papers/arxiv_1302_6728/MainTheorems.lean) — Pair Schur multiplier bounds (Theorem 1.2), Ganea–Stallings central sequences and epicenter characterizations (Lemma 2.4), central quotient bounds (Corollary 2.5), complement splitting (Equation (2.3)) and pair bounds (Corollary 2.6), triple Schur multiplier splitting and bounds (Theorem 1.3), final Corollary 2.7, and non-vacuity witnesses on `TauCeti.heisenberg ℚ` and `TauCeti.heisenberg ℚ × TauCeti.heisenberg ℚ`.
- [`Papers/arxiv_1302_6728/Errata.lean`](Papers/arxiv_1302_6728/Errata.lean) — Concrete counterexamples and repaired theorems for Equations (1.2), (1.7), (1.8), (2.1), and (2.2).
- [Formalization Notes](#formalization-notes) — Detailed summary of source statement discrepancies, counterexamples, and repairs.

## Upstream Canonical Carriers

The formalization builds on Chevalley–Eilenberg Lie homology, pair/triple chain complexes, Ganea–Stallings sequences, Frattini ideals, capability/epicenter, Witt's formula, Hopf's formula, and Heisenberg Lie algebras from `PaperLib` and `TauCeti`:

- `PaperLib.Algebra.Lie.Frattini`
- `PaperLib.Algebra.Lie.Homology.{ChainComplex,Kunneth,Capability,PairComplex,PairGaneaStallings,PairSplitting,TripleComplex,TripleExactSequence,TripleSplitting,CentralKernelBounds}`
- `PaperLib.Algebra.Lie.LyndonShirshov.WittFormula`
- `PaperLib.Algebra.Lie.SchurMultiplier.{HopfFormula,Heisenberg,Isoclinism}`
- `TauCeti.Algebra.Lie.Heisenberg`

## Verification

Verified on a single frozen `HEAD` commit via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system Papers.arxiv_1302_6728`, `lake exe axioms --module Papers.arxiv_1302_6728`, and static hygiene checks.

## Formalization Notes

All items below refer to the compiled text of `main.tex` (`arXiv:1302.6728v2`, Peyman Niroomand and Francesco G. Russo, *"Estimations of the low dimensional homology of Lie algebras with large abelian ideals"*, Bull. Belgian Math. Soc. 21 (2014), 403–413). Every disproof and repair is formalized strictly under standard Lean axioms in `Papers/arxiv_1302_6728/Errata.lean`.

### 1. Formula Equation (1.2) (`main.tex:121`)

- **Compiled claim**: For a nilpotent Lie algebra $L$ with $\dim L = n$ and $\dim L^2 = m \ge 1$,
  $$\dim M(L) \le \frac{1}{2}(m - m^2 + 2mn - 2n).$$
- **Counterexample** (`Papers.arxiv_1302_6728.yankosky_formula_disproved`): When $m = 1$, the right-hand side simplifies identically to $\frac{1}{2}(1 - 1 + 2n - 2n) = 0$. Taking the 3-dimensional Heisenberg Lie algebra `TauCeti.heisenberg k` over any field `k` gives a nonabelian nilpotent Lie algebra with $n = 3$, $m = 1$, and $\dim M(L) = 2 > 0$.
- **Repair** (`Papers.arxiv_1302_6728.yankosky_bound_repaired`, `yankosky_bound_repaired_rat`): Using the Niroomand–Russo bound Equation (1.3) and $\dim(L / L^2) = n - m \ge 2$ (`two_le_finrank_quot_derivedSeries_of_isNilpotent`), every finite-dimensional nonabelian nilpotent Lie algebra satisfies
  $$\dim M(L) \le \frac{1}{2}(n - m - 1)(n + m),$$
  which holds with equality ($2 = 2$) on `TauCeti.heisenberg k`.

### 2. Pair Ganea–Stallings sequence Equation (1.7) (`main.tex:182`)

- **Compiled claim**: The 8-term pair sequence is printed as
  $$H_3(L) \to H_3(L/N) \to M(L, N) \to M(L) \to M(L/N) \to \frac{L}{[L, N]} \to \frac{L}{L^2} \to \frac{L}{L^2 + N} \to 0,$$
  with $L / [L, N]$ in the sixth position instead of $N / [L, N]$.
- **Counterexample** (`Papers.arxiv_1302_6728.pairs_sequence_disproved`): For the 2-dimensional abelian Lie algebra `Fin 2 → k` and the 1-dimensional ideal `finTwoAxisIdeal k`, we have $\dim M(L / N) = 0$, $\dim(L / [L, N]) = 2$, $\dim(L / L^2) = 2$, and $\dim(L / (L^2 + N)) = 1$. By rank-nullity, **no** choice of linear maps $M(L/N) \to L/[L,N] \to L/L^2 \to L/(L^2+N) \to 0$ can be exact.
- **Repair** (`Papers.arxiv_1302_6728.pairs_sequence_repaired`, `pairs_sequence_repaired_witness`): Replacing $L / [L, N]$ with $N / [L, N] \simeq H_1(K_\bullet(L, N))$ yields an exact 8-term sequence for every Lie algebra $L$ and ideal $N$, matching dimensions $0 \to 1 \to 2 \to 1 \to 0$ on `(Fin 2 → k, finTwoAxisIdeal k)`.

### 3. Triple Ganea–Stallings sequence Equation (1.8) (`main.tex:214,218`)

- **Compiled claim**: The triple exact sequence is printed as
  $$H_3(L, I) \to H_3\left(\frac{L}{I}, \frac{I+J}{J}\right) \to M(L, I, J) \to M(L, J) \to M\left(\frac{L}{I}, \frac{I+J}{I}\right) \to \dots$$
  (and line `218` similarly writes $B(L/J, (I+J)/I)$), writing $H_3(L, I)$ instead of $H_3(L, J)$ in the first term and $(I+J)/J$ instead of $(I+J)/I$ in the second term.
- **Counterexample** (`Papers.arxiv_1302_6728.triples_sequence_disproved`): Even after reading $(I + J)/J$ as the ideal $(I + J)/I$ of $L/I$, taking $L =$ `Fin 3 → k`, $I = \bot$, and $J = \top$ gives $H_3(L, I) = 0$ and $M(L, I, J) = 0$, whereas $H_3(L / I, (I + J)/I) \simeq \bigwedge^3 k^3 \ne 0$. Hence **no** linear maps $H_3(L, I) \to H_3(L/I, (I+J)/I) \to M(L, I, J)$ can be exact at the middle term.
- **Repair** (`Papers.arxiv_1302_6728.triples_sequence_repaired`): Starting the long exact sequence of the short exact complex $0 \to K_\bullet(L, I, J) \to K_\bullet(L, J) \to K_\bullet(L/I, (I+J)/I) \to 0$ at $H_3(L, J) \to H_3(L/I, (I+J)/I) \to M(L, I, J) \to \dots$ yields exactness throughout (`tripleLongExactSequence_exact`).

### 4. Right exactness of Equation (2.1) (`main.tex:306`)

- **Compiled claim**: For $C \subseteq Z(N)$, Equation (2.1) states an exact sequence ending in
  $$\dots \to M(L, C) \to M(L, N) \to M(L/C, N/C) \to 0.$$
- **Counterexample** (`Papers.arxiv_1302_6728.schurpairs_disproved`): On `L := TauCeti.heisenberg k`, `N := ⊤`, and `C := center k L`, we have $C \le Z(L) \le Z(N)$, $\dim M(L, N) = 2$, and $\dim M(L/C, N/C) = 1$, yet the natural map `tripleQuotMultiplierMap k L C N` from $M(L, N)$ to $M(L/C, N/C)$ vanishes identically and is therefore not surjective.
- **Repair** (`Papers.arxiv_1302_6728.schurpairs_repaired_exact`, `schurpairs_dim_repaired`): Whenever $C \le N$ are ideals of $L$, the long exact sequence continues to $C/[L, C] \to N/[L, N]$:
  $$M(L, C) \to M(L, N) \to M(L/C, N/C) \to C/[L, C] \to N/[L, N],$$
  which remains exact and implies $\dim M(L, N) \le \dim M(L, C) + \dim M(L/C, N/C)$ (the inequality actually used in the proof of Theorem 1.2 at `main.tex:344`).

### 5. Surjection Equation (2.2) (`main.tex:310`)

- **Compiled claim**: `main.tex:308–310` displays `C ⊗ L / (L^2 + C) → M(L, C)` as a surjective sequence without restricting $\dim C$, and line `346` invokes $\dim M(L, C) \le \dim(C \otimes (L/C)/(L/C)^2)$.
- **Counterexample** (`Papers.arxiv_1302_6728.natural_surjection_disproved`): For $L =$ `Fin 2 → k` and $C = \top \le Z(L)$, $\dim(C \otimes (L/(L^2 + C))) = 0 < 1 = \dim M(L, C)$, so no linear surjection $C \otimes (L/(L^2 + C)) \twoheadrightarrow M(L, C)$ exists.
- **Repairs**:
  - When $\dim C = 1$ and $C \le Z(L)$ (the case actually used at `main.tex:342`), `centerTensorToPairMultiplier` is surjective and `M(L, C) ≃ L / (L^2 + C)` (`Papers.arxiv_1302_6728.natural_surjection_repaired_dim_one`).
  - For arbitrary finite-dimensional central ideals $C \le Z(L)$, including the missing $\dim M(C)$ term gives the sharp inequality
    $$\dim M(L, C) \le \dim M(C) + \dim C \cdot \dim \frac{L}{L^2 + C}$$
    (`Papers.arxiv_1302_6728.natural_surjection_repaired_general`).

### Expositional and Typographical Notes

- In the proof of Lemma 2.3 (`main.tex:251`), $\dim L / Z(L)$ is printed as $m - d$ instead of $n - d$; the lemma statement (`main.tex:249`) uses the correct $n - d - 1$.
- In Lemma 2.4 (j) (`main.tex:364`), `M(L) ≃ M(L/Z)/(L^2 ∩ Z)` abbreviates `M(L) ≃ M(L/Z) ⧸ W` for a submodule $W \simeq L^2 \cap Z$, formalized directly in `lemma_l5_tfae`.
- In the proof of the upper bound in Theorem 1.2 (`main.tex:340–349`), the letter $n$ is reused for $\dim N$ rather than $\dim L$ as in the theorem statement (`main.tex:187`); `theorem_t4_upper_sharp` formalizes the bound with $\dim N$, from which `theorem_t4_upper` with $\dim L$ follows immediately.
