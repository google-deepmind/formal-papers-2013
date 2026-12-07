# Formalization of `arXiv:1307.6894v1` — The Operad of Temporal Wiring Diagrams

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `main.tex` (`arXiv:1307.6894v1`, publication date `2013-07-25`, compiled document lines `422–2495`). All other formalized definitions, announcements, lemmas, propositions, examples, and Theorem 3.5.1 in Sections 2 and 3 match the compiled paper verbatim.

### 1. Section 3.4 (`main.tex:1942`): Upper Summation Limit in the Displayed `"Fib"` Output List

- **Source location**: `main.tex`, Section 3.4, line `1942` (`arXiv:1307.6894v1`).
- **Source statement**: For an input list $\ell \in \mathrm{List}(\{*\})$ of length $t$, line `1942` prints:
  $$\mathrm{Fib}"(n) = \mathcal{P}(\psi)(``1+\Sigma")(\ell) = \left[1, 1, 2, 3, \ldots, 1 + \sum_{i=1}^{t-2} \mathrm{Fib}"(i)\right].$$
- **Note**: Because $\mathrm{Fib}" = \mathcal{P}(\psi)(``1+\Sigma")$ is a $1$-historical propagator, an input list $\ell$ of length $t$ produces an output list of length $t + 1$, as shown directly in the paper's preceding calculation table (`main.tex:1934–1938`; for instance, when $t = 4$, $\mathcal{P}(\psi)(``1+\Sigma")([*,*,*,*]) = [1, 1, 2, 3, 5]$). Thus the final entry of the output list is $\mathrm{Fib}"(t + 1)$, which by Lucas's identity (`main.tex:1943`, formalized as `lucas_fib_identity`) equals $1 + \sum_{i=1}^{t-1} \mathrm{Fib}"(i)$ — with upper summation limit $t - 1$ rather than $t - 2$ (the displayed formula $1 + \sum_{i=1}^{t-2} \mathrm{Fib}"(i)$ evaluates to $\mathrm{Fib}"(t)$ for all $t \ge 2$). Separately, the prose statement of Lucas's identity on line `1943` itself ($\mathrm{Fib}"(t) = 1 + \sum_{i=1}^{t-2} \mathrm{Fib}"(i)$ for $t \ge 2$) is accurate, and the left-hand notation $\mathrm{Fib}"(n)$ on line `1942` appears to be a minor typographical slip for $\mathrm{Fib}"(\ell)$.
- **Formalized counterexamples (`Papers/arxiv_1307_6894/Examples.lean`)**:
  - `Papers.arxiv_1307_6894.fib_line_1942_counterexample`: exhibits $\ell = [*, *, *, *]$ of length $t = 4$ on the paper's actual propagator `fibProp`, proving that its final (0-based 4th) output entry is `5`, whereas $1 + \sum_{i=1}^{4-2} \mathrm{Fib}"(i) = 3$, and proving `5 ≠ 3`.
  - `Papers.arxiv_1307_6894.fib_line_1942_counterexample_general`: for every $t \ge 2$ and every $\ell$ of length $t$, proves that the final (`t`-th, 0-indexed) entry of `wireProj .c (fibProp l)` equals `Nat.fib (t + 1)`, while `1 + ∑ i ∈ Finset.Ico 1 (t - 1), Nat.fib i` equals `Nat.fib t`, and proves them unequal.
- **Amended formal statement**:
  - `Papers.arxiv_1307_6894.fib_line_1942_repaired`: for every input list $\ell$ of length $t \ge 1$, proves that the final entry of `wireProj .c (fibProp l)` equals `1 + ∑ i ∈ Finset.Ico 1 l.length, Nat.fib i` (matching $1 + \sum_{i=1}^{t-1} \mathrm{Fib}"(i)$ in 1-based indexing).

## Source & Attribution

- **Title**: *The operad of temporal wiring diagrams: formalizing a graphical language for discrete-time processes*
- **Author(s)**: Dylan Rupel, David I. Spivak
- **Copyright**: Copyright © 2013 Dylan Rupel, David I. Spivak (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1307.6894 (`arXiv:1307.6894v1`); arXiv math.CT (2013), Publication Date: 2013-07-25
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, announcements, lemmas, propositions, theorems, and mathematical examples from **Sections 2 and 3** of `arXiv:1307.6894v1` (compiled span `main.tex`, lines `422–2495`; Section 1's cookie-recipe diagram is also formalized in `BlackBox.lean`, while Section 4 *Future work* consists solely of informal discussion). All results are proved completely with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1307_6894`.

A single statement discrepancy in Section 3.4 (`main.tex:1942`) concerning the upper summation bound of the displayed Fibonacci output list is documented, counterexampled on the paper's actual propagator, and proved in amended form in `## Formalization Notes`.

## Canonical Shared Carriers Used

- **Symmetric multicategories / colored operads & algebras**: `CategoryTheory.SymmetricMulticategory`, `CategoryTheory.Multifunctor`, `CategoryTheory.instSymmetricMulticategoryType`, `CategoryTheory.UnderlyingCat`, `CategoryTheory.Operad.comm`, `CategoryTheory.Operad.commAlgEquivCommMonCat`, `CategoryTheory.Operad.algMultifunctorEquiv` (from `PaperLib.CategoryTheory.Operad.{Basic,Multicategory,Algebra,Commutative}`).
- **Pointed sets**: `CategoryTheory.Pointed`, `CategoryTheory.typeToPointed` (`Mathlib.CategoryTheory.Category.Pointed`).
- **Pushouts in sets**: `CategoryTheory.IsPushout`, `IsPushout.paste_horiz`, `IsPushout.paste_vert` (`Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic` and `Mathlib.CategoryTheory.Types.Basic`).
- **Streams & Fibonacci numbers**: `Stream'`, `Stream'.take` (`Mathlib.Data.Stream.Defs` / `Init`), and `Nat.fib`, `Nat.fib_succ_eq_succ_sum` (`Mathlib.Data.Nat.Fib.Basic`).

## Module Structure & Source Correspondence

| Module | Paper Section(s) | Key Formalized Items |
|:--- |:--- |:--- |
| [`Papers/arxiv_1307_6894.lean`](Papers/arxiv_1307_6894/) | All | Public umbrella re-exporting all submodules |
| [`OperadBackground.lean`](Papers/arxiv_1307_6894/OperadBackground.lean) | §2.1, §3.1 | Map-indexed composition (`operadCompAlong`), `SetsObj`, `commutativeOperad`, `commMultifunctorEquivCommMonCat` |
| [`BlackBox.lean`](Papers/arxiv_1307_6894/BlackBox.lean) | §1, §2.2 (Announcements 2.2.1, 2.2.3, 2.2.6; Examples 2.2.2, 2.2.5; Remark 2.2.4), §2.3 | `BlackBox`, `WiringDiagramRep`, `WiringDiagram`, `id`, `reindex`, `tensor`, `exBlackBox`, `cookieDiagram`, `fibX`/`fibY`/`fibZ`/`fibPhi`/`fibPsi` |
| [`Historical.lean`](Papers/arxiv_1307_6894/Historical.lean) | §3.2 | `listEquivSigmaFin`, `zipWithEquiv`, `HistoricalProp`, `delayProp`, closure lemmas, `StreamHistoricalProp`, `histPUnitEquivStream`, `historicalEquivStreamHistorical` |
| [`WiringPushout.lean`](Papers/arxiv_1307_6894/WiringPushout.lean) | §2.2 (Lemma 2.2.7, Announcement 2.2.8), §2.3 | `YWire`, pushout span maps, `pushout_lemma` (`IsPushout`), `compTensor`, `comp`, `comp₁`, `fibOmega` |
| [`WiringOperad.lean`](Papers/arxiv_1307_6894/WiringOperad.lean) | §2.4 | Identity pushout isomorphisms, pushout pasting for associativity, equivariance, `SymmetricMulticategory BlackBox.{u}`, `wdCompAlong`, `UnderlyingCat` bridge |
| [`PropagatorCascade.lean`](Papers/arxiv_1307_6894/PropagatorCascade.lean) | §3.3 (Announcements 3.3.1, 3.3.3; Remark 3.3.2), §3.5 (Lemma 3.5.2) | `Propagator`, `Propagator.tensor`, `shuttle`/`shuttleIn`/`shuttleOut`/`evalProp`/`cascade` ($S, S', S'', E, C$), invariance under `Equiv`, identity, reindexing, tensor laws |
| [`PropagatorAlgebra.lean`](Papers/arxiv_1307_6894/PropagatorAlgebra.lean) | §3.5 (Theorem 3.5.1; Lemmas 3.5.3–3.5.5) | `IndHyp`, `production_lemma_1`, `production_lemma_2`, `main_induction_step`, `propagatorMap_comp`, `propagatorAlgebra` |
| [`Examples.lean`](Papers/arxiv_1307_6894/Examples.lean) | §3.3, §3.4 | `runningSumProp`, `plusProp`, `onePlusSumProp`, `fibProp`, `lucas_fib_identity`, `fib_comp_check`, line 1942 counterexamples/repair, `intended_domain_nonvacuous` |

## Verification

Every submodule and the umbrella target `Papers.arxiv_1307_6894` build with zero warnings and zero `sorry`s, pass Lean linters (`lake exe runLinter`), module-system verification (`lake exe module-system`), and axiom verification (`lake exe axioms --module 'Papers.arxiv_1307_6894'`) using only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
