# Chemical Concrete Machine (`arXiv:1309.6914v1`)

This directory contains a complete Lean 4 (`v4.36.0`, `module` system) formalization of Marius
Buliga, *"Chemical concrete machine"* (`arXiv:1309.6914v1`, compiled source
`concrete_machine.tex` and referenced diagrams), proved entirely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional
axioms.

## Source & Attribution

- **Title**: *Chemical concrete machine*
- **Author(s)**: Marius Buliga
- **Copyright**: Copyright © 2013 Marius Buliga (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1309.6914 (`arXiv:1309.6914v1`); arXiv cs.FL (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Shared Carriers

The formalization builds on canonical upstream abstractions from `PaperLib`:

- [`PaperLib.Logic.ProofTheory.Rewriting`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/ProofTheory/Rewriting.lean):
  `Relation.IsNormalForm`, `Relation.Joinable`, `Relation.EqvGen`, `Relation.ReflTransGen`,
  `Relation.isNormalForm_iff`, `Relation.eq_of_isNormalForm_of_reflTransGen`.
- [`PaperLib.Computability.TypeTheory.CombinatoryAlgebra`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/TypeTheory/CombinatoryAlgebra.lean):
  `CombinatoryAlgebra`, `CombinatoryAlgebra.IsCombinatorilyComplete`,
  `CombinatoryAlgebra.isCombinatorilyComplete_iff_exists_bckw`.
- [`PaperLib.Computability.TypeTheory.BCKWAlgebra`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/TypeTheory/BCKWAlgebra.lean):
  `BCKWAlgebra`, `BCKWAlgebra.selfAppToWComb`, `BCKWAlgebra.ofSelfApp_wComb_mul`,
  `BCKWAlgebra.exists_nontrivial_bckwAlgebra`, `BCKWTerm`, `BCKWTerm.Step`, `BCKWTerm.Reduces`.

Every formalizable definition, diagram construction, proposition, and theorem in
`concrete_machine.tex` is formalized in `namespace Papers.arxiv_1309_6914`:

1. **Port-graph molecules and traced monoidal calculus** (`TraceWire`, `NestedTrace`, `PortNet`,
   `PortNetTensor`, `PortNetComp`, `PortNetPlug`, `PortNetAlgebra`, `TracedMonoidal`):
   Defines `Mol α m n` (Definition 2.1, `ess_101.jpg`, `convention_1.jpg`, `ess_2.jpg`) as
   universe-polymorphic locally planar port graphs built from the essential molecules (`appNode`,
   `fanOutNode`, `fanInNode`, `absNode`, `terminalNode`, `idWire`, `loopMol`) and arbitrary
   user-specified `"other molecules"` (`atomNode`), closed under port-preserving isomorphism
   `MolIso`, disjoint union `tensor`, feedback tracing `trace` (tracking pure nodeless loops),
   sequential composition `comp`, and submolecule plugging `plug`.
2. **Enzymes, local reaction moves, and directionality invariants** (`Moves`, `MovesInvariants`,
   `Disentangle`):
   Formalizes Definition 2.2 (`convention_2.jpg`–`convention_6.jpg`, `ess_102.jpg`, `ess_3.jpg`)
   with all 12 local reaction rules (including `π₁`–`π₅` and `loopElim`) in `+` and `-` polarities,
   directed reduction relations `ForwardReduces` and `ForwardGarbReduces` modulo `GARB`,
   multipliers (`IsMultiplier`), co-multipliers (`IsCoMultiplier`), propagators (`IsPropagator`),
   inert-core non-collapse (`embedsCore_of_forwardGarbReduces`,
   `not_joinable_of_inertCore_backRootPort_ne`), symmetric collapse modulo `GARB`
   (`eqvGen_allMoves_garb_collapses`), the `DISENTANGLE` transformation (`bckw_5.jpg`) together with
   its `CO-ASSOC`-only obstruction (`coAssoc_cannot_disentangle`), and the `dupApp` propagator
   (`bckw_7.jpg`, `bckw_8.jpg`).
3. **Lists, locks, sets, pairs, and zipper multipliers** (`ZipperRedex`, `ZippersAndLocks`,
   `SetsAndMultipliers`):
   Formalizes Section 3 (`zip_list_1.jpg`–`zip_list_5.jpg`, `zip_split_1.jpg`–`zip_split_5.jpg`),
   including sequential `β`/`φ`/mixed zippers, unique `β⁺` redex characterization
   (`betaZipper_uniqueBetaRedex`), single- and dual-enzyme locks (`lockedBetaZipper`, `lockedArrow`,
   `lockedArrow_no_betaOnly`, `lockedArrow_no_phiOnly`), parallel sets (`betaSet`, `phiSet`,
   `mixedSet`), the dual-enzyme pair switch (`pairSwitch_beta_reduces`, `pairSwitch_phi_reduces`),
   and the inductive theorem `betaZipper_isMultiplier` (`zip_split_1.jpg`–`zip_split_4.jpg`).
4. **Distributivity propagators, $B, C, K, W', W$ combinators, conditionals, and Turing
   universality** (`DistPropagators`, `Combinators`, `BCKWReductions`, `Conditionals`,
   `Universality`):
   Formalizes Section 4 (Definition 4.1, Theorem 4.2, `global_fanout.jpg`, `ad.jpg`,
   `ad_1.jpg`, `bckw_2.jpg`–`bckw_8.jpg`, `bckw_1111.jpg`–`bck_113.jpg`), proving that every
   combinator molecule is a multiplier (`bMol_isMultiplier`, `cMol_isMultiplier`, `kMol_isMultiplier`,
   `wPrimeMol_isMultiplier`, `wMol_isMultiplier`, `IsMultiplier.appMol`), atom preservation
   (`not_isMultiplier_atomNode`), elimination of `GLOBAL FAN-OUT` inside arbitrary contexts
   (`globalFanOut_eliminated_of_isMultiplier`, `globalFanOut_cospan_of_isCombinatorMol`), weak
   simulation of Curry's $\{B, C, K, W\}$ system (`forwardGarbReduces_of_bckwReduces`,
   `ccm_bckw_universality`), nontriviality (`Quot BCKWTerm.Step` combinatory completeness with
   `K ≠ B` and non-joinable `TRUE` vs. `FALSE`), dynamical/algebraic separation of `wPrimeMol` ($W'$)
   from Curry's `wMol` ($W$), and reaction-site uniqueness across `IFTHENELSE TRUE/FALSE A B`.

## Module & Theorem Index

| Module | Key Declarations & Mathematical Content | Source Correspondence |
| :--- | :--- | :--- |
| [`Papers.arxiv_1309_6914`](Papers/arxiv_1309_6914/) | Root entry point re-exporting all 19 modules | Full paper (`arXiv:1309.6914v1`) |
| [`TraceWire`](Papers/arxiv_1309_6914/TraceWire.lean) | `traceIter`, `TracePath`, `traceEquiv`, `inPureCycle`, `cycleMin`, `traceLoops`, `traceEquiv_congr`, `traceLoops_congr` | Definition 2.1, Definition 2.2 wire tracing & loop counts |
| [`NestedTrace`](Papers/arxiv_1309_6914/NestedTrace.lean) | `assocTraceEquiv`, `combineTraceMap`, `traceEquiv_add`, `traceLoops_add` | Nested boundary-gluing coherence |
| [`PortNet`](Papers/arxiv_1309_6914/PortNet.lean) | `NodeKind`, `Mol`, `MolIso`, `emptyMol`, `idWire`, `permMol`, `idMol`, `loopMol`, `appNode`, `fanOutNode`, `fanInNode`, `absNode`, `terminalNode`, `atomNode` | Definition 2.1, `ess_101.jpg`, `convention_1.jpg`, `ess_2.jpg` |
| [`PortNetTensor`](Papers/arxiv_1309_6914/PortNetTensor.lean) | `relabelMol`, `tensor`, `tensor_congr`, `tensor_assoc`, `tensor_emptyMol_right`, `tensor_garb_comm`, `tensor_garb_assoc` | Definition 2.1, Definition 2.2 monoidal juxtaposition & `GARB` |
| [`PortNetComp`](Papers/arxiv_1309_6914/PortNetComp.lean) | `trace`, `comp`, `trace_add`, `trace_comm`, `trace_tensor_left`, `trace_tensor_right`, `comp_congr` | Definition 2.1, Definition 2.2 feedback & composition |
| [`PortNetPlug`](Papers/arxiv_1309_6914/PortNetPlug.lean) | `plug`, `plug_id`, `plug_plug`, `EmbedsCore`, `ReachesRoot`, `backRootPort`, `embedsCore_backRootPort_eq` | Definition 2.2, Theorem 4.2 context plugging & core embedding |
| [`PortNetAlgebra`](Papers/arxiv_1309_6914/PortNetAlgebra.lean) | `comp_id_left`, `comp_id_right`, `comp_assoc`, `swapMiddleFour`, `tensor_comp`, `comp_garb_left`, `comp_garb_right` | Definition 2.1, Definition 2.2 categorical & interchange laws |
| [`TracedMonoidal`](Papers/arxiv_1309_6914/TracedMonoidal.lean) | `trace_eq_inl`, `trace_eq_step`, `comp_wire_left`, `comp_wire_right`, `trace_dinatural`, `trace_comp_left`, `trace_comp_right` | Traced monoidal dinaturality & wiring calculus |
| [`Moves`](Papers/arxiv_1309_6914/Moves.lean) | `BaseRule`, `Polarity`, `Enzyme`, `EnzymeStep`, `ForwardMove`, `ForwardReduces`, `ForwardGarbStep`, `ForwardGarbReduces`, `IsMultiplier`, `IsCoMultiplier`, `IsPropagator` | Definition 2.2, `ess_102.jpg`, `ess_3.jpg`, `convention_2..6.jpg`, `zip_split_4..5.jpg`, `bckw_8.jpg` |
| [`MovesInvariants`](Papers/arxiv_1309_6914/MovesInvariants.lean) | `Mol.IsInertCore`, `IsCoreDisjointLHS`, `embedsCore_of_forwardMove`, `embedsCore_of_forwardGarbReduces`, `not_joinable_of_inertCore_backRootPort_ne`, `cospan_forwardGarbReduces`, `eqvGen_allMoves_garb_collapses` | Definition 2.2, Theorem 4.2 polarity & non-collapse |
| [`Disentangle`](Papers/arxiv_1309_6914/Disentangle.lean) | `disentangleLHS`, `disentangleRHS`, `forwardReduces_disentangle`, `CoAssocReduces`, `coAssoc_cannot_disentangle`, `dupApp`, `dupApp_isPropagator`, `IsPropagator.fanOutTree` | `bckw_5.jpg`, `bckw_7.jpg`, `bckw_8.jpg` |
| [`ZipperRedex`](Papers/arxiv_1309_6914/ZipperRedex.lean) | `EnzymeReduces`, `molTensorList`, `IsBetaRedexAt`, `HasBetaRedex`, `UniqueBetaRedex`, `Mol.IsBetaInert`, `hasBetaRedex_of_enzymeStep_betaPlus`, `uniqueBetaRedex_comp_inert_ends` | Section 3 redex site characterization |
| [`ZippersAndLocks`](Papers/arxiv_1309_6914/ZippersAndLocks.lean) | `betaZipper`, `phiZipper`, `mixedZipper`, `betaZipper_reduces`, `betaZipper_uniqueBetaRedex`, `lockedBetaZipper`, `lockedArrow`, `lockedArrow_no_betaOnly`, `lockedArrow_no_phiOnly` | Section 3, `zip_list_1.jpg`–`zip_list_401.jpg` |
| [`SetsAndMultipliers`](Papers/arxiv_1309_6914/SetsAndMultipliers.lean) | `betaSet`, `phiSet`, `mixedSet`, `pairSwitch`, `pairSwitch_beta_reduces`, `pairSwitch_phi_reduces`, `zipBetaLayer_isPropagator`, `betaZipper_isMultiplier` | Section 3, `zip_list_2..5.jpg`, `zip_split_1..5.jpg` |
| [`DistPropagators`](Papers/arxiv_1309_6914/DistPropagators.lean) | `appMol`, `beta_abs_trace`, `beta_abs_trace_zero`, `absLadder`, `IsDistPropagator`, `appNode_isDistPropagator`, `absTerm_isPropagator`, `trace_absLadder_isMultiplier`, `IsMultiplier.appMol` | Section 4, `ad.jpg`, `ad_1.jpg`, `bckw_3.jpg`, `bckw_6.jpg` |
| [`Combinators`](Papers/arxiv_1309_6914/Combinators.lean) | `bMol`, `cMol`, `wPrimeMol`, `kMol`, `iMol`, `wMol`, `trueMol`, `falseMol`, `ifThenElseMol`, `bMol_isMultiplier`, `cMol_isMultiplier`, `kMol_isMultiplier`, `kMol_not_joinable_falseMol`, `kMol_not_joinable_bMol` | Section 4 (Definition 4.1, `bckw_2.jpg`, `bckw_3.jpg`, `bckw_6.jpg`, `bckw_1111.jpg`) |
| [`BCKWReductions`](Papers/arxiv_1309_6914/BCKWReductions.lean) | `wPrimeMol_isMultiplier`, `wMol_isMultiplier`, `ifThenElseMol_isMultiplier`, `bMol_forwardReduces`, `cMol_forwardReduces`, `wPrimeMol_forwardReduces`, `kMol_forwardGarbReduces`, `wMol_forwardGarbReduces`, `ifThenElse_true_forwardReduces`, `ifThenElse_false_forwardReduces` | Section 4 (Theorem 4.2, `bckw_4.jpg`, `bckw_112.jpg`, `bck_113.jpg`) |
| [`Conditionals`](Papers/arxiv_1309_6914/Conditionals.lean) | `IsRootAbs`, `RootNotAbs`, `ifThenElse_apply_uniqueBetaRedex`, `ifThenElse_true_uniqueBetaRedex`, `ifThenElse_false_uniqueBetaRedex`, `true_apply_uniqueBetaRedex`, `false_apply_uniqueBetaRedex`, `ifThenElse_true_step1_not_uniqueBetaRedex` | Section 4 (`bckw_112.jpg`, `bck_113.jpg`) |
| [`Universality`](Papers/arxiv_1309_6914/Universality.lean) | `IsSyntacticCombinator`, `IsCombinatorMol`, `not_isMultiplier_atomNode`, `globalFanOut_eliminated_of_isMultiplier`, `globalFanOut_cospan_of_isCombinatorMol`, `ofBCKWTerm`, `forwardGarbReduces_of_bckwReduces`, `bckwQuotAlgebra`, `ccm_bckw_universality`, `wPrime_ne_wComb_bckwAlgebra` | Section 4 (Definition 4.1, Theorem 4.2, `global_fanout.jpg`, `bckw_2.jpg`) |

## Formalization Notes

Four statement discrepancies and formalization notes discovered while formalizing Marius Buliga,
*"Chemical concrete machine"* (`arXiv:1309.6914v1`,
`concrete_machine.tex` and referenced diagrams), in Lean 4 under
standard Lean axioms are documented below with compiling counterexamples and references:

1. `DISENTANGLE` (`bckw_5.jpg`) requires one `CO-COMM` (`χ±`) move alongside four `CO-ASSOC`
   (`α±`) moves (`coAssoc_cannot_disentangle`, `forwardReduces_disentangle` in `Disentangle.lean`).
2. Row 3 of `bckw_2.jpg` (`bckw_4.jpg`) represents `W' f x = f (x x)` (`wPrimeMol`) rather than
   Curry's `W f x = f x x` (`wMol`), separated both dynamically and algebraically in
   `Universality.lean`, while Curry's `W` is combinatorially recovered in `{B, C, K, W'}` via
   `BCKWAlgebra.selfAppToWComb`.
3. The pair-switch prose slip (`concrete_machine.tex:553`) is disambiguated against `zip_list_5.jpg`
   (`pairSwitch_beta_reduces` and `pairSwitch_phi_reduces` in `SetsAndMultipliers.lean`).
4. While every explicitly drawn diagram state in `bckw_112.jpg` and `bck_113.jpg` has at most one
   `β⁺` redex for `β`-inert payloads `A, B`, the first `β⁺` step inside `3 β⁺` of
   `IFTHENELSE TRUE A B` (`ifThenElse_true_step1_not_uniqueBetaRedex` in `Conditionals.lean`) passes
   through an intermediate molecule with two simultaneous `β⁺` sites.

---

### 1. Derivation of `DISENTANGLE` Requires `CO-COMM` Alongside `CO-ASSOC` (`concrete_machine.tex:680–688`, `bckw_5.jpg`)

- **Compiled source statement**: In Section 4 (`concrete_machine.tex:688`), immediately after
  introducing the `DISENTANGLE` reaction (`bckw_5.jpg`), the paper states that it *"can clearly be
  done by a succession of CO-ASSOC moves (reactions)"* (though later lines `706–716` remark on
  controlling `CO-ASSOC` ordering and alternatively introducing a dedicated move or `bckw_7.jpg`).
- **Mathematical finding**: Tracing backward along `M.wire.symm` through `.fanOut` nodes assigns to
  each reachable port a unique root-to-output binary branch word (`RootFanOutCode` in
  `Papers/arxiv-1309.6914/Disentangle.lean`). Both orientations of `CO-ASSOC` (`α⁺` and `α⁻`)
  preserve the strict lexicographic order of `RootFanOutCode` branch words across external outputs
  inside any arbitrary (possibly cyclic) context `C`, whereas `disentangleLHS` reverses external
  outputs `1` and `2` (`[true, false]` vs. `[false, true]`) relative to `disentangleRHS`.
- **Lean formalization & counterexample**:
  - `Papers.arxiv_1309_6914.coAssoc_cannot_disentangle` (`Disentangle.lean`): proves that no
    sequence of `MolIso` rewrites and `CO-ASSOC` (`α±`) moves (`CoAssocReduces`) can rewrite
    `disentangleLHS` into `disentangleRHS`.
  - `Papers.arxiv_1309_6914.forwardReduces_disentangle` and
    `Papers.arxiv_1309_6914.forwardReduces_disentangle_symm` (`Disentangle.lean`): derive both
    directions of `DISENTANGLE` (`bckw_5.jpg`) via **four** `CO-ASSOC` moves (`α±`) and **one**
    `CO-COMM` move (`χ⁺` / `χ⁻`).

---

### 2. Diagram `W'` vs. Curry's `W` Combinator (`bckw_2.jpg` row 3, `bckw_4.jpg`, `concrete_machine.tex:590–596, 672–676`)

- **Compiled source statement**: Section 4 (`concrete_machine.tex:590–596`) introduces Curry's
  `{B, C, K, W}` system (where `W f x = f x x`) and depicts four combinator graphs labeled
  `B, C, W, K` in `bckw_2.jpg`, followed by a multiplier proof for the third row in `bckw_4.jpg`.
- **Mathematical finding**: The graph drawn in row 3 of `bckw_2.jpg` (wiring the bound variable `x`
  through a `fanOut` directly into an `app` gate before applying `f`) realizes the self-application
  combinator `W' f x = f (x x)` (`wPrimeMol`) rather than Curry's duplicator `W f x = f x x`.
- **Lean formalization & counterexample**:
  - Dynamical separation (`Universality.lean`): on `K = kMol` and `I_abs = trace 1 absNode`,
    `wPrimeMol_eval_k_i_forwardReduces` reduces `W' K I_abs` forward to `falseMol` (`3` nodes),
    whereas `wMol_eval_k_i_forwardGarbReduces` reduces `W K I_abs` (via `ForwardGarbReduces`) to
    `trace 1 absNode` (`1` node), and `falseMol_not_joinable_trace_absNode` proves the two
    normal forms are non-joinable under `ForwardGarbReduces`.
  - Algebraic separation (`Universality.lean`): `wPrime_ne_wComb_bckwAlgebra` proves that in any
    nontrivial `BCKWAlgebra A`, no element `w'` satisfying `∀ f x, w' * f * x = f * (x * x)` can
    equal `BCKWAlgebra.wComb`.
  - Combinatory recovery (`Combinators.lean`, `BCKWReductions.lean`, `Universality.lean`, and
    `PaperLib.Computability.TypeTheory.BCKWAlgebra`): Curry's `W` is combinatorially definable
    from `{B, C, K, W'}` via `W = B (C B (C C)) (B W' (C (C K K)))`
    (`BCKWAlgebra.selfAppToWComb`, `wMol`), `wMol_isMultiplier` and `wMol_forwardGarbReduces` prove
    `wMol` is a multiplier satisfying `W f x ↠ (f x) x`, and `ccm_bckw_universality` establishes
    full simulation of Curry's `{B, C, K, W}` system.

---

### 3. Pair-Switch Output Pairing Prose Slip (`concrete_machine.tex:553`, `zip_list_5.jpg`)

- **Compiled source statement**: In Section 3 (`concrete_machine.tex:553`), discussing the
  pair-switch octagon (`zip_list_5.jpg`), the text reads *"to couple $A$ with $D$ and $C$ with $D$,
  or to couple $A$ with $B$ and $C$ with $D$."*
- **Mathematical finding**: As drawn on the bottom-left branch (`β⁺`) of `zip_list_5.jpg`, the
  resulting φ-pairs are `(C, B)_φ` and `(A, D)_φ` (not two pairs sharing `D`), while the
  bottom-right branch (`φ⁺`) produces the β-pairs `(A, B)_β` and `(C, D)_β`.
- **Lean formalization**: `Papers.arxiv_1309_6914.pairSwitch_beta_reduces` and
  `Papers.arxiv_1309_6914.pairSwitch_phi_reduces` (`SetsAndMultipliers.lean`) verify the exact
  pairings drawn in `zip_list_5.jpg`.

---

### 4. Formalization Note: Intermediate `β⁺` Sites Inside `IFTHENELSE TRUE A B` (`concrete_machine.tex:743`, `bckw_112.jpg`, `bck_113.jpg`)

- **Compiled source observation**: Section 4 (`concrete_machine.tex:743`) remarks of `bckw_112.jpg`
  that *"at every step there is only one reaction site available to the enzyme $\beta^+$."*
- **Mathematical finding**: Every explicitly drawn state in `bckw_112.jpg` and `bck_113.jpg`
  (Row 2, Row 3, the midpoint of `2 β⁺`, and Row 4) indeed has at most one `β⁺` redex whenever
  `A, B : Mol α 0 1` are `β`-inert (`ifThenElse_true_uniqueBetaRedex`,
  `ifThenElse_false_uniqueBetaRedex`, `true_apply_uniqueBetaRedex`,
  `false_apply_uniqueBetaRedex`, `k_partial_apply_uniqueBetaRedex`,
  `false_partial_apply_uniqueBetaRedex`, `tensor_comp_terminal_not_hasBetaRedex` in
  `Conditionals.lean`). However, expanding the three-step macro-arrow `3 β⁺` into single
  `EnzymeStep .betaPlus` moves reveals that immediately after the first `β⁺` step substitutes `TRUE`
  into `IFTHENELSE`, the intermediate molecule `S₁` contains **two** distinct simultaneous `β⁺`
  redexes (`ifThenElse_true_step1_not_uniqueBetaRedex` in `Conditionals.lean`): one between `TRUE`'s
  outer abstraction and the second application node, and one between the remaining outer abstraction
  and `A`'s application node.

## Verification

Verified under Lean `v4.36.0` (`module` system) on a clean build of `Papers.arxiv_1309_6914`
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with `module-system`,
`axioms --module`, source-option, and static hygiene checks passing with zero errors or warnings.
