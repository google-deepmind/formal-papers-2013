# On the Mailbox Problem (`arXiv:1307.5619`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Uri Abraham and Gal Amram, *"On the
Mailbox Problem"* (`arXiv:1307.5619`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the Mailbox Problem*
- **Author(s)**: Uri Abraham, Gal Amram
- **Copyright**: Copyright © 2013 Uri Abraham, Gal Amram (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1307.5619 (`arXiv:1307.5619v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper introduces the *mailbox problem* for two asynchronous processes (a **postman** executing
`deliver(letter)` and a **homeowner** executing `check()` and `remove()`), gives a wait-free
algorithm using a `6`-valued postman flag (`T_P ∈ {0, 1}`, `F_P ∈ {0, 1, 2}`) and a `4`-valued
homeowner flag (`T_H ∈ {0, 1}`, `F_H ∈ {false, true}`) together with two unbounded counters
(`D_num`, `R_num`) never accessed by `check()`, and proves full linearizability to the linear
mailbox specification (Figure `FL`, items 1–4) as well as unconditional FIFO queue non-emptiness.

All declarations live in `namespace Papers.arxiv_1307_5619` and reuse upstream `Cslib`
(`Cslib.LTS`, `Cslib.LTS.Execution`, `Cslib.LTS.OmegaExecution`, `Cslib.ωSequence`,
`Relation.IsIntervalOrder`, `Relation.Acyclic`, `Relation.predecessors`) and `Mathlib`
(`extend_partialOrder`, `WithBot`, `Set.ncard`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_1307_5619.Specification` | Figure `FL` linear mailbox specification, Russell–Wiener interval orders, order-type `≤ ω` enumeration, Section 4 `TarskianExecution` (`PL` 1–9), and converse remark. |
| `Papers.arxiv_1307_5619.Linearization` | Section 3 Part 2: relations `◁` and `<*`, Lemmas `L1`, `L3`, `L4`, `L5`, and Main Theorem (Figure `FL` items 1–3 + `enq(D_i) < deq(R_i)`). |
| `Papers.arxiv_1307_5619.Algorithm` | Concrete 6/4 algorithm as `Cslib.LTS`, flag cardinalities (`6` and `4`), `check` access restrictions, bounded wait-freedom (`6`, `≤ 4`, `6` steps), and unified finite/infinite `MailboxRun`. |
| `Papers.arxiv_1307_5619.Registers` | Step counting (`countBefore`), serial-register last-write `ω` (`lastIdxBefore`), single-step state transitions, and serial characterizations of all 6 shared registers. |
| `Papers.arxiv_1307_5619.RunStructure` | Operation tuples (`DeliverTuple`, `LongCheckTuple`, `RemoveTuple`), action ownership `[a]`, `RunOp`, homeowner protocol Eq. `(FF)`, and FIFO queue correspondence. |
| `Papers.arxiv_1307_5619.ExtendedRun` | Extended domains (`I_p`, `I_h`), register owner maps `[ω(r)]`, `dn`/`rn` counter alignment, colors/positivity, `α`, `pre_rem` (`HN1`), and `ρ` (`HN2`). |
| `Papers.arxiv_1307_5619.Correctness` | Section 3 Part 1 (Lemmas `RR`, `lemm1`, `Q`, `P`; Propositions `NP`, `P11`, `P1`, `P2`, `P3` + `Claim`), `toTarskianExecution`, queue non-emptiness, and end-to-end linearizability. |
| `Papers.arxiv_1307_5619.Counterexample` | Figure `FIG` counterexample (`tp ≠ th` alone fails linearizability) and concrete non-degenerate concurrent non-vacuity witnesses for `MailboxRun ℕ` and `TarskianExecution`. |

## Main Results & Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1307_5619` |
| :--- | :--- |
| Figure `FL` (Linear mailbox spec, items 1–4, `main.tex:397–419`) | `SatisfiesCoreLinearMailbox`, `SatisfiesLinearMailbox`, `exists_equiv_nat_of_infinite`, `exists_equiv_fin_of_finite` |
| Section 1–2, Figure `table`, Figure `fig:alg84` (`main.tex:535–680`) | `PostmanFlag`, `card_postmanFlag`, `HomeownerFlag`, `card_homeownerFlag`, `mailboxLTS`, `checkStep_preserves_shared_and_persistent`, `check_independent_of_unbounded_and_local`, `deliver_waitFree`, `check_waitFree`, `remove_waitFree` |
| Figure `FIG` buggy-check counterexample (`main.tex:696–787`) | `buggyMailboxLTS`, `figBuggyExecution`, `fig_buggy_c3_positive`, `fig_counterexample_not_linearizable`, `fig_correct_c3_negative` |
| Section 3 extended run & serial registers (`main.tex:794–868`) | `MailboxRun`, `MailboxRun.RunOp`, `MailboxRun.opLt`, `MailboxRun.isIntervalOrder_opLt`, `MailboxRun.not_opLt_finite`, `MailboxRun.ExtDeliver`, `MailboxRun.ExtRemove`, `serial_register_val` |
| Lemma `RR` (`main.tex:869–872`) | `MailboxRun.lemma_RR` |
| Definition `HN1` (`pre_rem`, `main.tex:880–886`) | `MailboxRun.preRem`, `MailboxRun.preRem_spec`, `MailboxRun.isShortCheck_iff_preRem_isPos` |
| Definition `HN2` (`ρ`, `main.tex:894–899`) | `MailboxRun.rhoExt`, `MailboxRun.rho` |
| Proposition `NP` (`main.tex:902–905`) | `MailboxRun.prop_NP` |
| Lemma `lemm1` (`main.tex:907–910`) | `MailboxRun.lemma_lemm1` |
| Eq. `(RN)` & `dn`/`rn` definitions (`main.tex:924–945`) | `MailboxRun.opDn`, `MailboxRun.opRn`, `MailboxRun.regDn_at_w1_eq_opDn`, `MailboxRun.regRn_at_w1_eq_opRn`, `MailboxRun.opRn_eq_card` |
| Lemma `Q` (`main.tex:966–971`) | `MailboxRun.lemma_Q` |
| Lemma `P` (`main.tex:976–980`) | `MailboxRun.lemma_P` |
| Proposition `P11` (`main.tex:995–1003`) | `MailboxRun.prop_P11` |
| Propositions `P1`, `P2` (`\ignore`d in `main.tex:1029–1044`) | `MailboxRun.prop_P1`, `MailboxRun.prop_P2` |
| Proposition `P3` & inner `Claim` (`main.tex:1045–1101`) | `MailboxRun.prop_P3_claim`, `MailboxRun.prop_P3` |
| Relations `◁` and `<*` (`main.tex:1106–1113`) | `tri`, `ltStar` |
| Lemma `L1` (`main.tex:1122–1125`) | `not_lt_of_tri` |
| Lemma `L3` (`main.tex:1141–1144`) | `lt_of_tri_check_deliver_check` |
| Lemma `L4` (`main.tex:1150–1154`) | `not_tri_deliver_check_deliver` |
| Lemma `L5` (`main.tex:1159–1163`) | `no_cycle_ltStar`, `acyclic_ltStar`, `exists_linear_extension_ltStar` |
| Main Theorem (`main.tex:1177–1233`) | `linear_extension_satisfies_core_spec`, `exists_matching_deliver_begin_lt`, `MailboxRun.mailbox_ltStar_linearization_satisfies_spec`, `MailboxRun.mailbox_linearizable`, `MailboxRun.finite_execution_linearizable`, `MailboxRun.omega_execution_linearizable` |
| Queue non-emptiness (`main.tex:663, 838`) | `MailboxRun.mailbox_queue_nonempty_at_dequeue`, `MailboxRun.remove_letter_eq_deliver_letter` |
| Section 4 Tarskian `PL` 1–9 & converse (`main.tex:1296–1371`) | `TarskianExecution`, `MailboxRun.toTarskianExecution`, `exists_rho_of_linearization` |
| Non-degenerate concurrent witness | `witnessRun`, `witnessTarskian`, `witnessRun_nondegenerate` |

## Modeling Conventions

- **Unified finite and infinite runs**: `MailboxRun Letter` parameterizes the run length by
  `len : ℕ∞`, uniformly covering quiescent finite executions (`MailboxRun.ofFiniteExecution`) and
  fair infinite executions (`MailboxRun.ofOmegaExecution`). Accordingly, axiom `PL` 6a is stated in
  the finite-run-compatible form `pos_check_next_remove` (between any positive `check` `C'` and any
  later `check` `C`, there is a `remove` `R`), which is strictly implied by the paper's infinite-run
  formulation and suffices for all proofs in Sections 3 and 4.
- **Unconditional dequeue transition**: `mailboxStep` enables `.hRemDeq` via `List.tail` without
  assuming queue non-emptiness in the operational semantics; non-emptiness at every `remove`
  (`MailboxRun.mailbox_queue_nonempty_at_dequeue`) is then proved non-circularly from the
  linearizability theorem (`enq(D_i) < deq(R_i)`).
- **Source notation details**: All compiled mathematical results in `arXiv:1307.5619` hold as
  intended. In formalizing the definitions, `ExtRemove.initH` represents the initial homeowner
  event `I_h` (referred to as `I_p` in two prose lines at `main.tex:952, 962`), `TarskianExecution.not_lt_finite`
  uses the intended variable `A` in `PL` 1(b) (`main.tex:1325` prints `X < Y` for `A < Y`), and
  Eq. `(D2)` (`main.tex:1204`) uses the inclusive delivery index `delivOrderIdx` on `deliver`
  operations alongside the strict `delNum` on `check` operations in Figure `FL` item 3. Propositions
  `P1` and `P2` (wrapped in `\ignore{...}` at `main.tex:1029–1044`) are also true and included.
