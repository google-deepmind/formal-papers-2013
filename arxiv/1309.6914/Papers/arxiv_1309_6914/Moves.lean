module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.Rewriting
public import Papers.arxiv_1309_6914.PortNetAlgebra

/-!
# Enzymes, Local Reaction Moves, and Multipliers of the Chemical Concrete Machine

This module formalizes Definition 2.2 (`convention_2.jpg`–`convention_6.jpg`,
`ess_102.jpg`, `ess_3.jpg`) and the multiplier / co-multiplier / propagator interfaces of Sections
3–4 (`zip_split_4.jpg`, `zip_split_5.jpg`, `bckw_8.jpg`) of Marius Buliga, *Chemical concrete
machine* (`arXiv:1309.6914v1`), under standard Lean axioms:

1. **Enzymes and local reaction patterns (`BaseRule`, `Polarity`, `Enzyme`, `EnzymeStep`)**:
   All 12 local reaction schemas (`β`, `φ`, `χ`, `α`, `δ₁`, `δ₂`, `π₁..π₅`, `loopElim`) in
   both `+` (left-to-right) and `-` (right-to-left) polarities, applied at arbitrary molecular
   reaction sites via `plug`.
2. **Directed CCM rewriting and `GARB` management (`ForwardMove`, `ForwardReduces`,
   `ForwardGarbStep`, `ForwardGarbReduces`)**:
   Unidirectional forward computation (`+` enzymes together with local `FAN-OUT` structural moves
   `χ±`, `α±`) and disconnected `0 → 0` garbage shedding, with full monoidal and contextual
   congruences (`relabelMol`, `tensor`, `trace`, `comp`, `plug`).
3. **Multipliers, co-multipliers, and propagators (`IsMultiplier`, `IsCoMultiplier`,
   `IsPropagator`)**:
   Self-multiplication across `fanOutNode` (`zip_split_5.jpg`), co-multiplication across `fanInNode`
   (including `terminalNode_isCoMultiplier`, `zip_split_4.jpg`), and propagation across `fanOutNode`
   (`bckw_8.jpg`).

Non-collapse core-embedding invariants and bidirectional collapse modulo `GARB` are proved in
`MovesInvariants.lean`.

## Main declarations

- `Papers.«arxiv-1309.6914».BaseRule`, `Papers.«arxiv-1309.6914».Polarity`,
  `Papers.«arxiv-1309.6914».Enzyme`, `Papers.«arxiv-1309.6914».EnzymeStep`:
  enzyme catalog and reaction-site rewriting (Definition 2.2).
- `Papers.«arxiv-1309.6914».ForwardMove`, `Papers.«arxiv-1309.6914».ForwardReduces`,
  `Papers.«arxiv-1309.6914».ForwardGarbStep`, `Papers.«arxiv-1309.6914».ForwardGarbReduces`:
  directed CCM reduction relations with and without `GARB` shedding.
- `Papers.«arxiv-1309.6914».IsMultiplier`, `Papers.«arxiv-1309.6914».IsCoMultiplier`,
  `Papers.«arxiv-1309.6914».IsPropagator`,
  `Papers.«arxiv-1309.6914».terminalNode_isCoMultiplier`,
  `Papers.«arxiv-1309.6914».idWire_isPropagator`:
  self-multiplication, co-multiplication, and propagation predicates (`zip_split_4.jpg`,
  `zip_split_5.jpg`, `bckw_8.jpg`).

## Source correspondence

- `concrete_machine.tex` (Definition 2.2, `ess_102.jpg`,
  `ess_3.jpg`, `convention_2.jpg`–`convention_6.jpg`, `zip_split_4.jpg`, `zip_split_5.jpg`,
  `bckw_8.jpg`): enzymes, reaction sites, local moves, `GARB`, multipliers, co-multipliers, and
  propagators (`arXiv:1309.6914v1`).
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section LocalReactionPatterns

/-- Left-hand side of the graphic beta move (`β⁺`, `convention_2.jpg` left):
`absNode` (`in 0 = body`, `out 0 = main`, `out 1 = var`) has its `main` output wired to `appNode`'s
`fun` input (`in 0`), with boundary inputs `(0 = body, 1 = arg)` and boundary outputs
`(0 = app.out, 1 = abs.var)`. -/
@[expose] def betaLHS {α : Type u} : Mol α 2 2 :=
  comp (relabelMol (Equiv.refl (Fin 2)) (relabelRight 1 (finAddCommEquiv 1 1))
    (tensor absNode idWire)) (tensor appNode idWire)

/-- Right-hand side of the graphic beta move (`β⁺`, `convention_2.jpg` left):
`body` (`0`) connects to `app.out` (`0`) and `arg` (`1`) connects to `abs.var` (`1`). -/
@[expose] def betaRHS {α : Type u} : Mol α 2 2 :=
  idMol 2

/-- Left-hand side of the `FAN-IN` move (`φ⁺`, `convention_2.jpg` right):
`fanInNode` (`2 → 1`) composed with `fanOutNode` (`1 → 2`). -/
@[expose] def phiLHS {α : Type u} : Mol α 2 2 :=
  comp fanInNode fanOutNode

/-- Right-hand side of the `FAN-IN` move (`φ⁺`, `convention_2.jpg` right):
crossed arrows `0 ↦ 1` and `1 ↦ 0` (`swapMol`), matching `convention_2.jpg`. -/
@[expose] def phiRHS {α : Type u} : Mol α 2 2 :=
  swapMol

/-- Left-hand side of the local `CO-COMM` move (`χ⁺`, `convention_3.jpg` top):
`fanOutNode` followed by wire crossing `swapMol`. -/
@[expose] def coCommLHS {α : Type u} : Mol α 1 2 :=
  comp fanOutNode swapMol

/-- Right-hand side of the local `CO-COMM` move (`χ⁺`, `convention_3.jpg` top). -/
@[expose] def coCommRHS {α : Type u} : Mol α 1 2 :=
  fanOutNode

/-- Left-hand side of the local `CO-ASSOC` move (`α⁺`, `convention_3.jpg` bottom):
left-associated binary `fanOut` tree `((0, 1), 2)`. -/
@[expose] def coAssocLHS {α : Type u} : Mol α 1 3 :=
  comp fanOutNode (tensor fanOutNode idWire)

/-- Right-hand side of the local `CO-ASSOC` move (`α⁺`, `convention_3.jpg` bottom):
right-associated binary `fanOut` tree `(0, (1, 2))`. -/
@[expose] def coAssocRHS {α : Type u} : Mol α 1 3 :=
  comp fanOutNode (tensor idWire fanOutNode)

/-- Left-hand side of the application `DIST` move (`δ₁⁺`, `convention_6.jpg` top):
`appNode` (`2 → 1`) followed by `fanOutNode` (`1 → 2`). -/
@[expose] def distAppLHS {α : Type u} : Mol α 2 2 :=
  comp appNode fanOutNode

/-- Right-hand side of the application `DIST` move (`δ₁⁺`, `convention_6.jpg` top):
both inputs duplicate via `fanOutNode`, exchange middle wires, and feed two `appNode` gates. -/
@[expose] def distAppRHS {α : Type u} : Mol α 2 2 :=
  comp (tensor fanOutNode fanOutNode) (comp swapMiddleFour (tensor appNode appNode))

/-- Left-hand side of the abstraction `DIST` move (`δ₂⁺`, `convention_6.jpg` bottom):
`absNode`'s main output (`out 0`) feeds `fanOutNode` (`0, 1`), while bound-variable output (`out 1`)
exits at boundary output `2`. -/
@[expose] def distAbsLHS {α : Type u} : Mol α 1 3 :=
  comp absNode (tensor fanOutNode idWire)

/-- Right-hand side of the abstraction `DIST` move (`δ₂⁺`, `convention_6.jpg` bottom):
the body wire (`in 0`) duplicates via `fanOutNode` into two `absNode` gates whose main outputs exit
at `0, 1` and whose bound-variable outputs merge in planar CCW order `(bot, top)` through
`comp swapMol fanInNode` at `2`. -/
@[expose] def distAbsRHS {α : Type u} : Mol α 1 3 :=
  comp fanOutNode
    (comp (tensor absNode absNode)
      (comp swapMiddleFour (tensor (idMol 2) (comp swapMol fanInNode))))

/-- Left-hand side of application `LOCAL PRUNING` (`π₁⁺`, `convention_4.jpg` row 4). -/
@[expose] def pruneAppLHS {α : Type u} : Mol α 2 0 :=
  comp appNode terminalNode

/-- Right-hand side of application `LOCAL PRUNING` (`π₁⁺`, `convention_4.jpg` row 4). -/
@[expose] def pruneAppRHS {α : Type u} : Mol α 2 0 :=
  tensor terminalNode terminalNode

/-- Left-hand side of `fanIn` `LOCAL PRUNING` (`π₂⁺`, `convention_4.jpg` row 3). -/
@[expose] def pruneFanInLHS {α : Type u} : Mol α 2 0 :=
  comp fanInNode terminalNode

/-- Right-hand side of `fanIn` `LOCAL PRUNING` (`π₂⁺`, `convention_4.jpg` row 3). -/
@[expose] def pruneFanInRHS {α : Type u} : Mol α 2 0 :=
  tensor terminalNode terminalNode

/-- Left-hand side of left-branch `fanOut` `LOCAL PRUNING` (`π₃⁺`, symmetric variant of
`convention_4.jpg` row 1 via `χ`). -/
@[expose] def pruneFanOutLeftLHS {α : Type u} : Mol α 1 1 :=
  comp fanOutNode (tensor terminalNode idWire)

/-- Right-hand side of left-branch `fanOut` `LOCAL PRUNING` (`π₃⁺`). -/
@[expose] def pruneFanOutLeftRHS {α : Type u} : Mol α 1 1 :=
  idWire

/-- Left-hand side of right-branch `fanOut` `LOCAL PRUNING` (`π₄⁺`, `convention_4.jpg` row 1). -/
@[expose] def pruneFanOutRightLHS {α : Type u} : Mol α 1 1 :=
  comp fanOutNode (tensor idWire terminalNode)

/-- Right-hand side of right-branch `fanOut` `LOCAL PRUNING` (`π₄⁺`, `convention_4.jpg` row 1). -/
@[expose] def pruneFanOutRightRHS {α : Type u} : Mol α 1 1 :=
  idWire

/-- Left-hand side of `abs` `LOCAL PRUNING` (`π₅⁺`, `convention_4.jpg` row 2). -/
@[expose] def pruneAbsLHS {α : Type u} : Mol α 1 0 :=
  comp absNode (tensor terminalNode terminalNode)

/-- Right-hand side of `abs` `LOCAL PRUNING` (`π₅⁺`, `convention_4.jpg` row 2). -/
@[expose] def pruneAbsRHS {α : Type u} : Mol α 1 0 :=
  terminalNode

/-- Underlying reaction schema of Definition 2.2. -/
inductive BaseRule : Type
  | beta
  | phi
  | coComm
  | coAssoc
  | distApp
  | distAbs
  | pruneApp
  | pruneFanIn
  | pruneFanOutLeft
  | pruneFanOutRight
  | pruneAbs
  | loopElim
  deriving DecidableEq, Repr

/-- Enzyme polarity (`+` left-to-right vs. `-` right-to-left, `ess_102.jpg`). -/
inductive Polarity : Type
  | plus
  | minus
  deriving DecidableEq, Repr

/-- Reverses enzyme polarity (`+` ↔ `-`). -/
@[expose] def Polarity.flip : Polarity → Polarity
  | .plus => .minus
  | .minus => .plus

/-- An enzyme of the Chemical Concrete Machine (`ess_102.jpg`, Definition 2.2), consisting of a
local reaction rule and a `+` or `-` polarity. -/
structure Enzyme : Type where
  /-- Underlying local reaction rule. -/
  rule : BaseRule
  /-- Reaction direction (`+` = left-to-right, `-` = right-to-left). -/
  pol : Polarity
  deriving DecidableEq, Repr

namespace BaseRule

/-- Incoming boundary arity of a base reaction schema. -/
@[expose] def inPorts : BaseRule → ℕ
  | .beta => 2
  | .phi => 2
  | .coComm => 1
  | .coAssoc => 1
  | .distApp => 2
  | .distAbs => 1
  | .pruneApp => 2
  | .pruneFanIn => 2
  | .pruneFanOutLeft => 1
  | .pruneFanOutRight => 1
  | .pruneAbs => 1
  | .loopElim => 0

/-- Outgoing boundary arity of a base reaction schema. -/
@[expose] def outPorts : BaseRule → ℕ
  | .beta => 2
  | .phi => 2
  | .coComm => 2
  | .coAssoc => 3
  | .distApp => 2
  | .distAbs => 3
  | .pruneApp => 0
  | .pruneFanIn => 0
  | .pruneFanOutLeft => 1
  | .pruneFanOutRight => 1
  | .pruneAbs => 0
  | .loopElim => 0

/-- Left-hand reaction pattern of a base rule. -/
@[expose] def lhs {α : Type u} : (r : BaseRule) → Mol α r.inPorts r.outPorts
  | .beta => betaLHS
  | .phi => phiLHS
  | .coComm => coCommLHS
  | .coAssoc => coAssocLHS
  | .distApp => distAppLHS
  | .distAbs => distAbsLHS
  | .pruneApp => pruneAppLHS
  | .pruneFanIn => pruneFanInLHS
  | .pruneFanOutLeft => pruneFanOutLeftLHS
  | .pruneFanOutRight => pruneFanOutRightLHS
  | .pruneAbs => pruneAbsLHS
  | .loopElim => loopMol

/-- Right-hand reaction pattern of a base rule. -/
@[expose] def rhs {α : Type u} : (r : BaseRule) → Mol α r.inPorts r.outPorts
  | .beta => betaRHS
  | .phi => phiRHS
  | .coComm => coCommRHS
  | .coAssoc => coAssocRHS
  | .distApp => distAppRHS
  | .distAbs => distAbsRHS
  | .pruneApp => pruneAppRHS
  | .pruneFanIn => pruneFanInRHS
  | .pruneFanOutLeft => pruneFanOutLeftRHS
  | .pruneFanOutRight => pruneFanOutRightRHS
  | .pruneAbs => pruneAbsRHS
  | .loopElim => emptyMol

end BaseRule

namespace Enzyme

/-- Incoming boundary arity of an enzyme's reaction site. -/
@[expose] def inPorts (e : Enzyme) : ℕ := e.rule.inPorts

/-- Outgoing boundary arity of an enzyme's reaction site. -/
@[expose] def outPorts (e : Enzyme) : ℕ := e.rule.outPorts

/-- Reaction-site pattern matched by enzyme `e`. -/
@[expose] def lhs {α : Type u} (e : Enzyme) : Mol α e.inPorts e.outPorts :=
  match e.pol with
  | .plus => e.rule.lhs
  | .minus => e.rule.rhs

/-- Replacement pattern produced by enzyme `e`. -/
@[expose] def rhs {α : Type u} (e : Enzyme) : Mol α e.inPorts e.outPorts :=
  match e.pol with
  | .plus => e.rule.rhs
  | .minus => e.rule.lhs

/-- Inverse enzyme with flipped polarity (`+` ↔ `-`). -/
@[expose] def flip (e : Enzyme) : Enzyme :=
  ⟨e.rule, e.pol.flip⟩

@[simp] lemma flip_inPorts (e : Enzyme) : e.flip.inPorts = e.inPorts := rfl
@[simp] lemma flip_outPorts (e : Enzyme) : e.flip.outPorts = e.outPorts := rfl

@[simp]
lemma flip_lhs {α : Type u} (e : Enzyme) : e.flip.lhs (α := α) = e.rhs := by
  rcases e with ⟨r, _ | _⟩ <;> rfl

@[simp]
lemma flip_rhs {α : Type u} (e : Enzyme) : e.flip.rhs (α := α) = e.lhs := by
  rcases e with ⟨r, _ | _⟩ <;> rfl

/-- Forward graphic beta enzyme (`β⁺`, Definition 2.2). -/
@[expose] def betaPlus : Enzyme := ⟨.beta, .plus⟩
/-- Reverse graphic beta enzyme (`β⁻`, Definition 2.2). -/
@[expose] def betaMinus : Enzyme := ⟨.beta, .minus⟩
/-- Forward fan-in cancellation enzyme (`φ⁺`, Definition 2.2). -/
@[expose] def phiPlus : Enzyme := ⟨.phi, .plus⟩
/-- Reverse fan-in expansion enzyme (`φ⁻`, Definition 2.2). -/
@[expose] def phiMinus : Enzyme := ⟨.phi, .minus⟩
/-- Forward fan-out commutativity enzyme (`χ⁺`, Definition 2.2). -/
@[expose] def coCommPlus : Enzyme := ⟨.coComm, .plus⟩
/-- Reverse fan-out commutativity enzyme (`χ⁻`, Definition 2.2). -/
@[expose] def coCommMinus : Enzyme := ⟨.coComm, .minus⟩
/-- Forward fan-out associativity enzyme (`α⁺`, Definition 2.2). -/
@[expose] def coAssocPlus : Enzyme := ⟨.coAssoc, .plus⟩
/-- Reverse fan-out associativity enzyme (`α⁻`, Definition 2.2). -/
@[expose] def coAssocMinus : Enzyme := ⟨.coAssoc, .minus⟩
/-- Forward application distributivity enzyme (`δ₁⁺`, Definition 2.2). -/
@[expose] def distAppPlus : Enzyme := ⟨.distApp, .plus⟩
/-- Forward abstraction distributivity enzyme (`δ₂⁺`, Definition 2.2). -/
@[expose] def distAbsPlus : Enzyme := ⟨.distAbs, .plus⟩
/-- Forward application pruning enzyme (`π₁⁺`, Definition 2.2). -/
@[expose] def pruneAppPlus : Enzyme := ⟨.pruneApp, .plus⟩
/-- Forward fan-in pruning enzyme (`π₂⁺`, Definition 2.2). -/
@[expose] def pruneFanInPlus : Enzyme := ⟨.pruneFanIn, .plus⟩
/-- Forward left fan-out pruning enzyme (`π₃⁺`, Definition 2.2). -/
@[expose] def pruneFanOutLeftPlus : Enzyme := ⟨.pruneFanOutLeft, .plus⟩
/-- Forward right fan-out pruning enzyme (`π₄⁺`, Definition 2.2). -/
@[expose] def pruneFanOutRightPlus : Enzyme := ⟨.pruneFanOutRight, .plus⟩
/-- Forward abstraction pruning enzyme (`π₅⁺`, Definition 2.2). -/
@[expose] def pruneAbsPlus : Enzyme := ⟨.pruneAbs, .plus⟩
/-- Forward closed-loop elimination enzyme (`loopElim⁺`, Definition 2.2). -/
@[expose] def loopElimPlus : Enzyme := ⟨.loopElim, .plus⟩
/-- Reverse closed-loop creation enzyme (`loopElim⁻`, Definition 2.2). -/
@[expose] def loopElimMinus : Enzyme := ⟨.loopElim, .minus⟩

/-- Predicate identifying the directed forward computational enzymes of the CCM: all `+` enzymes
together with the local `FAN-OUT` structural enzymes `χ±` (`coComm`) and `α±` (`coAssoc`). -/
@[expose] def IsForward (e : Enzyme) : Prop :=
  e.pol = .plus ∨ e.rule = .coComm ∨ e.rule = .coAssoc

lemma isForward_plus (r : BaseRule) : (Enzyme.mk r .plus).IsForward := Or.inl rfl
lemma isForward_coCommMinus : coCommMinus.IsForward := Or.inr (Or.inl rfl)
lemma isForward_coAssocMinus : coAssocMinus.IsForward := Or.inr (Or.inr rfl)

end Enzyme

end LocalReactionPatterns

section RewritingSemantics

/-- Definition 2.2 (label: `defmov`, `concrete_machine.tex:396-446`, `ess_3.jpg`): single chemical
reaction step catalyzed by enzyme `e : Enzyme` at some molecular reaction site `C`, rewriting
`M₁ ≈ plug C e.lhs` to `M₂ ≈ plug C e.rhs`. -/
@[expose] def EnzymeStep {α : Type u} {m n : ℕ} (e : Enzyme) (M₁ M₂ : Mol α m n) : Prop :=
  ∃ C : Mol α (m + e.outPorts) (n + e.inPorts),
    MolIso M₁ (plug C e.lhs) ∧ MolIso M₂ (plug C e.rhs)

/-- Reversing polarity inverts `EnzymeStep`. -/
theorem enzymeStep_flip {α : Type u} {m n : ℕ} (e : Enzyme) {M₁ M₂ : Mol α m n}
    (h : EnzymeStep e M₁ M₂) : EnzymeStep e.flip M₂ M₁ := by
  rcases h with ⟨C, h₁, h₂⟩
  exact ⟨C, by simpa using h₂, by simpa using h₁⟩

/-- Root reaction step applying `e` to `e.lhs` itself (`C = idCtx`). -/
theorem enzymeStep_root {α : Type u} (e : Enzyme) :
    EnzymeStep e (e.lhs (α := α)) e.rhs :=
  ⟨idCtx e.inPorts e.outPorts, (plug_id e.lhs).symm, (plug_id e.rhs).symm⟩

/-- Left and right `MolIso` transport for `EnzymeStep`. -/
theorem EnzymeStep.congr {α : Type u} {m n : ℕ} {e : Enzyme}
    {M₁ M₁' M₂ M₂' : Mol α m n}
    (h₁ : MolIso M₁' M₁) (h : EnzymeStep e M₁ M₂) (h₂ : MolIso M₂ M₂') :
    EnzymeStep e M₁' M₂' := by
  rcases h with ⟨C, hc₁, hc₂⟩
  exact ⟨C, h₁.trans hc₁, h₂.symm.trans hc₂⟩

/-- Congruence of `EnzymeStep` under boundary relabeling `relabelMol`. -/
theorem EnzymeStep.relabel {α : Type u} {m₁ m₂ n₁ n₂ : ℕ} {e : Enzyme}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂)
    {M₁ M₂ : Mol α m₁ n₁} (h : EnzymeStep e M₁ M₂) :
    EnzymeStep e (relabelMol eIn eOut M₁) (relabelMol eIn eOut M₂) := by
  rcases h with ⟨C, h₁, h₂⟩
  exact ⟨relabelCtxExt eIn eOut C,
    (relabelMol_congr eIn eOut h₁).trans (relabelMol_plug eIn eOut C e.lhs),
    (relabelMol_congr eIn eOut h₂).trans (relabelMol_plug eIn eOut C e.rhs)⟩

/-- Congruence of `EnzymeStep` on the left factor of `tensor`. -/
theorem EnzymeStep.tensor_left {α : Type u} {m₁ n₁ m₂ n₂ : ℕ} {e : Enzyme}
    {M₁ M₁' : Mol α m₁ n₁} (M₂ : Mol α m₂ n₂) (h : EnzymeStep e M₁ M₁') :
    EnzymeStep e (tensor M₁ M₂) (tensor M₁' M₂) := by
  rcases h with ⟨C, h₁, h₂⟩
  exact ⟨tensorCtxRight C M₂,
    (tensor_congr h₁ (MolIso.refl M₂)).trans (tensor_plug_left C e.lhs M₂),
    (tensor_congr h₂ (MolIso.refl M₂)).trans (tensor_plug_left C e.rhs M₂)⟩

/-- Congruence of `EnzymeStep` on the right factor of `tensor`. -/
theorem EnzymeStep.tensor_right {α : Type u} {m₁ n₁ m₂ n₂ : ℕ} {e : Enzyme}
    (M₁ : Mol α m₁ n₁) {M₂ M₂' : Mol α m₂ n₂} (h : EnzymeStep e M₂ M₂') :
    EnzymeStep e (tensor M₁ M₂) (tensor M₁ M₂') := by
  rcases h with ⟨C, h₁, h₂⟩
  exact ⟨tensorCtxLeft M₁ C,
    (tensor_congr (MolIso.refl M₁) h₁).trans (tensor_plug_right M₁ C e.lhs),
    (tensor_congr (MolIso.refl M₁) h₂).trans (tensor_plug_right M₁ C e.rhs)⟩

/-- Congruence of `EnzymeStep` under feedback wire tracing `trace k`. -/
theorem EnzymeStep.trace_wires {α : Type u} {m n : ℕ} (k : ℕ) {e : Enzyme}
    {M₁ M₂ : Mol α (m + k) (n + k)} (h : EnzymeStep e M₁ M₂) :
    EnzymeStep e (trace k M₁) (trace k M₂) := by
  rcases h with ⟨C, h₁, h₂⟩
  exact ⟨traceCtx k C,
    (trace_congr k h₁).trans (trace_plug k C e.lhs),
    (trace_congr k h₂).trans (trace_plug k C e.rhs)⟩

/-- Congruence of `EnzymeStep` on the left argument of `comp`. -/
theorem EnzymeStep.comp_left {α : Type u} {m n p : ℕ} {e : Enzyme}
    {M₁ M₁' : Mol α m n} (M₂ : Mol α n p) (h : EnzymeStep e M₁ M₁') :
    EnzymeStep e (comp M₁ M₂) (comp M₁' M₂) := by
  rcases h with ⟨C, h₁, h₂⟩
  exact ⟨compCtxLeft C M₂,
    (comp_congr h₁ (MolIso.refl M₂)).trans (comp_plug_left C e.lhs M₂),
    (comp_congr h₂ (MolIso.refl M₂)).trans (comp_plug_left C e.rhs M₂)⟩

/-- Congruence of `EnzymeStep` on the right argument of `comp`. -/
theorem EnzymeStep.comp_right {α : Type u} {m n p : ℕ} {e : Enzyme}
    (M₁ : Mol α m n) {M₂ M₂' : Mol α n p} (h : EnzymeStep e M₂ M₂') :
    EnzymeStep e (comp M₁ M₂) (comp M₁ M₂') := by
  rcases h with ⟨C, h₁, h₂⟩
  exact ⟨compCtxRight M₁ C,
    (comp_congr (MolIso.refl M₁) h₁).trans (comp_plug_right M₁ C e.lhs),
    (comp_congr (MolIso.refl M₁) h₂).trans (comp_plug_right M₁ C e.rhs)⟩

/-- Congruence of `EnzymeStep` inside a context `plug C ·`. -/
theorem EnzymeStep.plug_ctx {α : Type u} {m n a b : ℕ} {e : Enzyme}
    (C : Mol α (m + b) (n + a)) {X₁ X₂ : Mol α a b} (h : EnzymeStep e X₁ X₂) :
    EnzymeStep e (plug C X₁) (plug C X₂) := by
  rcases h with ⟨C₀, h₁, h₂⟩
  exact ⟨compCtx C C₀,
    (plug_congr (MolIso.refl C) h₁).trans (plug_plug C C₀ e.lhs),
    (plug_congr (MolIso.refl C) h₂).trans (plug_plug C C₀ e.rhs)⟩

/-- Single directed forward CCM move (Definition 2.2): an `EnzymeStep` catalyzed by a forward
enzyme (`e.IsForward`). -/
@[expose] def ForwardMove {α : Type u} {m n : ℕ} (M₁ M₂ : Mol α m n) : Prop :=
  ∃ e : Enzyme, e.IsForward ∧ EnzymeStep e M₁ M₂

/-- Root forward move for any forward enzyme `e`. -/
theorem forwardMove_root {α : Type u} {e : Enzyme} (he : e.IsForward) :
    ForwardMove (e.lhs (α := α)) e.rhs :=
  ⟨e, he, enzymeStep_root e⟩

theorem ForwardMove.congr {α : Type u} {m n : ℕ} {M₁ M₁' M₂ M₂' : Mol α m n}
    (h₁ : MolIso M₁' M₁) (h : ForwardMove M₁ M₂) (h₂ : MolIso M₂ M₂') :
    ForwardMove M₁' M₂' := by
  rcases h with ⟨e, he, hs⟩
  exact ⟨e, he, hs.congr h₁ h₂⟩

theorem ForwardMove.relabel {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂)
    {M₁ M₂ : Mol α m₁ n₁} (h : ForwardMove M₁ M₂) :
    ForwardMove (relabelMol eIn eOut M₁) (relabelMol eIn eOut M₂) := by
  rcases h with ⟨e, he, hs⟩
  exact ⟨e, he, hs.relabel eIn eOut⟩

theorem ForwardMove.tensor_left {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    {M₁ M₁' : Mol α m₁ n₁} (M₂ : Mol α m₂ n₂) (h : ForwardMove M₁ M₁') :
    ForwardMove (tensor M₁ M₂) (tensor M₁' M₂) := by
  rcases h with ⟨e, he, hs⟩
  exact ⟨e, he, hs.tensor_left M₂⟩

theorem ForwardMove.tensor_right {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) {M₂ M₂' : Mol α m₂ n₂} (h : ForwardMove M₂ M₂') :
    ForwardMove (tensor M₁ M₂) (tensor M₁ M₂') := by
  rcases h with ⟨e, he, hs⟩
  exact ⟨e, he, hs.tensor_right M₁⟩

theorem ForwardMove.trace_wires {α : Type u} {m n : ℕ} (k : ℕ)
    {M₁ M₂ : Mol α (m + k) (n + k)} (h : ForwardMove M₁ M₂) :
    ForwardMove (trace k M₁) (trace k M₂) := by
  rcases h with ⟨e, he, hs⟩
  exact ⟨e, he, hs.trace_wires k⟩

theorem ForwardMove.comp_left {α : Type u} {m n p : ℕ}
    {M₁ M₁' : Mol α m n} (M₂ : Mol α n p) (h : ForwardMove M₁ M₁') :
    ForwardMove (comp M₁ M₂) (comp M₁' M₂) := by
  rcases h with ⟨e, he, hs⟩
  exact ⟨e, he, hs.comp_left M₂⟩

theorem ForwardMove.comp_right {α : Type u} {m n p : ℕ}
    (M₁ : Mol α m n) {M₂ M₂' : Mol α n p} (h : ForwardMove M₂ M₂') :
    ForwardMove (comp M₁ M₂) (comp M₁ M₂') := by
  rcases h with ⟨e, he, hs⟩
  exact ⟨e, he, hs.comp_right M₁⟩

theorem ForwardMove.plug_ctx {α : Type u} {m n a b : ℕ}
    (C : Mol α (m + b) (n + a)) {X₁ X₂ : Mol α a b} (h : ForwardMove X₁ X₂) :
    ForwardMove (plug C X₁) (plug C X₂) := by
  rcases h with ⟨e, he, hs⟩
  exact ⟨e, he, hs.plug_ctx C⟩

/-- Multi-step directed forward CCM reduction modulo port-preserving isomorphism `MolIso`
(Definition 2.2, label: `defmov`, `concrete_machine.tex:396-446`). -/
inductive ForwardReduces {α : Type u} {m n : ℕ} : Mol α m n → Mol α m n → Prop
  | iso {M₁ M₂ : Mol α m n} (h : MolIso M₁ M₂) : ForwardReduces M₁ M₂
  | step {M₁ M₂ M₃ : Mol α m n}
      (h₁ : ForwardMove M₁ M₂) (h₂ : ForwardReduces M₂ M₃) : ForwardReduces M₁ M₃

namespace ForwardReduces

theorem refl {α : Type u} {m n : ℕ} (M : Mol α m n) : ForwardReduces M M :=
  .iso (MolIso.refl M)

theorem single {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n} (h : ForwardMove M₁ M₂) :
    ForwardReduces M₁ M₂ :=
  .step h (.refl M₂)

theorem trans {α : Type u} {m n : ℕ} {M₁ M₂ M₃ : Mol α m n}
    (h₁₂ : ForwardReduces M₁ M₂) (h₂₃ : ForwardReduces M₂ M₃) :
    ForwardReduces M₁ M₃ := by
  induction h₁₂ with
  | iso hi =>
    cases h₂₃ with
    | iso hi' => exact .iso (hi.trans hi')
    | step hm hr => exact .step (hm.congr hi (MolIso.refl _)) hr
  | step hm _ ih => exact .step hm (ih h₂₃)

theorem congr_left {α : Type u} {m n : ℕ} {M₁ M₁' M₂ : Mol α m n}
    (hi : MolIso M₁' M₁) (h : ForwardReduces M₁ M₂) : ForwardReduces M₁' M₂ :=
  (ForwardReduces.iso hi).trans h

theorem congr_right {α : Type u} {m n : ℕ} {M₁ M₂ M₂' : Mol α m n}
    (h : ForwardReduces M₁ M₂) (hi : MolIso M₂ M₂') : ForwardReduces M₁ M₂' :=
  h.trans (.iso hi)

theorem of_reflTransGen {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n}
    (h : Relation.ReflTransGen ForwardMove M₁ M₂) : ForwardReduces M₁ M₂ := by
  induction h with
  | refl => exact .refl _
  | tail _ hm ih => exact ih.trans (.single hm)

theorem relabel {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂)
    {M₁ M₂ : Mol α m₁ n₁} (h : ForwardReduces M₁ M₂) :
    ForwardReduces (relabelMol eIn eOut M₁) (relabelMol eIn eOut M₂) := by
  induction h with
  | iso hi => exact .iso (relabelMol_congr eIn eOut hi)
  | step hm _ ih => exact .step (hm.relabel eIn eOut) ih

theorem tensor_left {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    {M₁ M₁' : Mol α m₁ n₁} (M₂ : Mol α m₂ n₂) (h : ForwardReduces M₁ M₁') :
    ForwardReduces (tensor M₁ M₂) (tensor M₁' M₂) := by
  induction h with
  | iso hi => exact .iso (tensor_congr hi (MolIso.refl M₂))
  | step hm _ ih => exact .step (hm.tensor_left M₂) ih

theorem tensor_right {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) {M₂ M₂' : Mol α m₂ n₂} (h : ForwardReduces M₂ M₂') :
    ForwardReduces (tensor M₁ M₂) (tensor M₁ M₂') := by
  induction h with
  | iso hi => exact .iso (tensor_congr (MolIso.refl M₁) hi)
  | step hm _ ih => exact .step (hm.tensor_right M₁) ih

theorem tensor_both {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    {M₁ M₁' : Mol α m₁ n₁} {M₂ M₂' : Mol α m₂ n₂}
    (h₁ : ForwardReduces M₁ M₁') (h₂ : ForwardReduces M₂ M₂') :
    ForwardReduces (tensor M₁ M₂) (tensor M₁' M₂') :=
  (h₁.tensor_left M₂).trans (h₂.tensor_right M₁')

theorem trace_wires {α : Type u} {m n : ℕ} (k : ℕ)
    {M₁ M₂ : Mol α (m + k) (n + k)} (h : ForwardReduces M₁ M₂) :
    ForwardReduces (trace k M₁) (trace k M₂) := by
  induction h with
  | iso hi => exact .iso (trace_congr k hi)
  | step hm _ ih => exact .step (hm.trace_wires k) ih

theorem comp_left {α : Type u} {m n p : ℕ}
    {M₁ M₁' : Mol α m n} (M₂ : Mol α n p) (h : ForwardReduces M₁ M₁') :
    ForwardReduces (comp M₁ M₂) (comp M₁' M₂) := by
  induction h with
  | iso hi => exact .iso (comp_congr hi (MolIso.refl M₂))
  | step hm _ ih => exact .step (hm.comp_left M₂) ih

theorem comp_right {α : Type u} {m n p : ℕ}
    (M₁ : Mol α m n) {M₂ M₂' : Mol α n p} (h : ForwardReduces M₂ M₂') :
    ForwardReduces (comp M₁ M₂) (comp M₁ M₂') := by
  induction h with
  | iso hi => exact .iso (comp_congr (MolIso.refl M₁) hi)
  | step hm _ ih => exact .step (hm.comp_right M₁) ih

theorem comp_both {α : Type u} {m n p : ℕ}
    {M₁ M₁' : Mol α m n} {M₂ M₂' : Mol α n p}
    (h₁ : ForwardReduces M₁ M₁') (h₂ : ForwardReduces M₂ M₂') :
    ForwardReduces (comp M₁ M₂) (comp M₁' M₂') :=
  (h₁.comp_left M₂).trans (h₂.comp_right M₁')

theorem plug_ctx {α : Type u} {m n a b : ℕ}
    (C : Mol α (m + b) (n + a)) {X₁ X₂ : Mol α a b} (h : ForwardReduces X₁ X₂) :
    ForwardReduces (plug C X₁) (plug C X₂) := by
  induction h with
  | iso hi => exact .iso (plug_congr (MolIso.refl C) hi)
  | step hm _ ih => exact .step (hm.plug_ctx C) ih

end ForwardReduces

private lemma relabelLeft_zero_eq {m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂) :
    relabelLeft 0 e = e := by
  ext x
  rw [relabelLeft_val]
  split_ifs with hx
  · rfl
  · exact absurd x.is_lt hx

private lemma pullRightFeedbackEquiv_zero_mid (m k : ℕ) :
    pullRightFeedbackEquiv m 0 k = Equiv.refl (Fin (m + k)) := by
  ext x
  have h := pullRightFeedbackEquiv_val m 0 k x
  change (pullRightFeedbackEquiv m 0 k x).val = x.val
  rw [h]
  split_ifs <;> omega

private lemma finAddAssocEquiv_zero_right (a b : ℕ) :
    finAddAssocEquiv a b 0 = Equiv.refl (Fin (a + b)) := by
  ext x
  exact finAddAssocEquiv_val a b 0 x

/-- `relabelMol` commutes strictly with a `0 → 0` garbage factor on the right. -/
theorem relabelMol_garb_right {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂)
    (M : Mol α m₁ n₁) (G : Mol α 0 0) :
    relabelMol eIn eOut (tensor (m₂ := 0) (n₂ := 0) M G) =
      tensor (m₂ := 0) (n₂ := 0) (relabelMol eIn eOut M) G := by
  conv_rhs => rw [← relabelMol_refl_eq G]
  have h := tensor_relabelMol_eq eIn eOut (Equiv.refl (Fin 0)) (Equiv.refl (Fin 0)) M G
  change tensor (relabelMol eIn eOut M) (relabelMol (Equiv.refl (Fin 0)) (Equiv.refl (Fin 0)) G) =
    relabelMol (relabelLeft 0 eIn) (relabelLeft 0 eOut) (tensor M G) at h
  rw [relabelLeft_zero_eq eIn, relabelLeft_zero_eq eOut] at h
  exact h.symm

/-- `trace k` commutes with a `0 → 0` garbage factor on the right. -/
theorem trace_garb_right {α : Type u} {m n : ℕ} (k : ℕ)
    (M : Mol α (m + k) (n + k)) (G : Mol α 0 0) :
    MolIso (trace k (tensor (m₂ := 0) (n₂ := 0) M G))
      (tensor (m₂ := 0) (n₂ := 0) (trace k M) G) := by
  have h := trace_tensor_right M G
  rw [pullRightFeedbackEquiv_zero_mid m k, pullRightFeedbackEquiv_zero_mid n k] at h
  exact (trace_congr k
    (relabelMol_refl (tensor (m₂ := 0) (n₂ := 0) M G)).symm).trans h

/-- `tensor A (tensor B G)` reassociates cleanly for any `0 → 0` garbage molecule `G`. -/
theorem tensor_garb_assoc_right {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (A : Mol α m₁ n₁) (B : Mol α m₂ n₂) (G : Mol α 0 0) :
    MolIso (tensor A (tensor (m₂ := 0) (n₂ := 0) B G))
      (tensor (m₂ := 0) (n₂ := 0) (tensor A B) G) := by
  have h := tensor_assoc A B G
  rw [finAddAssocEquiv_zero_right, finAddAssocEquiv_zero_right] at h
  exact h.symm.trans (relabelMol_refl (tensor (m₂ := 0) (n₂ := 0) (tensor A B) G))

/-- `tensor (tensor A G) B` moves a `0 → 0` garbage molecule `G` to the outer right. -/
theorem tensor_garb_swap_right {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (A : Mol α m₁ n₁) (G : Mol α 0 0) (B : Mol α m₂ n₂) :
    MolIso (tensor (tensor (m₂ := 0) (n₂ := 0) A G) B)
      (tensor (m₂ := 0) (n₂ := 0) (tensor A B) G) := by
  have he : ∀ u v : ℕ,
      (finAddAssocEquiv u 0 v).trans (relabelRight u (finAddCommEquiv 0 v)) =
        Equiv.refl (Fin (u + v)) := by
    intro u v
    ext x
    change (relabelRight u (finAddCommEquiv 0 v) (finAddAssocEquiv u 0 v x)).val = x.val
    rw [relabelRight_val]
    split_ifs with hx
    · exact finAddAssocEquiv_val u 0 v x
    · rw [finAddCommEquiv_val]
      dsimp only
      have ha := finAddAssocEquiv_val u 0 v x
      split_ifs <;> omega
  have hrel := relabelMol_congr
    (relabelRight m₁ (finAddCommEquiv 0 m₂))
    (relabelRight n₁ (finAddCommEquiv 0 n₂))
    (tensor_assoc A G B)
  rw [relabelMol_relabelMol_eq, he m₁ m₂, he n₁ n₂] at hrel
  have hten : tensor A (relabelMol (finAddCommEquiv 0 m₂) (finAddCommEquiv 0 n₂) (tensor G B)) =
      relabelMol (relabelRight m₁ (finAddCommEquiv 0 m₂))
        (relabelRight n₁ (finAddCommEquiv 0 n₂)) (tensor A (tensor G B)) := by
    conv_lhs => rw [← relabelMol_refl_eq A]
    exact tensor_relabelMol_eq (Equiv.refl (Fin m₁)) (Equiv.refl (Fin n₁))
      (finAddCommEquiv 0 m₂) (finAddCommEquiv 0 n₂) A (tensor G B)
  rw [← hten] at hrel
  exact (relabelMol_refl (tensor (tensor (m₂ := 0) (n₂ := 0) A G) B)).symm.trans
    (hrel.trans ((tensor_congr (MolIso.refl A) (tensor_comm G B)).trans
      (tensor_garb_assoc_right A B G)))

/-- `plug C (tensor X G)` factors out any `0 → 0` garbage molecule `G`. -/
theorem plug_garb_right {α : Type u} {m n a b : ℕ}
    (C : Mol α (m + b) (n + a)) (X : Mol α a b) (G : Mol α 0 0) :
    MolIso (plug C (tensor (m₂ := 0) (n₂ := 0) X G))
      (tensor (m₂ := 0) (n₂ := 0) (plug C X) G) := by
  have h1 := trace_congr (a + b)
    (relabelMol_congr (plugInEquiv m a b) (finAddAssocEquiv n a b)
      (tensor_garb_assoc_right C X G))
  rw [relabelMol_garb_right] at h1
  exact h1.trans (trace_garb_right (a + b) _ G)

/-- Single directed forward CCM step modulo `GARB` (`ess_3.jpg`, Theorem 4.2): either a
`ForwardMove` or shedding a disconnected `0 → 0` garbage molecule `G`. -/
inductive ForwardGarbStep {α : Type u} {m n : ℕ} : Mol α m n → Mol α m n → Prop
  | move {M₁ M₂ : Mol α m n} (h : ForwardMove M₁ M₂) : ForwardGarbStep M₁ M₂
  | shedGarb {M₁ M₂ : Mol α m n} (G : Mol α 0 0)
      (h : MolIso M₁ (tensor (m₂ := 0) (n₂ := 0) M₂ G)) : ForwardGarbStep M₁ M₂

/-- Multi-step directed forward CCM reduction with `GARB` shedding. -/
inductive ForwardGarbReduces {α : Type u} {m n : ℕ} : Mol α m n → Mol α m n → Prop
  | iso {M₁ M₂ : Mol α m n} (h : MolIso M₁ M₂) : ForwardGarbReduces M₁ M₂
  | step {M₁ M₂ M₃ : Mol α m n}
      (h₁ : ForwardGarbStep M₁ M₂) (h₂ : ForwardGarbReduces M₂ M₃) : ForwardGarbReduces M₁ M₃

theorem ForwardGarbStep.congr {α : Type u} {m n : ℕ} {M₁ M₁' M₂ M₂' : Mol α m n}
    (h₁ : MolIso M₁' M₁) (h : ForwardGarbStep M₁ M₂) (h₂ : MolIso M₂ M₂') :
    ForwardGarbStep M₁' M₂' := by
  cases h with
  | move hm => exact .move (hm.congr h₁ h₂)
  | shedGarb G hg =>
    exact .shedGarb G (h₁.trans (hg.trans (tensor_congr h₂ (MolIso.refl G))))

namespace ForwardGarbReduces

theorem refl {α : Type u} {m n : ℕ} (M : Mol α m n) : ForwardGarbReduces M M :=
  .iso (MolIso.refl M)

theorem single {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n} (h : ForwardGarbStep M₁ M₂) :
    ForwardGarbReduces M₁ M₂ :=
  .step h (.refl M₂)

theorem of_forwardMove {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n} (h : ForwardMove M₁ M₂) :
    ForwardGarbReduces M₁ M₂ :=
  .single (.move h)

theorem of_forwardReduces {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n}
    (h : ForwardReduces M₁ M₂) : ForwardGarbReduces M₁ M₂ := by
  induction h with
  | iso hi => exact .iso hi
  | step hm _ ih => exact .step (.move hm) ih

theorem shedGarb {α : Type u} {m n : ℕ} (M : Mol α m n) (G : Mol α 0 0) :
    ForwardGarbReduces (tensor (m₂ := 0) (n₂ := 0) M G) M :=
  .single (.shedGarb G (MolIso.refl _))

theorem trans {α : Type u} {m n : ℕ} {M₁ M₂ M₃ : Mol α m n}
    (h₁₂ : ForwardGarbReduces M₁ M₂) (h₂₃ : ForwardGarbReduces M₂ M₃) :
    ForwardGarbReduces M₁ M₃ := by
  induction h₁₂ with
  | iso hi =>
    cases h₂₃ with
    | iso hi' => exact .iso (hi.trans hi')
    | step hs hr => exact .step (hs.congr hi (MolIso.refl _)) hr
  | step hs _ ih => exact .step hs (ih h₂₃)

theorem congr_left {α : Type u} {m n : ℕ} {M₁ M₁' M₂ : Mol α m n}
    (hi : MolIso M₁' M₁) (h : ForwardGarbReduces M₁ M₂) : ForwardGarbReduces M₁' M₂ :=
  (ForwardGarbReduces.iso hi).trans h

theorem congr_right {α : Type u} {m n : ℕ} {M₁ M₂ M₂' : Mol α m n}
    (h : ForwardGarbReduces M₁ M₂) (hi : MolIso M₂ M₂') : ForwardGarbReduces M₁ M₂' :=
  h.trans (.iso hi)

theorem relabel {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂)
    {M₁ M₂ : Mol α m₁ n₁} (h : ForwardGarbReduces M₁ M₂) :
    ForwardGarbReduces (relabelMol eIn eOut M₁) (relabelMol eIn eOut M₂) := by
  induction h with
  | iso hi => exact .iso (relabelMol_congr eIn eOut hi)
  | step hs _ ih =>
    refine .step ?_ ih
    cases hs with
    | move hm => exact .move (hm.relabel eIn eOut)
    | shedGarb G hg =>
      refine .shedGarb G ?_
      have hr := relabelMol_congr eIn eOut hg
      rwa [relabelMol_garb_right] at hr

theorem tensor_left {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    {M₁ M₁' : Mol α m₁ n₁} (M₂ : Mol α m₂ n₂) (h : ForwardGarbReduces M₁ M₁') :
    ForwardGarbReduces (tensor M₁ M₂) (tensor M₁' M₂) := by
  induction h with
  | iso hi => exact .iso (tensor_congr hi (MolIso.refl M₂))
  | step hs _ ih =>
    refine .step ?_ ih
    cases hs with
    | move hm => exact .move (hm.tensor_left M₂)
    | shedGarb G hg =>
      exact .shedGarb G ((tensor_congr hg (MolIso.refl M₂)).trans (tensor_garb_swap_right _ G M₂))

theorem tensor_right {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) {M₂ M₂' : Mol α m₂ n₂} (h : ForwardGarbReduces M₂ M₂') :
    ForwardGarbReduces (tensor M₁ M₂) (tensor M₁ M₂') := by
  induction h with
  | iso hi => exact .iso (tensor_congr (MolIso.refl M₁) hi)
  | step hs _ ih =>
    refine .step ?_ ih
    cases hs with
    | move hm => exact .move (hm.tensor_right M₁)
    | shedGarb G hg =>
      exact .shedGarb G ((tensor_congr (MolIso.refl M₁) hg).trans (tensor_garb_assoc_right M₁ _ G))

theorem tensor_both {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    {M₁ M₁' : Mol α m₁ n₁} {M₂ M₂' : Mol α m₂ n₂}
    (h₁ : ForwardGarbReduces M₁ M₁') (h₂ : ForwardGarbReduces M₂ M₂') :
    ForwardGarbReduces (tensor M₁ M₂) (tensor M₁' M₂') :=
  (h₁.tensor_left M₂).trans (h₂.tensor_right M₁')

theorem trace_wires {α : Type u} {m n : ℕ} (k : ℕ)
    {M₁ M₂ : Mol α (m + k) (n + k)} (h : ForwardGarbReduces M₁ M₂) :
    ForwardGarbReduces (trace k M₁) (trace k M₂) := by
  induction h with
  | iso hi => exact .iso (trace_congr k hi)
  | step hs _ ih =>
    refine .step ?_ ih
    cases hs with
    | move hm => exact .move (hm.trace_wires k)
    | shedGarb G hg =>
      exact .shedGarb G ((trace_congr k hg).trans (trace_garb_right k _ G))

theorem comp_left {α : Type u} {m n p : ℕ}
    {M₁ M₁' : Mol α m n} (M₂ : Mol α n p) (h : ForwardGarbReduces M₁ M₁') :
    ForwardGarbReduces (comp M₁ M₂) (comp M₁' M₂) := by
  induction h with
  | iso hi => exact .iso (comp_congr hi (MolIso.refl M₂))
  | step hs _ ih =>
    refine .step ?_ ih
    cases hs with
    | move hm => exact .move (hm.comp_left M₂)
    | shedGarb G hg =>
      exact .shedGarb G ((comp_congr hg (MolIso.refl M₂)).trans (comp_garb_left _ G M₂))

theorem comp_right {α : Type u} {m n p : ℕ}
    (M₁ : Mol α m n) {M₂ M₂' : Mol α n p} (h : ForwardGarbReduces M₂ M₂') :
    ForwardGarbReduces (comp M₁ M₂) (comp M₁ M₂') := by
  induction h with
  | iso hi => exact .iso (comp_congr (MolIso.refl M₁) hi)
  | step hs _ ih =>
    refine .step ?_ ih
    cases hs with
    | move hm => exact .move (hm.comp_right M₁)
    | shedGarb G hg =>
      exact .shedGarb G ((comp_congr (MolIso.refl M₁) hg).trans (comp_garb_right M₁ _ G))

theorem comp_both {α : Type u} {m n p : ℕ}
    {M₁ M₁' : Mol α m n} {M₂ M₂' : Mol α n p}
    (h₁ : ForwardGarbReduces M₁ M₁') (h₂ : ForwardGarbReduces M₂ M₂') :
    ForwardGarbReduces (comp M₁ M₂) (comp M₁' M₂') :=
  (h₁.comp_left M₂).trans (h₂.comp_right M₁')

theorem plug_ctx {α : Type u} {m n a b : ℕ}
    (C : Mol α (m + b) (n + a)) {X₁ X₂ : Mol α a b} (h : ForwardGarbReduces X₁ X₂) :
    ForwardGarbReduces (plug C X₁) (plug C X₂) := by
  induction h with
  | iso hi => exact .iso (plug_congr (MolIso.refl C) hi)
  | step hs _ ih =>
    refine .step ?_ ih
    cases hs with
    | move hm => exact .move (hm.plug_ctx C)
    | shedGarb G hg =>
      exact .shedGarb G ((plug_congr (MolIso.refl C) hg).trans (plug_garb_right C _ G))

end ForwardGarbReduces

end RewritingSemantics

section MultipliersAndPropagators

/-- A `0 → 1` molecule `A` is a multiplier (`zip_split_5.jpg` top) if `comp A fanOutNode` reduces
by forward local CCM moves to `tensor A A`. -/
@[expose] def IsMultiplier {α : Type u} (A : Mol α 0 1) : Prop :=
  ForwardReduces (comp A fanOutNode) (tensor A A)

/-- A `1 → 0` molecule `A'` is a co-multiplier (`zip_split_5.jpg` bottom) if `comp fanInNode A'`
reduces by forward local CCM moves to `tensor A' A'`. -/
@[expose] def IsCoMultiplier {α : Type u} (A' : Mol α 1 0) : Prop :=
  ForwardReduces (comp fanInNode A') (tensor A' A')

/-- A `1 → 1` molecule `P` is a propagator (`bckw_8.jpg`) if `comp P fanOutNode` reduces by forward
local CCM moves to `comp fanOutNode (tensor P P)`. -/
@[expose] def IsPropagator {α : Type u} (P : Mol α 1 1) : Prop :=
  ForwardReduces (comp P fanOutNode) (comp fanOutNode (tensor P P))

/-- Invariance of `IsMultiplier` under `MolIso`. -/
theorem IsMultiplier.of_molIso {α : Type u} {A₁ A₂ : Mol α 0 1}
    (h : IsMultiplier A₁) (hiso : MolIso A₁ A₂) : IsMultiplier A₂ :=
  (ForwardReduces.congr_left (comp_congr hiso.symm (MolIso.refl _)) h).congr_right
    (tensor_congr hiso hiso)

/-- Invariance of `IsCoMultiplier` under `MolIso`. -/
theorem IsCoMultiplier.of_molIso {α : Type u} {A₁' A₂' : Mol α 1 0}
    (h : IsCoMultiplier A₁') (hiso : MolIso A₁' A₂') : IsCoMultiplier A₂' :=
  (ForwardReduces.congr_left (comp_congr (MolIso.refl _) hiso.symm) h).congr_right
    (tensor_congr hiso hiso)

/-- `swapMol ≫ swapMol` is isomorphic to `idMol 2`. -/
theorem swapMol_comp_swapMol {α : Type u} :
    MolIso (comp (swapMol (α := α)) swapMol) (idMol 2) := by
  refine (permMol_comp (α := α) (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)).trans ?_
  have hs : (Equiv.swap (0 : Fin 2) 1).trans (Equiv.swap (0 : Fin 2) 1) = Equiv.refl (Fin 2) := by
    ext ⟨k, hk⟩
    rcases k with _ | _ | _ <;> [rfl; rfl; omega]
  rw [hs]
  exact MolIso.refl _

/-- `comp (comp swapMol fanInNode) fanOutNode` reduces by `φ⁺` to `idMol 2` (`convention_2.jpg` +
`convention_6.jpg`). -/
theorem forwardReduces_swap_fanIn_fanOut {α : Type u} :
    ForwardReduces (comp (comp swapMol (fanInNode (α := α))) fanOutNode) (idMol 2) :=
  ((ForwardReduces.iso (comp_assoc swapMol fanInNode fanOutNode)).trans
    ((ForwardReduces.single (forwardMove_root (Enzyme.isForward_plus .phi))).comp_right
      swapMol)).congr_right swapMol_comp_swapMol

/-- Pre-composing a `1 → 0` co-multiplier with `comp swapMol fanInNode` still reduces to
`tensor A' A'`. -/
theorem IsCoMultiplier.comp_swapMol {α : Type u} {A' : Mol α 1 0} (h : IsCoMultiplier A') :
    ForwardReduces (comp (comp swapMol fanInNode) A') (tensor A' A') := by
  have hcomm : MolIso (comp swapMol (tensor A' A')) (tensor A' A') := by
    have hsw : swapMol (α := α) = permMol (finAddCommEquiv 1 1) := by
      refine mol_eq_of_parts rfl (fun x ↦ ?_)
      rcases x with ⟨_ | _ | _, hi⟩ | p
      · rfl
      · rfl
      · omega
      · exact Fin.elim0 p.1
    have h0 : Equiv.refl (Fin 0) = finAddCommEquiv 0 0 := by
      ext i; exact Fin.elim0 i
    rw [hsw]
    refine (comp_permMol_left (finAddCommEquiv 1 1) (tensor A' A')).trans ?_
    rw [finAddCommEquiv_symm, h0]
    exact tensor_comm A' A'
  exact ((ForwardReduces.iso (comp_assoc swapMol fanInNode A')).trans
    (h.comp_right swapMol)).congr_right hcomm

/-- `terminalNode` (`•-`) is a co-multiplier via `LOCAL PRUNING` `π₂⁺` (`zip_split_4.jpg`). -/
theorem terminalNode_isCoMultiplier {α : Type u} : IsCoMultiplier (terminalNode (α := α)) :=
  ForwardReduces.single (forwardMove_root (Enzyme.isForward_plus .pruneFanIn))

/-- Invariance of `IsPropagator` under `MolIso`. -/
theorem IsPropagator.of_molIso {α : Type u} {P₁ P₂ : Mol α 1 1}
    (h : IsPropagator P₁) (hiso : MolIso P₁ P₂) : IsPropagator P₂ :=
  (ForwardReduces.congr_left (comp_congr hiso.symm (MolIso.refl _)) h).congr_right
    (comp_congr (MolIso.refl _) (tensor_congr hiso hiso))

/-- Sequential composition of two propagators is a propagator (`bckw_8.jpg`). -/
theorem IsPropagator.comp {α : Type u} {P₁ P₂ : Mol α 1 1}
    (h₁ : IsPropagator P₁) (h₂ : IsPropagator P₂) : IsPropagator (comp P₁ P₂) :=
  (ForwardReduces.iso (comp_assoc P₁ P₂ fanOutNode)).trans
    ((h₂.comp_right P₁).trans
      ((ForwardReduces.iso (comp_assoc P₁ fanOutNode (tensor P₂ P₂)).symm).trans
        ((h₁.comp_left (tensor P₂ P₂)).trans
          (ForwardReduces.iso ((comp_assoc fanOutNode (tensor P₁ P₁) (tensor P₂ P₂)).trans
            (comp_congr (MolIso.refl _) (tensor_comp P₁ P₂ P₁ P₂).symm))))))

/-- Composing a multiplier `A : Mol α 0 1` with a propagator `P : Mol α 1 1` yields a
multiplier (`bckw_8.jpg`). -/
theorem IsMultiplier.comp_propagator {α : Type u} {A : Mol α 0 1} {P : Mol α 1 1}
    (hA : IsMultiplier A) (hP : IsPropagator P) : IsMultiplier (comp A P) :=
  (ForwardReduces.iso (comp_assoc A P fanOutNode)).trans
    ((hP.comp_right A).trans
      ((ForwardReduces.iso (comp_assoc A fanOutNode (tensor P P)).symm).trans
        ((hA.comp_left (tensor P P)).trans
          (ForwardReduces.iso (tensor_comp A P A P).symm))))

/-- `idWire` is a propagator (`bckw_8.jpg` base case). -/
theorem idWire_isPropagator {α : Type u} : IsPropagator (idWire (α := α)) := by
  have hid : MolIso (tensor (idWire (α := α)) idWire) (idMol 2) := by
    have hnode : ∀ v : Fin 0, (idMol (α := α) 2).node (Equiv.refl (Fin 0) v) =
        (tensor (idWire (α := α)) idWire).node v := fun v ↦ Fin.elim0 v
    refine ⟨rfl, Equiv.refl (Fin 0), hnode, fun x ↦ ?_⟩
    rcases x with idx | p
    · obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective idx
      · change ((Equiv.refl (Fin 2)).sumCongr _)
            ((tensor (idWire (α := α)) idWire).wire (.inl (finSumFinEquiv (.inl i₁)))) = _
        rw [tensor_wire_inl_inl]
        rfl
      · change ((Equiv.refl (Fin 2)).sumCongr _)
            ((tensor (idWire (α := α)) idWire).wire (.inl (finSumFinEquiv (.inr i₂)))) = _
        rw [tensor_wire_inl_inr]
        rfl
    · exact Fin.elim0 p.1
  exact .iso ((comp_id_left fanOutNode).trans
    ((comp_id_right fanOutNode).symm.trans (comp_congr (MolIso.refl _) hid.symm)))

end MultipliersAndPropagators

end

end Papers.arxiv_1309_6914
