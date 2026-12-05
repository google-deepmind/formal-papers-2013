module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.Moves

import Mathlib.Tactic.FinCases

/-!
# The DISENTANGLE Reaction, the `CO-ASSOC`-Only Counterexample, and `dupApp` Propagation

This module formalizes the `DISENTANGLE` composite reaction (`bckw_5.jpg`), the refutation of
the paper's claim that `DISENTANGLE` follows from `CO-ASSOC` alone (`concrete_machine.tex:688`),
and the `dupApp` (`fanOutNode ≫ appNode`) propagator (`bckw_7.jpg`, `bckw_8.jpg`,
`concrete_machine.tex:708–725`) of Marius Buliga, *Chemical concrete machine*
(`arXiv:1309.6914v1`), under standard Lean axioms:

1. **The `DISENTANGLE` equivalence (`disentangleLHS`, `disentangleRHS`,
   `forwardReduces_disentangle`, `forwardReduces_disentangle_symm`)**:
   Rewrites `comp (comp fanOutNode (tensor fanOutNode fanOutNode)) swapMiddleFour` to
   `comp fanOutNode (tensor fanOutNode fanOutNode)` (and back) via four local `CO-ASSOC` (`α±`)
   moves and one local `CO-COMM` (`χ⁺` / `χ⁻`) move.
2. **`CO-ASSOC`-only obstruction (`CoAssocOnlyStep`, `CoAssocReduces`, `RootFanOutCode`,
   `coAssoc_cannot_disentangle`)**:
   Chasing `M.wire.symm` backward to `.inl (0 : Fin 1)` through `.fanOut` nodes assigns each
   reachable port a unique root-to-port branch word in `List Bool`. Both `α⁺` and `α⁻` preserve
   the strict lexicographic order of branch words on external outputs inside any arbitrary
   (possibly cyclic) molecular context `C`, whereas `disentangleLHS` reverses outputs `1` and `2`
   relative to `disentangleRHS`.
3. **The `dupApp` propagator and `FAN-OUT` tree propagation (`dupApp`, `dupApp_isPropagator`,
   `tensor_id_isPropagator_left`, `tensor_id_isPropagator_right`, `FanOutTree`,
   `IsPropagator.fanOutTree`)**:
   Derives `IsPropagator dupApp` from one `δ₁⁺` move followed by `forwardReduces_disentangle`,
   and lifts propagation across parallel identity wires and arbitrary `fanOut` trees.

## Main declarations

- `Papers.«arxiv-1309.6914».disentangleLHS`, `Papers.«arxiv-1309.6914».disentangleRHS`,
  `Papers.«arxiv-1309.6914».forwardReduces_disentangle`,
  `Papers.«arxiv-1309.6914».forwardReduces_disentangle_symm`:
  entangled and untangled `1 → 4` `fanOut` trees and bidirectional `ForwardReduces` equivalence.
- `Papers.«arxiv-1309.6914».CoAssocOnlyStep`, `Papers.«arxiv-1309.6914».CoAssocReduces`,
  `Papers.«arxiv-1309.6914».RootFanOutCode`,
  `Papers.«arxiv-1309.6914».coAssoc_cannot_disentangle`:
  `CO-ASSOC`-only rewriting and impossibility of disentangling without `CO-COMM`.
- `Papers.«arxiv-1309.6914».dupApp`, `Papers.«arxiv-1309.6914».dupApp_isPropagator`,
  `Papers.«arxiv-1309.6914».tensor_id_isPropagator_left`,
  `Papers.«arxiv-1309.6914».tensor_id_isPropagator_right`,
  `Papers.«arxiv-1309.6914».FanOutTree`, `Papers.«arxiv-1309.6914».IsPropagator.fanOutTree`:
  `dupApp` propagator (`bckw_7.jpg`) and structural propagator combinators (`bckw_8.jpg`).

## Source correspondence

- `concrete_machine.tex` (lines 680–725, `bckw_5.jpg`, `bckw_7.jpg`,
  `bckw_8.jpg`): `DISENTANGLE`, `dupApp`, and propagation along `FAN-OUT` trees
  (`arXiv:1309.6914v1`).

## Formalization notes

- **`DISENTANGLE` derivation (`concrete_machine.tex:688`, `bckw_5.jpg`)**: The paper states that
  `DISENTANGLE` "can clearly be done by a succession of CO-ASSOC moves (reactions)." In fact,
  `coAssoc_cannot_disentangle` proves that `CO-ASSOC` (`α±`) alone preserves the lexicographic
  branch order on external outputs and cannot derive `disentangleLHS → disentangleRHS`; one
  `CO-COMM` (`χ±`) move is strictly required (`forwardReduces_disentangle`: `4 α± + 1 χ⁺`).
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section DisentangleReduction

/-- Left-hand side of the `DISENTANGLE` composite move (`bckw_5.jpg`,
`concrete_machine.tex:680–688`): `comp (comp fanOutNode (tensor fanOutNode fanOutNode))
swapMiddleFour`. -/
@[expose] def disentangleLHS {α : Type u} : Mol α 1 4 :=
  comp (comp fanOutNode (tensor fanOutNode fanOutNode)) swapMiddleFour

/-- Right-hand side of the `DISENTANGLE` composite move (`bckw_5.jpg`,
`concrete_machine.tex:680–688`): `comp fanOutNode (tensor fanOutNode fanOutNode)`. -/
@[expose] def disentangleRHS {α : Type u} : Mol α 1 4 :=
  comp fanOutNode (tensor fanOutNode fanOutNode)

/-- `disentangleLHS` uses only pure essential CCM nodes. -/
@[simp]
theorem disentangleLHS_isPure {α : Type u} : (disentangleLHS (α := α)).IsPure :=
  comp_isPure
    (comp_isPure fanOutNode_isPure (tensor_isPure fanOutNode_isPure fanOutNode_isPure))
    swapMiddleFour_isPure

/-- `disentangleRHS` uses only pure essential CCM nodes. -/
@[simp]
theorem disentangleRHS_isPure {α : Type u} : (disentangleRHS (α := α)).IsPure :=
  comp_isPure fanOutNode_isPure (tensor_isPure fanOutNode_isPure fanOutNode_isPure)

private lemma tensor_idWire_idWire {α : Type u} :
    MolIso (tensor (idWire (α := α)) idWire) (idMol 2) := by
  refine ⟨rfl, Equiv.refl (Fin 0), fun v ↦ Fin.elim0 v, fun x ↦ ?_⟩
  rcases x with idx | p
  · obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective idx
    · change ((Equiv.refl (Fin 2)).sumCongr _)
          ((tensor (idWire (α := α)) idWire).wire (.inl (finSumFinEquiv (.inl i₁)))) = _
      rw [tensor_wire_inl_inl]; rfl
    · change ((Equiv.refl (Fin 2)).sumCongr _)
          ((tensor (idWire (α := α)) idWire).wire (.inl (finSumFinEquiv (.inr i₂)))) = _
      rw [tensor_wire_inl_inr]; rfl
  · exact Fin.elim0 p.1

private lemma swapMiddleFour_iso_tensor {α : Type u} :
    MolIso (swapMiddleFour (α := α)) (tensor (tensor idWire swapMol) idWire) := by
  refine ⟨rfl, Equiv.refl (Fin 0), fun v ↦ Fin.elim0 v, fun x ↦ ?_⟩
  rcases x with i | p
  · fin_cases i <;> rfl
  · exact Fin.elim0 p.1

private lemma disentangleRHS_iso_coAssocRHS {α : Type u} :
    MolIso (disentangleRHS (α := α)) (comp coAssocRHS (tensor fanOutNode (idMol 2))) := by
  have h1 : MolIso (tensor (fanOutNode (α := α)) fanOutNode)
      (comp (tensor idWire fanOutNode) (tensor fanOutNode (idMol 2))) :=
    (tensor_congr (comp_id_left fanOutNode).symm (comp_id_right fanOutNode).symm).trans
      (tensor_comp idWire fanOutNode fanOutNode (idMol 2))
  exact (comp_congr (MolIso.refl fanOutNode) h1).trans
    (comp_assoc fanOutNode (tensor idWire fanOutNode) (tensor fanOutNode (idMol 2))).symm

private lemma comp_coAssocLHS_iso_nested {α : Type u} :
    MolIso (comp (coAssocLHS (α := α)) (tensor fanOutNode (idMol 2)))
      (comp fanOutNode (tensor coAssocLHS idWire)) := by
  have hassoc : MolIso (tensor (tensor (fanOutNode (α := α)) idWire) idWire)
      (tensor (m₁ := 1) (n₁ := 2) (m₂ := 2) (n₂ := 2) fanOutNode (idMol (α := α) 2)) := by
    have h1 := tensor_assoc (fanOutNode (α := α)) idWire idWire
    have he1 : finAddAssocEquiv 1 1 1 = Equiv.refl (Fin 3) := by
      ext x; exact finAddAssocEquiv_val 1 1 1 x
    have he2 : finAddAssocEquiv 2 1 1 = Equiv.refl (Fin 4) := by
      ext x; exact finAddAssocEquiv_val 2 1 1 x
    rw [he1, he2, relabelMol_refl_eq] at h1
    exact h1.trans (tensor_congr (MolIso.refl fanOutNode) tensor_idWire_idWire)
  have hmid : MolIso
      (comp (tensor (fanOutNode (α := α)) idWire)
        (tensor (m₁ := 1) (n₁ := 2) (m₂ := 2) (n₂ := 2) fanOutNode (idMol (α := α) 2)))
      (tensor (m₁ := 1) (n₁ := 3) (m₂ := 1) (n₂ := 1) coAssocLHS idWire) := by
    refine (comp_congr (MolIso.refl _) hassoc.symm).trans ?_
    refine (tensor_comp fanOutNode (tensor fanOutNode idWire) idWire idWire).symm.trans ?_
    exact tensor_congr (MolIso.refl _) (comp_id_left idWire)
  exact (comp_assoc fanOutNode (tensor fanOutNode idWire)
      (tensor (m₁ := 1) (n₁ := 2) (m₂ := 2) (n₂ := 2) fanOutNode (idMol 2))).trans
    (comp_congr (MolIso.refl fanOutNode) hmid)

private lemma comp_nested_coAssocRHS_swap_iso {α : Type u} :
    MolIso (comp (comp fanOutNode (tensor (coAssocRHS (α := α)) idWire)) swapMiddleFour)
      (comp fanOutNode (tensor (comp fanOutNode (tensor idWire coCommLHS)) idWire)) := by
  have hsw : MolIso (comp (tensor (coAssocRHS (α := α)) idWire) swapMiddleFour)
      (tensor (comp coAssocRHS (tensor idWire swapMol)) (comp idWire idWire)) :=
    (comp_congr (MolIso.refl _) swapMiddleFour_iso_tensor).trans
      (tensor_comp coAssocRHS (tensor idWire swapMol) idWire idWire).symm
  have hco : MolIso (comp (coAssocRHS (α := α)) (tensor idWire swapMol))
      (comp fanOutNode (tensor idWire coCommLHS)) :=
    (comp_assoc fanOutNode (tensor idWire fanOutNode) (tensor idWire swapMol)).trans
      (comp_congr (MolIso.refl fanOutNode)
        ((tensor_comp idWire idWire fanOutNode swapMol).symm.trans
          (tensor_congr (comp_id_left idWire) (MolIso.refl _))))
  exact (comp_assoc fanOutNode (tensor coAssocRHS idWire) swapMiddleFour).trans
    (comp_congr (MolIso.refl fanOutNode) (hsw.trans (tensor_congr hco (comp_id_left idWire))))

private inductive FanOutStructStep {α : Type u} {m n : ℕ} : Mol α m n → Mol α m n → Prop
  | iso {M₁ M₂ : Mol α m n} (h : MolIso M₁ M₂) : FanOutStructStep M₁ M₂
  | coAssocPlus {M₁ M₂ : Mol α m n} (h : EnzymeStep .coAssocPlus M₁ M₂) :
      FanOutStructStep M₁ M₂
  | coAssocMinus {M₁ M₂ : Mol α m n} (h : EnzymeStep .coAssocMinus M₁ M₂) :
      FanOutStructStep M₁ M₂
  | coCommPlus {M₁ M₂ : Mol α m n} (h : EnzymeStep .coCommPlus M₁ M₂) :
      FanOutStructStep M₁ M₂
  | coCommMinus {M₁ M₂ : Mol α m n} (h : EnzymeStep .coCommMinus M₁ M₂) :
      FanOutStructStep M₁ M₂

private lemma FanOutStructStep.symm {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n}
    (h : FanOutStructStep M₁ M₂) : FanOutStructStep M₂ M₁ := by
  cases h with
  | iso hi => exact .iso hi.symm
  | coAssocPlus hs => exact .coAssocMinus (enzymeStep_flip _ hs)
  | coAssocMinus hs => exact .coAssocPlus (enzymeStep_flip _ hs)
  | coCommPlus hs => exact .coCommMinus (enzymeStep_flip _ hs)
  | coCommMinus hs => exact .coCommPlus (enzymeStep_flip _ hs)

private lemma fanOutStruct_symm {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n}
    (h : Relation.ReflTransGen FanOutStructStep M₁ M₂) :
    Relation.ReflTransGen FanOutStructStep M₂ M₁ := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact Relation.ReflTransGen.head hs.symm ih

private lemma forwardReduces_of_fanOutStruct {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n}
    (h : Relation.ReflTransGen FanOutStructStep M₁ M₂) : ForwardReduces M₁ M₂ := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih =>
    refine ih.trans ?_
    cases hs with
    | iso hi => exact .iso hi
    | coAssocPlus h => exact .single ⟨.coAssocPlus, Enzyme.isForward_plus .coAssoc, h⟩
    | coAssocMinus h => exact .single ⟨.coAssocMinus, Enzyme.isForward_coAssocMinus, h⟩
    | coCommPlus h => exact .single ⟨.coCommPlus, Enzyme.isForward_plus .coComm, h⟩
    | coCommMinus h => exact .single ⟨.coCommMinus, Enzyme.isForward_coCommMinus, h⟩

private lemma disentangle_fanOutStruct {α : Type u} :
    Relation.ReflTransGen FanOutStructStep (disentangleLHS (α := α)) disentangleRHS := by
  refine Relation.ReflTransGen.head
    (.iso (comp_congr disentangleRHS_iso_coAssocRHS (MolIso.refl _))) ?_
  refine Relation.ReflTransGen.head
    (.coAssocMinus ((enzymeStep_root .coAssocMinus).comp_left _ |>.comp_left _)) ?_
  refine Relation.ReflTransGen.head
    (.iso (comp_congr comp_coAssocLHS_iso_nested (MolIso.refl _))) ?_
  refine Relation.ReflTransGen.head
    (.coAssocPlus (((enzymeStep_root .coAssocPlus).tensor_left idWire).comp_right fanOutNode
      |>.comp_left swapMiddleFour)) ?_
  refine Relation.ReflTransGen.head (.iso comp_nested_coAssocRHS_swap_iso) ?_
  refine Relation.ReflTransGen.head
    (.coCommPlus
      ((((enzymeStep_root .coCommPlus).tensor_right idWire).comp_right fanOutNode).tensor_left
        idWire |>.comp_right fanOutNode)) ?_
  refine Relation.ReflTransGen.head
    (.coAssocMinus
      (((enzymeStep_root .coAssocMinus).tensor_left idWire).comp_right fanOutNode)) ?_
  refine Relation.ReflTransGen.head (.iso comp_coAssocLHS_iso_nested.symm) ?_
  refine Relation.ReflTransGen.head
    (.coAssocPlus ((enzymeStep_root .coAssocPlus).comp_left _)) ?_
  exact Relation.ReflTransGen.single (.iso disentangleRHS_iso_coAssocRHS.symm)

/-- The `DISENTANGLE` reaction (`bckw_5.jpg`) holds in `ForwardReduces`: `disentangleLHS`
reduces to `disentangleRHS` via `4` local `CO-ASSOC` moves (`α⁻, α⁺, α⁻, α⁺`) and `1` local
`CO-COMM` move (`χ⁺`). -/
theorem forwardReduces_disentangle {α : Type u} :
    ForwardReduces (disentangleLHS (α := α)) disentangleRHS :=
  forwardReduces_of_fanOutStruct disentangle_fanOutStruct

/-- Symmetric `DISENTANGLE` reduction: `disentangleRHS` reduces to `disentangleLHS` by reversing
the five structural `FAN-OUT` moves (`4 α± + 1 χ⁻`). -/
theorem forwardReduces_disentangle_symm {α : Type u} :
    ForwardReduces (disentangleRHS (α := α)) disentangleLHS :=
  forwardReduces_of_fanOutStruct (fanOutStruct_symm disentangle_fanOutStruct)

end DisentangleReduction

section CoAssocCounterexample

/-- Single rewriting step restricted to `MolIso` and local `CO-ASSOC` moves (`α±`), excluding
`CO-COMM` (`χ±`) (`concrete_machine.tex:688`). -/
@[expose] def CoAssocOnlyStep {α : Type u} {m n : ℕ} (M₁ M₂ : Mol α m n) : Prop :=
  MolIso M₁ M₂ ∨ EnzymeStep .coAssocPlus M₁ M₂ ∨ EnzymeStep .coAssocMinus M₁ M₂

/-- Multi-step rewriting using only `MolIso` and local `CO-ASSOC` moves (`α±`). -/
@[expose] def CoAssocReduces {α : Type u} {m n : ℕ} (M₁ M₂ : Mol α m n) : Prop :=
  Relation.ReflTransGen CoAssocOnlyStep M₁ M₂

/-- Inductive backward wire-tracing invariant for `1 → n` molecules: `RootFanOutCode M y c` holds
when chasing `M.wire.symm` backward from `y : Fin n ⊕ NodeInPort M.node` traverses a finite chain
of `.fanOut` nodes back to boundary input `0 : Fin 1`, recording the branch bit `j.val == 1` at
each `.fanOut` node in root-to-target order `c : List Bool`. -/
inductive RootFanOutCode {α : Type u} {n : ℕ} (M : Mol α 1 n) :
    (Fin n ⊕ NodeInPort M.node) → List Bool → Prop
  | root {y : Fin n ⊕ NodeInPort M.node} (h : M.wire.symm y = .inl 0) :
      RootFanOutCode M y []
  | fanOut {y : Fin n ⊕ NodeInPort M.node} {v : Fin M.numNodes}
      (hv : M.node v = .fanOut) (j : Fin (M.node v).outArity)
      (h : M.wire.symm y = .inr ⟨v, j⟩) {c : List Bool}
      (hc : RootFanOutCode M (.inr ⟨v, ⟨0, by simp [hv]⟩⟩) c) :
      RootFanOutCode M y (c ++ [j.val == 1])

/-- Functionality of `RootFanOutCode`: every target port has at most one branch code. -/
theorem RootFanOutCode.unique {α : Type u} {n : ℕ} {M : Mol α 1 n}
    {y : Fin n ⊕ NodeInPort M.node} {c₁ c₂ : List Bool}
    (h₁ : RootFanOutCode M y c₁) (h₂ : RootFanOutCode M y c₂) : c₁ = c₂ := by
  induction h₁ generalizing c₂ with
  | root h =>
    cases h₂ with
    | root _ => rfl
    | fanOut _ _ h' _ => rw [h] at h'; cases h'
  | fanOut _ j₁ h₁ _ ih =>
    cases h₂ with
    | root h₂ => rw [h₁] at h₂; cases h₂
    | fanOut _ j₂ h₂ hc₂ =>
      rw [h₁] at h₂
      have hp := Sum.inr.inj h₂
      cases congrArg Sigma.fst hp
      have hjeq : j₁ = j₂ := Fin.ext (congrArg (fun p : NodeOutPort M.node ↦ p.2.1) hp)
      subst hjeq
      rw [ih hc₂]

private lemma rootFanOutCode_inv_inl {α : Type u} {n : ℕ} {M : Mol α 1 n}
    {y : Fin n ⊕ NodeInPort M.node} {c : List Bool}
    (hw : M.wire.symm y = .inl 0) (hc : RootFanOutCode M y c) : c = [] := by
  cases hc with
  | root _ => rfl
  | fanOut _ _ h' _ => rw [hw] at h'; cases h'

private lemma rootFanOutCode_inv_inr {α : Type u} {n : ℕ} {M : Mol α 1 n}
    {y : Fin n ⊕ NodeInPort M.node} {v : Fin M.numNodes} {j : Fin (M.node v).outArity}
    {c : List Bool} (hw : M.wire.symm y = .inr ⟨v, j⟩) (hc : RootFanOutCode M y c) :
    ∃ (hv : M.node v = .fanOut) (c' : List Bool),
      RootFanOutCode M (.inr ⟨v, ⟨0, by simp [hv]⟩⟩) c' ∧ c = c' ++ [j.val == 1] := by
  cases hc with
  | root h0 => rw [hw] at h0; cases h0
  | fanOut hv' j' h' hc' =>
    rw [hw] at h'
    have hp := Sum.inr.inj h'
    have hveq : v = _ := congrArg Sigma.fst hp
    subst hveq
    have hjeq : j = j' := Fin.ext (congrArg (fun q : NodeOutPort M.node ↦ q.2.1) hp)
    subst hjeq
    exact ⟨hv', _, hc', rfl⟩

private lemma rootFanOutCode_molIso_aux {α : Type u} {n : ℕ} {M₁ M₂ : Mol α 1 n}
    (σ : Fin M₁.numNodes ≃ Fin M₂.numNodes) (hnode : ∀ v, M₂.node (σ v) = M₁.node v)
    (hwire : ∀ x, ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hnode)) (M₁.wire x) =
      M₂.wire (((Equiv.refl (Fin 1)).sumCongr (nodeOutEquiv σ hnode)) x))
    {y : Fin n ⊕ NodeInPort M₁.node} {c : List Bool} (h : RootFanOutCode M₁ y c) :
    RootFanOutCode M₂ (((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hnode)) y) c := by
  have hsymm : ∀ y₀, M₂.wire.symm (((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hnode)) y₀) =
      ((Equiv.refl (Fin 1)).sumCongr (nodeOutEquiv σ hnode)) (M₁.wire.symm y₀) := fun y₀ ↦
    M₂.wire.symm_apply_eq.mpr (by rw [← hwire (M₁.wire.symm y₀), M₁.wire.apply_symm_apply])
  induction h with
  | @root y₀ h0 => exact RootFanOutCode.root (by rw [hsymm y₀, h0]; rfl)
  | @fanOut y₀ v hv j hj c₀ _ ih =>
    have hw' : M₂.wire.symm (((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hnode)) y₀) =
        .inr (nodeOutEquiv σ hnode ⟨v, j⟩) := by rw [hsymm y₀, hj]; rfl
    have hv' : M₂.node (σ v) = .fanOut := (hnode v).trans hv
    have hq : ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hnode))
        (.inr ⟨v, ⟨0, by simp [hv]⟩⟩) = .inr ⟨σ v, ⟨0, by simp [hv']⟩⟩ :=
      congrArg Sum.inr (sigma_fin_ext rfl rfl)
    rw [hq] at ih
    exact RootFanOutCode.fanOut hv' (nodeOutEquiv σ hnode ⟨v, j⟩).2 hw' ih

/-- `MolIso` transports `RootFanOutCode` on boundary outputs verbatim. -/
theorem RootFanOutCode.molIso_inl {α : Type u} {n : ℕ} {M₁ M₂ : Mol α 1 n}
    (hiso : MolIso M₁ M₂) {j : Fin n} {c : List Bool}
    (h : RootFanOutCode M₁ (.inl j) c) : RootFanOutCode M₂ (.inl j) c := by
  rcases hiso with ⟨_, σ, hnode, hwire⟩
  exact rootFanOutCode_molIso_aux σ hnode hwire h

private lemma rootFanOutCode_relabelOut {α : Type u} {n₁ n₂ : ℕ}
    (eOut : Fin n₁ ≃ Fin n₂) {M : Mol α 1 n₁} :
    ∀ {y : Fin n₁ ⊕ NodeInPort M.node} {c : List Bool},
      RootFanOutCode M y c →
      RootFanOutCode (relabelMol (Equiv.refl (Fin 1)) eOut M)
        ((eOut.sumCongr (Equiv.refl (NodeInPort M.node))) y) c := by
  have hsymm : ∀ y₀ : Fin n₁ ⊕ NodeInPort M.node,
      (relabelMol (Equiv.refl (Fin 1)) eOut M).wire.symm
        ((eOut.sumCongr (Equiv.refl (NodeInPort M.node))) y₀) = M.wire.symm y₀ := by
    intro y₀
    apply (relabelMol (Equiv.refl (Fin 1)) eOut M).wire.symm_apply_eq.mpr
    have hinv : ((Equiv.refl (Fin 1)).symm.sumCongr (Equiv.refl (NodeOutPort M.node)))
        (M.wire.symm y₀) = M.wire.symm y₀ := by cases M.wire.symm y₀ <;> rfl
    change (eOut.sumCongr (Equiv.refl _)) y₀ = (eOut.sumCongr (Equiv.refl _))
      (M.wire (((Equiv.refl (Fin 1)).symm.sumCongr (Equiv.refl _)) (M.wire.symm y₀)))
    rw [hinv, M.wire.apply_symm_apply]
  intro y c h
  induction h with
  | @root y₀ h0 =>
    exact RootFanOutCode.root (M := relabelMol (Equiv.refl (Fin 1)) eOut M) ((hsymm y₀).trans h0)
  | @fanOut y₀ v hv j hj c₀ _ ih =>
    exact RootFanOutCode.fanOut (M := relabelMol (Equiv.refl (Fin 1)) eOut M)
      hv j ((hsymm y₀).trans hj) ih

private inductive BoolLexLt : List Bool → List Bool → Prop
  | nil {b : Bool} {bs : List Bool} : BoolLexLt [] (b :: bs)
  | diff {as bs : List Bool} : BoolLexLt (false :: as) (true :: bs)
  | cons {a : Bool} {as bs : List Bool} (h : BoolLexLt as bs) : BoolLexLt (a :: as) (a :: bs)

private lemma boolLexLt_append_left :
    ∀ (p as bs : List Bool), BoolLexLt (p ++ as) (p ++ bs) ↔ BoolLexLt as bs
  | [], _, _ => Iff.rfl
  | _ :: p, as, bs =>
    ⟨fun h ↦ match h with | .cons h' => (boolLexLt_append_left p as bs).mp h',
      fun h ↦ .cons ((boolLexLt_append_left p as bs).mpr h)⟩

private inductive CoAssocSide : Type | lhs | rhs

private def CoAssocSide.mol {α : Type u} : CoAssocSide → Mol α 1 3
  | .lhs => coAssocLHS
  | .rhs => coAssocRHS

private def CoAssocSide.code3 : CoAssocSide → Fin 3 → List Bool
  | .lhs, 0 => [false, false]
  | .lhs, 1 => [false, true]
  | .lhs, 2 => [true]
  | .rhs, 0 => [false]
  | .rhs, 1 => [true, false]
  | .rhs, 2 => [true, true]

private lemma CoAssocSide.code3_nonempty (s : CoAssocSide) (k : Fin 3) :
    0 < (s.code3 k).length := by
  cases s <;> fin_cases k <;> decide

private lemma CoAssocSide.code3_mono (s₁ s₂ : CoAssocSide) {k₁ k₂ : Fin 3} (hne : k₁ ≠ k₂)
    {t₁ t₂ t₁' t₂' : List Bool}
    (h : BoolLexLt (s₁.code3 k₁ ++ t₁) (s₁.code3 k₂ ++ t₂)) :
    BoolLexLt (s₂.code3 k₁ ++ t₁') (s₂.code3 k₂ ++ t₂') := by
  have hf : ∀ {x y}, BoolLexLt (true :: x) (false :: y) → False := fun h ↦ by cases h
  have hff : ∀ {x y}, BoolLexLt (false :: true :: x) (false :: false :: y) → False := by
    intro _ _ h; cases h with | cons h' => cases h'
  have htt : ∀ {x y}, BoolLexLt (true :: true :: x) (true :: false :: y) → False := by
    intro _ _ h; cases h with | cons h' => cases h'
  cases s₁ <;> cases s₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
    simp only [CoAssocSide.code3, List.cons_append, List.nil_append] at h ⊢
  all_goals first
    | exact absurd rfl hne
    | exact BoolLexLt.diff
    | exact BoolLexLt.cons BoolLexLt.diff
    | exact False.elim (hf h)
    | exact False.elim (hff h)
    | exact False.elim (htt h)

private lemma comp_wire_inl_of_node {α : Type u} {a m b : ℕ}
    (A : Mol α a m) (B : Mol α m b) {i : Fin a} {qA : NodeInPort A.node}
    (hq : A.wire (.inl i) = .inr qA) :
    (comp A B).wire (.inl i) = .inr (tensorInEquiv A B (.inl qA)) := by
  let N := relabelMol (Equiv.refl (Fin (a + m))) (finAddCommEquiv m b) (tensor A B)
  refine (traceEquiv_apply_eq_iff (traceRawWire m N) (.inl i) _).mpr (TracePath.base ?_)
  change tracePortEquiv b m (((finAddCommEquiv m b).sumCongr (Equiv.refl _))
    ((tensor A B).wire (.inl (finSumFinEquiv (.inl i))))) = _
  rw [tensor_wire_inl_inl, hq]; rfl

private lemma comp_wire_step_l {α : Type u} {a m b : ℕ}
    (A : Mol α a m) (B : Mol α m b) {pA : NodeOutPort A.node} {l : Fin m}
    (hp : A.wire (.inr pA) = .inl l) :
    traceRawWire m (relabelMol (Equiv.refl (Fin (a + m))) (finAddCommEquiv m b) (tensor A B))
      (.inl (.inr (tensorOutEquiv A B (.inl pA)))) = .inr l := by
  change tracePortEquiv b m (((finAddCommEquiv m b).sumCongr (Equiv.refl _))
    ((tensor A B).wire (.inr (tensorOutEquiv A B (.inl pA))))) = .inr l
  rw [tensor_wire_inr_inl, hp]
  change tracePortEquiv b m (.inl (finAddCommEquiv m b (finSumFinEquiv (.inl l)))) = .inr l
  rw [finAddCommEquiv_inl]; erw [tracePortEquiv_inl_inr]

private lemma comp_wire_internal_step {α : Type u} {a m b : ℕ}
    (A : Mol α a m) (B : Mol α m b) {pA : NodeOutPort A.node} {l : Fin m}
    {qB : NodeInPort B.node} (hp : A.wire (.inr pA) = .inl l) (hq : B.wire (.inl l) = .inr qB) :
    (comp A B).wire (.inr (tensorOutEquiv A B (.inl pA))) =
      .inr (tensorInEquiv A B (.inr qB)) := by
  refine (traceEquiv_apply_eq_iff _ _ _).mpr (TracePath.step (comp_wire_step_l A B hp)
    (TracePath.base ?_))
  change tracePortEquiv b m (((finAddCommEquiv m b).sumCongr (Equiv.refl _))
    ((tensor A B).wire (.inl (finSumFinEquiv (.inr l))))) = _
  rw [tensor_wire_inl_inr, hq]; rfl

private lemma comp_wire_exit_left {α : Type u} {a m b : ℕ}
    (A : Mol α a m) (B : Mol α m b) {pA : NodeOutPort A.node} {l : Fin m} {o : Fin b}
    (hp : A.wire (.inr pA) = .inl l) (hq : B.wire (.inl l) = .inl o) :
    (comp A B).wire (.inr (tensorOutEquiv A B (.inl pA))) = .inl o := by
  refine (traceEquiv_apply_eq_iff _ _ _).mpr (TracePath.step (comp_wire_step_l A B hp)
    (TracePath.base ?_))
  change tracePortEquiv b m (((finAddCommEquiv m b).sumCongr (Equiv.refl _))
    ((tensor A B).wire (.inl (finSumFinEquiv (.inr l))))) = .inl (.inl o)
  rw [tensor_wire_inl_inr, hq]
  change tracePortEquiv b m (.inl (finAddCommEquiv m b (finSumFinEquiv (.inr o)))) = .inl (.inl o)
  rw [finAddCommEquiv_inr]; erw [tracePortEquiv_inl_inl]

private lemma comp_wire_exit_right {α : Type u} {a m b : ℕ}
    (A : Mol α a m) (B : Mol α m b) {pB : NodeOutPort B.node} {o : Fin b}
    (hq : B.wire (.inr pB) = .inl o) :
    (comp A B).wire (.inr (tensorOutEquiv A B (.inr pB))) = .inl o := by
  refine (traceEquiv_apply_eq_iff _ _ _).mpr (TracePath.base ?_)
  change tracePortEquiv b m (((finAddCommEquiv m b).sumCongr (Equiv.refl _))
    ((tensor A B).wire (.inr (tensorOutEquiv A B (.inr pB))))) = .inl (.inl o)
  rw [tensor_wire_inr_inr, hq]
  change tracePortEquiv b m (.inl (finAddCommEquiv m b (finSumFinEquiv (.inr o)))) = .inl (.inl o)
  rw [finAddCommEquiv_inr]; erw [tracePortEquiv_inl_inl]

private lemma CoAssocSide.node_eq {α : Type u} :
    ∀ (s : CoAssocSide) (v : Fin (s.mol (α := α)).numNodes), (s.mol (α := α)).node v = .fanOut
  | .lhs, v => by fin_cases v <;> rfl
  | .rhs, v => by fin_cases v <;> rfl

private def CoAssocSide.rootIn {α : Type u} (s : CoAssocSide) :
    NodeInPort (s.mol (α := α)).node :=
  match s with
  | .lhs => ⟨⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.zero_lt_one⟩⟩
  | .rhs => ⟨⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.zero_lt_one⟩⟩

private def CoAssocSide.exitPort {α : Type u} (s : CoAssocSide) (k : Fin 3) :
    NodeOutPort (s.mol (α := α)).node :=
  match s, k with
  | .lhs, ⟨0, _⟩ => ⟨⟨1, Nat.one_lt_two⟩, ⟨0, Nat.zero_lt_two⟩⟩
  | .lhs, ⟨1, _⟩ => ⟨⟨1, Nat.one_lt_two⟩, ⟨1, Nat.one_lt_two⟩⟩
  | .lhs, ⟨2, _⟩ => ⟨⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩⟩
  | .rhs, ⟨0, _⟩ => ⟨⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.zero_lt_two⟩⟩
  | .rhs, ⟨1, _⟩ => ⟨⟨1, Nat.one_lt_two⟩, ⟨0, Nat.zero_lt_two⟩⟩
  | .rhs, ⟨2, _⟩ => ⟨⟨1, Nat.one_lt_two⟩, ⟨1, Nat.one_lt_two⟩⟩

private lemma CoAssocSide.wire_inl {α : Type u} (s : CoAssocSide) :
    (s.mol (α := α)).wire (.inl 0) = .inr s.rootIn := by
  cases s
  · exact (comp_wire_inl_of_node (fanOutNode (α := α)) (tensor fanOutNode idWire) rfl).trans
      (congrArg Sum.inr (sigma_fin_ext rfl rfl))
  · exact (comp_wire_inl_of_node (fanOutNode (α := α)) (tensor idWire fanOutNode) rfl).trans
      (congrArg Sum.inr (sigma_fin_ext rfl rfl))

private lemma CoAssocSide.wire_exit {α : Type u} (s : CoAssocSide) (k : Fin 3) :
    (s.mol (α := α)).wire (.inr (s.exitPort k)) = .inl k := by
  let p₀ : NodeOutPort (fanOutNode (α := α)).node := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩
  let p₁ : NodeOutPort (fanOutNode (α := α)).node := ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩
  have hlhs :
      (tensor (fanOutNode (α := α)) idWire).wire (.inl (finSumFinEquiv (.inr (0 : Fin 1)))) =
      .inl 2 := by
    rw [tensor_wire_inl_inr]; exact congrArg Sum.inl (by decide)
  have hrhs :
      (tensor (idWire (α := α)) fanOutNode).wire (.inl (finSumFinEquiv (.inl (0 : Fin 1)))) =
      .inl 0 := by
    rw [tensor_wire_inl_inl]; exact congrArg Sum.inl (by decide)
  cases s <;> fin_cases k
  · exact (congrArg (coAssocLHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
      (comp_wire_exit_right (fanOutNode (α := α)) (tensor fanOutNode idWire)
        (pB := tensorOutEquiv fanOutNode idWire (.inl p₀)) (o := 0)
        (by rw [tensor_wire_inr_inl]; exact congrArg Sum.inl (Fin.ext rfl)))
  · exact (congrArg (coAssocLHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
      (comp_wire_exit_right (fanOutNode (α := α)) (tensor fanOutNode idWire)
        (pB := tensorOutEquiv fanOutNode idWire (.inl p₁)) (o := 1)
        (by rw [tensor_wire_inr_inl]; exact congrArg Sum.inl (Fin.ext rfl)))
  · exact (congrArg (coAssocLHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
      (comp_wire_exit_left (fanOutNode (α := α)) (tensor fanOutNode idWire)
        (pA := p₁) (l := 1) (o := 2) rfl
        (by rw [show (1 : Fin 2) = finSumFinEquiv (m := 1) (n := 1) (.inr 0) from by decide]
            exact hlhs))
  · exact (congrArg (coAssocRHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
      (comp_wire_exit_left (fanOutNode (α := α)) (tensor idWire fanOutNode)
        (pA := p₀) (l := 0) (o := 0) rfl
        (by rw [show (0 : Fin 2) = finSumFinEquiv (m := 1) (n := 1) (.inl 0) from by decide]
            exact hrhs))
  · exact (congrArg (coAssocRHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
      (comp_wire_exit_right (fanOutNode (α := α)) (tensor idWire fanOutNode)
        (pB := tensorOutEquiv idWire fanOutNode (.inr p₀)) (o := 1)
        (by rw [tensor_wire_inr_inr]; exact congrArg Sum.inl (Fin.ext rfl)))
  · exact (congrArg (coAssocRHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
      (comp_wire_exit_right (fanOutNode (α := α)) (tensor idWire fanOutNode)
        (pB := tensorOutEquiv idWire fanOutNode (.inr p₁)) (o := 2)
        (by rw [tensor_wire_inr_inr]; exact congrArg Sum.inl (Fin.ext rfl)))

private lemma coAssocLHS_wire_mid {α : Type u} :
    (coAssocLHS (α := α)).wire (.inr ⟨⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.zero_lt_two⟩⟩) =
      .inr ⟨⟨1, Nat.one_lt_two⟩, ⟨0, Nat.zero_lt_one⟩⟩ := by
  let p₀ : NodeOutPort (fanOutNode (α := α)).node := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩
  let q₀ : NodeInPort (fanOutNode (α := α)).node := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩
  have hq : (tensor (fanOutNode (α := α)) idWire).wire (.inl (0 : Fin 2)) =
      .inr (tensorInEquiv fanOutNode idWire (.inl q₀)) := by
    rw [show (0 : Fin 2) = finSumFinEquiv (m := 1) (n := 1) (.inl 0) from by decide,
      tensor_wire_inl_inl]
    rfl
  have hL :
      (⟨⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.zero_lt_two⟩⟩ : NodeOutPort (coAssocLHS (α := α)).node) =
      tensorOutEquiv fanOutNode (tensor fanOutNode idWire) (.inl p₀) := sigma_fin_ext rfl rfl
  have hR : tensorInEquiv fanOutNode (tensor fanOutNode idWire)
      (.inr (tensorInEquiv fanOutNode idWire (.inl q₀))) =
      (⟨⟨1, Nat.one_lt_two⟩, ⟨0, Nat.zero_lt_one⟩⟩ : NodeInPort (coAssocLHS (α := α)).node) :=
    sigma_fin_ext rfl rfl
  exact (congrArg (coAssocLHS (α := α)).wire (congrArg Sum.inr hL)).trans
    ((comp_wire_internal_step (fanOutNode (α := α)) (tensor fanOutNode idWire)
      (pA := p₀) (l := 0) rfl hq).trans (congrArg Sum.inr hR))

private lemma coAssocRHS_wire_mid {α : Type u} :
    (coAssocRHS (α := α)).wire (.inr ⟨⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩⟩) =
      .inr ⟨⟨1, Nat.one_lt_two⟩, ⟨0, Nat.zero_lt_one⟩⟩ := by
  let p₁ : NodeOutPort (fanOutNode (α := α)).node := ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩
  let q₀ : NodeInPort (fanOutNode (α := α)).node := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩
  have hq : (tensor (idWire (α := α)) fanOutNode).wire (.inl (1 : Fin 2)) =
      .inr (tensorInEquiv idWire fanOutNode (.inr q₀)) := by
    rw [show (1 : Fin 2) = finSumFinEquiv (m := 1) (n := 1) (.inr 0) from by decide,
      tensor_wire_inl_inr]
    rfl
  have hL :
      (⟨⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩⟩ : NodeOutPort (coAssocRHS (α := α)).node) =
      tensorOutEquiv fanOutNode (tensor idWire fanOutNode) (.inl p₁) := sigma_fin_ext rfl rfl
  have hR : tensorInEquiv fanOutNode (tensor idWire fanOutNode)
      (.inr (tensorInEquiv idWire fanOutNode (.inr q₀))) =
      (⟨⟨1, Nat.one_lt_two⟩, ⟨0, Nat.zero_lt_one⟩⟩ : NodeInPort (coAssocRHS (α := α)).node) :=
    sigma_fin_ext rfl rfl
  exact (congrArg (coAssocRHS (α := α)).wire (congrArg Sum.inr hL)).trans
    ((comp_wire_internal_step (fanOutNode (α := α)) (tensor idWire fanOutNode)
      (pA := p₁) (l := 1) rfl hq).trans (congrArg Sum.inr hR))

private def cIn0 : Fin (1 + 3) := finSumFinEquiv (.inl 0)
private def cHoleIn (n : ℕ) : Fin (n + 1) := finSumFinEquiv (.inr 0)
private def cHoleOut (k : Fin 3) : Fin (1 + 3) := finSumFinEquiv (.inr k)
private def cExtOut {n : ℕ} (j : Fin n) : Fin (n + 1) := finSumFinEquiv (.inl j)

private def phiOut {α : Type u} {n : ℕ} (C : Mol α (1 + 3) (n + 1)) (s : CoAssocSide) :
    (Fin (1 + 3) ⊕ NodeOutPort C.node) → (Fin 1 ⊕ NodeOutPort (plug C (s.mol (α := α))).node)
  | .inl idx =>
    match finSumFinEquiv.symm idx with
    | .inl i => .inl i
    | .inr k => .inr (tensorOutEquiv C s.mol (.inr (s.exitPort k)))
  | .inr pC => .inr (tensorOutEquiv C s.mol (.inl pC))

private def phiIn {α : Type u} {n : ℕ} (C : Mol α (1 + 3) (n + 1)) (s : CoAssocSide) :
    (Fin (n + 1) ⊕ NodeInPort C.node) → (Fin n ⊕ NodeInPort (plug C (s.mol (α := α))).node)
  | .inl idx =>
    match finSumFinEquiv.symm idx with
    | .inl j => .inl j
    | .inr _ => .inr (tensorInEquiv C s.mol (.inr s.rootIn))
  | .inr qC => .inr (tensorInEquiv C s.mol (.inl qC))

private lemma plug_wire_phiIn_symm {α : Type u} {n : ℕ} (C : Mol α (1 + 3) (n + 1))
    (s : CoAssocSide) (y : Fin (n + 1) ⊕ NodeInPort C.node) :
    (plug C (s.mol (α := α))).wire.symm (phiIn C s y) = phiOut C s (C.wire.symm y) := by
  apply (plug C (s.mol (α := α))).wire.symm_apply_eq.mpr
  symm
  let M := relabelMol (plugInEquiv 1 1 3) (finAddAssocEquiv n 1 3) (tensor C (s.mol (α := α)))
  have hstep_y : ∀ z : Fin (n + 1) ⊕ NodeInPort C.node, ∀ w,
      traceRawWire (1 + 3) M w = tracePortEquiv n (1 + 3)
        (((finAddAssocEquiv n 1 3).sumCongr (Equiv.refl _))
          (match z with
          | .inl o => .inl (finSumFinEquiv (.inl o))
          | .inr q => .inr (tensorInEquiv C s.mol (.inl q)))) →
      TracePath (traceRawWire (1 + 3) M) w (phiIn C s z) := by
    intro z w hw
    rcases z with idx | qC
    · obtain ⟨j | l, rfl⟩ := finSumFinEquiv.surjective idx
      · refine TracePath.base (hw.trans ?_)
        change tracePortEquiv n (1 + 3)
          (.inl (finAddAssocEquiv n 1 3 (finSumFinEquiv (.inl (finSumFinEquiv (.inl j)))))) = _
        rw [finAddAssocEquiv_inl_inl]; erw [tracePortEquiv_inl_inl]; simp [phiIn]; rfl
      · have hl0 : l = 0 := Fin.ext (by omega); subst hl0
        have hw' : traceRawWire (1 + 3) M w = .inr (finSumFinEquiv (.inl 0)) := by
          refine hw.trans ?_
          change tracePortEquiv n (1 + 3)
            (.inl (finAddAssocEquiv n 1 3 (finSumFinEquiv (.inl (finSumFinEquiv (.inr 0)))))) = _
          rw [finAddAssocEquiv_inl_inr]; erw [tracePortEquiv_inl_inr]; rfl
        refine TracePath.step hw' (TracePath.base ?_)
        have hsrc : (plugInEquiv 1 1 3).symm (finSumFinEquiv (.inr (finSumFinEquiv (.inl 0)))) =
            finSumFinEquiv (.inr (0 : Fin 1)) :=
          (Equiv.symm_apply_eq _).mpr (plugInEquiv_inr 1 1 3 0).symm
        change tracePortEquiv n (1 + 3) (((finAddAssocEquiv n 1 3).sumCongr (Equiv.refl _))
          ((tensor C s.mol).wire (.inl ((plugInEquiv 1 1 3).symm _)))) =
          .inl (phiIn C s (.inl (finSumFinEquiv (.inr 0))))
        rw [hsrc, tensor_wire_inl_inr, s.wire_inl]; simp [phiIn]; rfl
    · exact TracePath.base hw
  refine (traceEquiv_apply_eq_iff (traceRawWire (1 + 3) M) _ _).mpr ?_
  have hc : C.wire (C.wire.symm y) = y := C.wire.apply_symm_apply y
  rcases hsrc : C.wire.symm y with idx | pC
  · obtain ⟨i | k, rfl⟩ := finSumFinEquiv.surjective idx
    · have hi0 : i = 0 := Fin.ext (by omega); subst hi0
      refine hstep_y y _ ?_
      have hs : (plugInEquiv 1 1 3).symm (finSumFinEquiv (.inl 0)) =
          finSumFinEquiv (.inl (finSumFinEquiv (.inl 0))) :=
        (Equiv.symm_apply_eq _).mpr (plugInEquiv_inl_inl 1 1 3 0).symm
      change tracePortEquiv n (1 + 3) (((finAddAssocEquiv n 1 3).sumCongr (Equiv.refl _))
        ((tensor C s.mol).wire
          (.inl ((plugInEquiv 1 1 3).symm (finSumFinEquiv (.inl 0)))))) = _
      rw [hs, tensor_wire_inl_inl, ← hsrc, hc]
      cases y <;> rfl
    · have hk_eq : phiOut C s (.inl (finSumFinEquiv (.inr k))) =
          .inr (tensorOutEquiv C s.mol (.inr (s.exitPort k))) := by simp [phiOut]
      have h1 : traceRawWire (1 + 3) M (.inl (phiOut C s (.inl (finSumFinEquiv (.inr k))))) =
          .inr (finSumFinEquiv (.inr k)) := by
        rw [hk_eq]
        change tracePortEquiv n (1 + 3) (((finAddAssocEquiv n 1 3).sumCongr (Equiv.refl _))
          ((tensor C s.mol).wire (.inr (tensorOutEquiv C s.mol (.inr (s.exitPort k)))))) = _
        rw [tensor_wire_inr_inr, s.wire_exit]
        change tracePortEquiv n (1 + 3)
          (.inl (finAddAssocEquiv n 1 3 (finSumFinEquiv (.inr k)))) = _
        rw [finAddAssocEquiv_inr]; erw [tracePortEquiv_inl_inr]; rfl
      refine TracePath.step h1 (hstep_y y _ ?_)
      have hs : (plugInEquiv 1 1 3).symm (finSumFinEquiv (.inr (finSumFinEquiv (.inr k)))) =
          finSumFinEquiv (.inl (finSumFinEquiv (.inr k))) :=
        (Equiv.symm_apply_eq _).mpr (plugInEquiv_inl_inr 1 1 3 k).symm
      change tracePortEquiv n (1 + 3) (((finAddAssocEquiv n 1 3).sumCongr (Equiv.refl _))
        ((tensor C s.mol).wire (.inl ((plugInEquiv 1 1 3).symm _)))) = _
      rw [hs, tensor_wire_inl_inl, ← hsrc, hc]
      cases y <;> rfl
  · refine hstep_y y _ ?_
    change tracePortEquiv n (1 + 3) (((finAddAssocEquiv n 1 3).sumCongr (Equiv.refl _))
      ((tensor C s.mol).wire (.inr (tensorOutEquiv C s.mol (.inl pC))))) = _
    rw [tensor_wire_inr_inl, ← hsrc, hc]
    cases y <;> rfl

private lemma plug_wire_internal_right {α : Type u} {n : ℕ} (C : Mol α (1 + 3) (n + 1))
    (s : CoAssocSide) {pL : NodeOutPort (s.mol (α := α)).node}
    {qL : NodeInPort (s.mol (α := α)).node} (h : (s.mol (α := α)).wire (.inr pL) = .inr qL) :
    (plug C (s.mol (α := α))).wire.symm (.inr (tensorInEquiv C s.mol (.inr qL))) =
      .inr (tensorOutEquiv C s.mol (.inr pL)) := by
  apply (plug C (s.mol (α := α))).wire.symm_apply_eq.mpr
  symm
  refine (traceEquiv_apply_eq_iff _ _ _).mpr (TracePath.base ?_)
  change tracePortEquiv n (1 + 3) (((finAddAssocEquiv n 1 3).sumCongr (Equiv.refl _))
    ((tensor C s.mol).wire (.inr (tensorOutEquiv C s.mol (.inr pL))))) = _
  rw [tensor_wire_inr_inr, h]; rfl

private inductive FanOutTok : Type
  | bit (b : Bool)
  | hole (k : Fin 3)
  deriving DecidableEq

private def tokCode (s : CoAssocSide) : FanOutTok → List Bool
  | .bit b => [b]
  | .hole k => s.code3 k

private def evalTok (s : CoAssocSide) : List FanOutTok → List Bool
  | [] => []
  | t :: ts => tokCode s t ++ evalTok s ts

private lemma evalTok_append (s : CoAssocSide) :
    ∀ ts₁ ts₂ : List FanOutTok, evalTok s (ts₁ ++ ts₂) = evalTok s ts₁ ++ evalTok s ts₂
  | [], _ => rfl
  | t :: ts₁, ts₂ => by simp [evalTok, evalTok_append s ts₁ ts₂, List.append_assoc]

private inductive HoleStep {α : Type u} {n : ℕ} (C : Mol α (1 + 3) (n + 1)) :
    (Fin (n + 1) ⊕ NodeInPort C.node) → FanOutTok → (Fin (n + 1) ⊕ NodeInPort C.node) → Prop
  | bit {w : Fin C.numNodes} (hw : C.node w = .fanOut) (j : Fin (C.node w).outArity) :
      HoleStep C (.inr ⟨w, ⟨0, by simp [hw]⟩⟩) (.bit (j.val == 1)) (C.wire (.inr ⟨w, j⟩))
  | hole (k : Fin 3) :
      HoleStep C (.inl (cHoleIn n)) (.hole k) (C.wire (.inl (cHoleOut k)))

private lemma holeStep_extOut_false {α : Type u} {n : ℕ} {C : Mol α (1 + 3) (n + 1)}
    {j : Fin n} {t : FanOutTok} {y : Fin (n + 1) ⊕ NodeInPort C.node}
    (hs : HoleStep C (.inl (cExtOut j)) t y) : False := by
  generalize hy : (Sum.inl (cExtOut j) : Fin (n + 1) ⊕ NodeInPort C.node) = y₀ at hs
  cases hs with
  | bit => cases hy
  | hole => cases finSumFinEquiv.injective (Sum.inl.inj hy)

private inductive HoleTrace {α : Type u} {n : ℕ} (C : Mol α (1 + 3) (n + 1)) :
    (Fin (n + 1) ⊕ NodeInPort C.node) → List FanOutTok → (Fin (n + 1) ⊕ NodeInPort C.node) → Prop
  | nil (y : Fin (n + 1) ⊕ NodeInPort C.node) : HoleTrace C y [] y
  | cons {y₀ y₁ y₂ : Fin (n + 1) ⊕ NodeInPort C.node} {t : FanOutTok} {ts : List FanOutTok}
      (hs : HoleStep C y₀ t y₁) (ht : HoleTrace C y₁ ts y₂) : HoleTrace C y₀ (t :: ts) y₂

private lemma HoleTrace.snoc {α : Type u} {n : ℕ} {C : Mol α (1 + 3) (n + 1)}
    {y₀ y₁ y₂ : Fin (n + 1) ⊕ NodeInPort C.node} {ts : List FanOutTok} {t : FanOutTok}
    (ht : HoleTrace C y₀ ts y₁) (hs : HoleStep C y₁ t y₂) :
    HoleTrace C y₀ (ts ++ [t]) y₂ := by
  induction ht with
  | nil _ => exact .cons hs (.nil _)
  | cons h0 _ ih => exact .cons h0 (ih hs)

private lemma holeTrace_mono {α : Type u} {n : ℕ} (C : Mol α (1 + 3) (n + 1))
    (s₁ s₂ : CoAssocSide) {j₁ j₂ : Fin n} :
    ∀ {y₀ : Fin (n + 1) ⊕ NodeInPort C.node} {ts₁ ts₂ : List FanOutTok},
      HoleTrace C y₀ ts₁ (.inl (cExtOut j₁)) →
      HoleTrace C y₀ ts₂ (.inl (cExtOut j₂)) →
      BoolLexLt (evalTok s₁ ts₁) (evalTok s₁ ts₂) →
      BoolLexLt (evalTok s₂ ts₁) (evalTok s₂ ts₂) := by
  intro y₀ ts₁ ts₂ ht₁ ht₂ hlt
  generalize hz₁ : (Sum.inl (cExtOut j₁) : Fin (n + 1) ⊕ NodeInPort C.node) = z₁ at ht₁
  induction ht₁ generalizing ts₂ with
  | nil _ =>
    cases ht₂ with
    | nil => cases hlt
    | cons hs₂ _ =>
      rw [← hz₁] at hs₂
      exact False.elim (holeStep_extOut_false hs₂)
  | cons hs₁ ht₁' ih =>
    cases ht₂ with
    | nil => exact False.elim (holeStep_extOut_false hs₁)
    | cons hs₂ ht₂' =>
      cases hs₁ with
      | @bit _ hw₁ jb₁ =>
        cases hs₂ with
        | @bit _ _ jb₂ =>
          by_cases hbe : (jb₁.val == 1) = (jb₂.val == 1)
          · have hjeq : jb₁ = jb₂ := by
              have hlt1 : jb₁.val < 2 := by simpa [hw₁] using jb₁.is_lt
              have hlt2 : jb₂.val < 2 := by simpa [hw₁] using jb₂.is_lt
              ext
              rcases jb₁ with ⟨a, _⟩; rcases jb₂ with ⟨b, _⟩
              have hbeq : a = 1 ↔ b = 1 := by simpa using hbe
              dsimp at hlt1 hlt2 ⊢; omega
            subst hjeq
            simp only [evalTok] at hlt ⊢
            exact (boolLexLt_append_left (tokCode s₂ (.bit (jb₁.val == 1))) _ _).mpr
              (ih ht₂'
                ((boolLexLt_append_left (tokCode s₁ (.bit (jb₁.val == 1))) _ _).mp hlt) hz₁)
          · cases h1 : jb₁.val == 1 <;> cases h2 : jb₂.val == 1
            · exact False.elim (hbe (h1.trans h2.symm))
            · simp only [evalTok, tokCode, List.cons_append, List.nil_append]
              exact BoolLexLt.diff
            · simp only [evalTok, tokCode, h1, h2, List.cons_append, List.nil_append] at hlt
              cases hlt
            · exact False.elim (hbe (h1.trans h2.symm))
      | hole k₁ =>
        cases hs₂ with
        | hole k₂ =>
          by_cases hk : k₁ = k₂
          · subst hk
            simp only [evalTok] at hlt ⊢
            exact (boolLexLt_append_left (tokCode s₂ (.hole k₁)) _ _).mpr
              (ih ht₂' ((boolLexLt_append_left (tokCode s₁ (.hole k₁)) _ _).mp hlt) hz₁)
          · simp only [evalTok, tokCode] at hlt ⊢
            exact CoAssocSide.code3_mono s₁ s₂ hk hlt

private lemma plug_fanOut_step {α : Type u} {n : ℕ} (C : Mol α (1 + 3) (n + 1))
    (s : CoAssocSide) {y : Fin n ⊕ NodeInPort (plug C (s.mol (α := α))).node}
    (u : Fin (s.mol (α := α)).numNodes) (j : Fin ((s.mol (α := α)).node u).outArity)
    (hw : (plug C (s.mol (α := α))).wire.symm y = .inr (tensorOutEquiv C s.mol (.inr ⟨u, j⟩)))
    {c : List Bool}
    (hc : RootFanOutCode (plug C (s.mol (α := α)))
      (.inr (tensorInEquiv C s.mol (.inr ⟨u, ⟨0, by simp [s.node_eq u]⟩⟩))) c) :
    RootFanOutCode (plug C (s.mol (α := α))) y (c ++ [j.val == 1]) := by
  have hnd : (plug C (s.mol (α := α))).node (finSumFinEquiv (.inr u)) = .fanOut := by
    change tensorNode C s.mol (finSumFinEquiv (.inr u)) = .fanOut
    rw [tensorNode_inr]; exact s.node_eq u
  let j' : Fin ((plug C (s.mol (α := α))).node (finSumFinEquiv (.inr u))).outArity :=
    Fin.cast (congrArg NodeKind.outArity (by rw [hnd, s.node_eq u])) j
  have hw' : (plug C (s.mol (α := α))).wire.symm y = .inr ⟨finSumFinEquiv (.inr u), j'⟩ :=
    hw.trans (congrArg Sum.inr (sigma_fin_ext rfl rfl))
  have hc' : RootFanOutCode (plug C (s.mol (α := α)))
      (.inr ⟨finSumFinEquiv (.inr u), ⟨0, by rw [hnd]; simp⟩⟩) c :=
    (congrArg (fun x ↦ RootFanOutCode (plug C (s.mol (α := α))) x c)
      (congrArg Sum.inr (sigma_fin_ext rfl rfl))).mp hc
  exact RootFanOutCode.fanOut hnd j' hw' hc'

private lemma plug_fanOut_inv {α : Type u} {n : ℕ} (C : Mol α (1 + 3) (n + 1))
    (s : CoAssocSide) {y : Fin n ⊕ NodeInPort (plug C (s.mol (α := α))).node}
    (u : Fin (s.mol (α := α)).numNodes) (j : Fin ((s.mol (α := α)).node u).outArity)
    (hw : (plug C (s.mol (α := α))).wire.symm y = .inr (tensorOutEquiv C s.mol (.inr ⟨u, j⟩)))
    {c : List Bool} (hc : RootFanOutCode (plug C (s.mol (α := α))) y c) :
    ∃ c' : List Bool,
      RootFanOutCode (plug C (s.mol (α := α)))
        (.inr (tensorInEquiv C s.mol (.inr ⟨u, ⟨0, by simp [s.node_eq u]⟩⟩))) c' ∧
        c = c' ++ [j.val == 1] := by
  have hnd : (plug C (s.mol (α := α))).node (finSumFinEquiv (.inr u)) = .fanOut := by
    change tensorNode C s.mol (finSumFinEquiv (.inr u)) = .fanOut
    rw [tensorNode_inr]; exact s.node_eq u
  let j' : Fin ((plug C (s.mol (α := α))).node (finSumFinEquiv (.inr u))).outArity :=
    Fin.cast (congrArg NodeKind.outArity (by rw [hnd, s.node_eq u])) j
  have hw' : (plug C (s.mol (α := α))).wire.symm y = .inr ⟨finSumFinEquiv (.inr u), j'⟩ :=
    hw.trans (congrArg Sum.inr (sigma_fin_ext rfl rfl))
  rcases rootFanOutCode_inv_inr hw' hc with ⟨_, c', hc', rfl⟩
  refine ⟨c', ?_, rfl⟩
  exact (congrArg (fun x ↦ RootFanOutCode (plug C (s.mol (α := α))) x c')
    (congrArg Sum.inr (sigma_fin_ext rfl rfl))).mp hc'

private lemma plug_coAssoc_step_code {α : Type u} {n : ℕ} (C : Mol α (1 + 3) (n + 1)) :
    ∀ (s : CoAssocSide) (k : Fin 3) {y : Fin n ⊕ NodeInPort (plug C (s.mol (α := α))).node},
      (plug C (s.mol (α := α))).wire.symm y =
        .inr (tensorOutEquiv C s.mol (.inr (s.exitPort k))) →
      ∀ {c : List Bool},
      RootFanOutCode (plug C (s.mol (α := α)))
        (.inr (tensorInEquiv C s.mol (.inr s.rootIn))) c →
      RootFanOutCode (plug C (s.mol (α := α))) y (c ++ s.code3 k)
  | .lhs, k, y, hy, c, hc => by
    let u0 : Fin (coAssocLHS (α := α)).numNodes := ⟨0, Nat.zero_lt_two⟩
    let u1 : Fin (coAssocLHS (α := α)).numNodes := ⟨1, Nat.one_lt_two⟩
    have h01 := plug_wire_internal_right C .lhs coAssocLHS_wire_mid
    have hs0 := plug_fanOut_step C .lhs u0 ⟨0, Nat.zero_lt_two⟩ h01 hc
    fin_cases k
    · simpa [CoAssocSide.code3, List.append_assoc] using
        plug_fanOut_step C .lhs u1 ⟨0, Nat.zero_lt_two⟩ hy hs0
    · simpa [CoAssocSide.code3, List.append_assoc] using
        plug_fanOut_step C .lhs u1 ⟨1, Nat.one_lt_two⟩ hy hs0
    · exact plug_fanOut_step C .lhs u0 ⟨1, Nat.one_lt_two⟩ hy hc
  | .rhs, k, y, hy, c, hc => by
    let u0 : Fin (coAssocRHS (α := α)).numNodes := ⟨0, Nat.zero_lt_two⟩
    let u1 : Fin (coAssocRHS (α := α)).numNodes := ⟨1, Nat.one_lt_two⟩
    have h01 := plug_wire_internal_right C .rhs coAssocRHS_wire_mid
    have hs1 := plug_fanOut_step C .rhs u0 ⟨1, Nat.one_lt_two⟩ h01 hc
    fin_cases k
    · exact plug_fanOut_step C .rhs u0 ⟨0, Nat.zero_lt_two⟩ hy hc
    · simpa [CoAssocSide.code3, List.append_assoc] using
        plug_fanOut_step C .rhs u1 ⟨0, Nat.zero_lt_two⟩ hy hs1
    · simpa [CoAssocSide.code3, List.append_assoc] using
        plug_fanOut_step C .rhs u1 ⟨1, Nat.one_lt_two⟩ hy hs1

private lemma plug_coAssoc_inv_code {α : Type u} {n : ℕ} (C : Mol α (1 + 3) (n + 1)) :
    ∀ (s : CoAssocSide) (k : Fin 3) {y : Fin n ⊕ NodeInPort (plug C (s.mol (α := α))).node},
      (plug C (s.mol (α := α))).wire.symm y =
        .inr (tensorOutEquiv C s.mol (.inr (s.exitPort k))) →
      ∀ {c : List Bool},
      RootFanOutCode (plug C (s.mol (α := α))) y c →
      ∃ c' : List Bool,
        RootFanOutCode (plug C (s.mol (α := α)))
          (.inr (tensorInEquiv C s.mol (.inr s.rootIn))) c' ∧ c = c' ++ s.code3 k
  | .lhs, k, y, hy, c, hc => by
    let u0 : Fin (coAssocLHS (α := α)).numNodes := ⟨0, Nat.zero_lt_two⟩
    let u1 : Fin (coAssocLHS (α := α)).numNodes := ⟨1, Nat.one_lt_two⟩
    have h01 := plug_wire_internal_right C .lhs coAssocLHS_wire_mid
    fin_cases k
    · rcases plug_fanOut_inv C .lhs u1 ⟨0, Nat.zero_lt_two⟩ hy hc with ⟨c₁, hc₁, rfl⟩
      rcases plug_fanOut_inv C .lhs u0 ⟨0, Nat.zero_lt_two⟩ h01 hc₁ with ⟨c₀, hc₀, rfl⟩
      exact ⟨c₀, hc₀, by simp [CoAssocSide.code3]⟩
    · rcases plug_fanOut_inv C .lhs u1 ⟨1, Nat.one_lt_two⟩ hy hc with ⟨c₁, hc₁, rfl⟩
      rcases plug_fanOut_inv C .lhs u0 ⟨0, Nat.zero_lt_two⟩ h01 hc₁ with ⟨c₀, hc₀, rfl⟩
      exact ⟨c₀, hc₀, by simp [CoAssocSide.code3]⟩
    · rcases plug_fanOut_inv C .lhs u0 ⟨1, Nat.one_lt_two⟩ hy hc with ⟨c₀, hc₀, rfl⟩
      exact ⟨c₀, hc₀, by simp [CoAssocSide.code3]⟩
  | .rhs, k, y, hy, c, hc => by
    let u0 : Fin (coAssocRHS (α := α)).numNodes := ⟨0, Nat.zero_lt_two⟩
    let u1 : Fin (coAssocRHS (α := α)).numNodes := ⟨1, Nat.one_lt_two⟩
    have h01 := plug_wire_internal_right C .rhs coAssocRHS_wire_mid
    fin_cases k
    · rcases plug_fanOut_inv C .rhs u0 ⟨0, Nat.zero_lt_two⟩ hy hc with ⟨c₀, hc₀, rfl⟩
      exact ⟨c₀, hc₀, by simp [CoAssocSide.code3]⟩
    · rcases plug_fanOut_inv C .rhs u1 ⟨0, Nat.zero_lt_two⟩ hy hc with ⟨c₁, hc₁, rfl⟩
      rcases plug_fanOut_inv C .rhs u0 ⟨1, Nat.one_lt_two⟩ h01 hc₁ with ⟨c₀, hc₀, rfl⟩
      exact ⟨c₀, hc₀, by simp [CoAssocSide.code3]⟩
    · rcases plug_fanOut_inv C .rhs u1 ⟨1, Nat.one_lt_two⟩ hy hc with ⟨c₁, hc₁, rfl⟩
      rcases plug_fanOut_inv C .rhs u0 ⟨1, Nat.one_lt_two⟩ h01 hc₁ with ⟨c₀, hc₀, rfl⟩
      exact ⟨c₀, hc₀, by simp [CoAssocSide.code3]⟩

private lemma holeTrace_to_rootFanOutCode {α : Type u} {n : ℕ} (C : Mol α (1 + 3) (n + 1))
    (s : CoAssocSide) {y₀ y : Fin (n + 1) ⊕ NodeInPort C.node} {ts : List FanOutTok}
    (ht : HoleTrace C y₀ ts y) :
    ∀ {c₀ : List Bool},
      RootFanOutCode (plug C (s.mol (α := α))) (phiIn C s y₀) c₀ →
      RootFanOutCode (plug C (s.mol (α := α))) (phiIn C s y) (c₀ ++ evalTok s ts) := by
  induction ht with
  | nil _ => intro c₀ hc; simpa [evalTok] using hc
  | @cons y₀ y₁ y₂ t ts' hs _ ih =>
    intro c₀ hc₀
    have hstep : RootFanOutCode (plug C (s.mol (α := α))) (phiIn C s y₁)
        (c₀ ++ tokCode s t) := by
      cases hs with
      | @bit w hw j =>
        have hnd : (plug C (s.mol (α := α))).node (finSumFinEquiv (.inl w)) = .fanOut := by
          change tensorNode C s.mol (finSumFinEquiv (.inl w)) = .fanOut
          rwa [tensorNode_inl]
        let j' : Fin ((plug C (s.mol (α := α))).node (finSumFinEquiv (.inl w))).outArity :=
          Fin.cast (congrArg NodeKind.outArity (by rw [hnd, hw])) j
        have hw' : (plug C (s.mol (α := α))).wire.symm (phiIn C s (C.wire (.inr ⟨w, j⟩))) =
            .inr ⟨finSumFinEquiv (.inl w), j'⟩ := by
          rw [plug_wire_phiIn_symm, C.wire.symm_apply_apply]
          exact congrArg Sum.inr (sigma_fin_ext rfl rfl)
        have hc₀' : RootFanOutCode (plug C (s.mol (α := α)))
            (.inr ⟨finSumFinEquiv (.inl w), ⟨0, by rw [hnd]; simp⟩⟩) c₀ :=
          (congrArg (fun x ↦ RootFanOutCode (plug C (s.mol (α := α))) x c₀)
            (congrArg Sum.inr (sigma_fin_ext rfl rfl))).mp hc₀
        exact RootFanOutCode.fanOut hnd j' hw' hc₀'
      | hole k =>
        have hw' : (plug C (s.mol (α := α))).wire.symm (phiIn C s (C.wire (.inl (cHoleOut k)))) =
            .inr (tensorOutEquiv C s.mol (.inr (s.exitPort k))) := by
          rw [plug_wire_phiIn_symm, C.wire.symm_apply_apply]; simp [phiOut, cHoleOut]
        have hc₀' : RootFanOutCode (plug C (s.mol (α := α)))
            (.inr (tensorInEquiv C s.mol (.inr s.rootIn))) c₀ := by
          simpa [phiIn, cHoleIn] using hc₀
        exact plug_coAssoc_step_code C s k hw' hc₀'
    simpa [evalTok, List.append_assoc] using ih hstep

private lemma rootFanOutCode_to_holeTrace {α : Type u} {n : ℕ} (C : Mol α (1 + 3) (n + 1))
    (s : CoAssocSide) :
    ∀ (m : ℕ) {c : List Bool} {y : Fin (n + 1) ⊕ NodeInPort C.node},
      c.length = m →
      RootFanOutCode (plug C (s.mol (α := α))) (phiIn C s y) c →
      ∃ ts : List FanOutTok, HoleTrace C (C.wire (.inl cIn0)) ts y ∧ c = evalTok s ts := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro c y hlen hc
    cases hsrc : C.wire.symm y with
    | inl idx =>
      obtain ⟨i | k, hik⟩ := finSumFinEquiv.surjective idx
      · have hi0 : i = 0 := Fin.ext (by omega); subst hi0
        have hsrc' : C.wire.symm y = .inl cIn0 := hsrc.trans (congrArg Sum.inl hik.symm)
        have hw : (plug C (s.mol (α := α))).wire.symm (phiIn C s y) = .inl 0 := by
          rw [plug_wire_phiIn_symm, hsrc']; simp [phiOut, cIn0]
        obtain rfl := rootFanOutCode_inv_inl hw hc
        have hy : y = C.wire (.inl cIn0) := C.wire.symm_apply_eq.mp hsrc'
        subst hy
        exact ⟨[], .nil _, rfl⟩
      · have hsrc' : C.wire.symm y = .inl (cHoleOut k) := hsrc.trans (congrArg Sum.inl hik.symm)
        have hw : (plug C (s.mol (α := α))).wire.symm (phiIn C s y) =
            .inr (tensorOutEquiv C s.mol (.inr (s.exitPort k))) := by
          rw [plug_wire_phiIn_symm, hsrc']; simp [phiOut, cHoleOut]
        rcases plug_coAssoc_inv_code C s k hw hc with ⟨c₀, hc₀, rfl⟩
        have hlt : c₀.length < m := by
          have := s.code3_nonempty k; rw [← hlen, List.length_append]; omega
        have hc₀' : RootFanOutCode (plug C (s.mol (α := α)))
            (phiIn C s (.inl (cHoleIn n))) c₀ := by
          simpa [phiIn, cHoleIn] using hc₀
        rcases ih c₀.length hlt rfl hc₀' with ⟨ts₀, hts₀, hcs₀⟩
        have hy : y = C.wire (.inl (cHoleOut k)) := C.wire.symm_apply_eq.mp hsrc'
        refine ⟨ts₀ ++ [.hole k], hts₀.snoc (hy ▸ HoleStep.hole k), ?_⟩
        simp [evalTok_append, evalTok, tokCode, hcs₀]
    | inr pC =>
      rcases pC with ⟨w, j⟩
      have hnd_eq : (plug C (s.mol (α := α))).node (finSumFinEquiv (.inl w)) = C.node w := by
        change tensorNode C s.mol (finSumFinEquiv (.inl w)) = C.node w
        exact tensorNode_inl C s.mol w
      let j' : Fin ((plug C (s.mol (α := α))).node (finSumFinEquiv (.inl w))).outArity :=
        Fin.cast (congrArg NodeKind.outArity hnd_eq.symm) j
      have hw : (plug C (s.mol (α := α))).wire.symm (phiIn C s y) =
          .inr ⟨finSumFinEquiv (.inl w), j'⟩ := by
        rw [plug_wire_phiIn_symm, hsrc]; exact congrArg Sum.inr (sigma_fin_ext rfl rfl)
      rcases rootFanOutCode_inv_inr hw hc with ⟨hv, c₀, hc₀, rfl⟩
      have hw_fan : C.node w = .fanOut := hnd_eq.symm.trans hv
      have hlt : c₀.length < m := by rw [← hlen, List.length_append]; simp
      have hc₀' : RootFanOutCode (plug C (s.mol (α := α)))
          (phiIn C s (.inr ⟨w, ⟨0, by rw [hw_fan]; simp⟩⟩)) c₀ :=
        (congrArg (fun x ↦ RootFanOutCode (plug C (s.mol (α := α))) x c₀)
          (congrArg Sum.inr (sigma_fin_ext rfl rfl))).mp hc₀
      rcases ih c₀.length hlt rfl hc₀' with ⟨ts₀, hts₀, hcs₀⟩
      have hy : y = C.wire (.inr ⟨w, j⟩) := C.wire.symm_apply_eq.mp hsrc
      have hjval : j'.val = j.val := rfl
      refine ⟨ts₀ ++ [.bit (j.val == 1)], hts₀.snoc (hy ▸ HoleStep.bit hw_fan j), ?_⟩
      simp [evalTok_append, evalTok, tokCode, hcs₀, hjval]

private lemma plug_coAssoc_preserves_lex {α : Type u} {n : ℕ} (C : Mol α (1 + 3) (n + 1))
    (s₁ s₂ : CoAssocSide) {j₁ j₂ : Fin n} {c₁ c₂ : List Bool}
    (h₁ : RootFanOutCode (plug C (s₁.mol (α := α))) (.inl j₁) c₁)
    (h₂ : RootFanOutCode (plug C (s₁.mol (α := α))) (.inl j₂) c₂)
    (hlt : BoolLexLt c₁ c₂) :
    ∃ c₁' c₂' : List Bool,
      RootFanOutCode (plug C (s₂.mol (α := α))) (.inl j₁) c₁' ∧
      RootFanOutCode (plug C (s₂.mol (α := α))) (.inl j₂) c₂' ∧
      BoolLexLt c₁' c₂' := by
  have hphi : ∀ s (j : Fin n), phiIn C s (.inl (cExtOut j)) = .inl j := fun s j ↦ by
    simp [phiIn, cExtOut]
  rw [← hphi s₁ j₁] at h₁
  rw [← hphi s₁ j₂] at h₂
  rcases rootFanOutCode_to_holeTrace C s₁ c₁.length rfl h₁ with ⟨ts₁, hts₁, rfl⟩
  rcases rootFanOutCode_to_holeTrace C s₁ c₂.length rfl h₂ with ⟨ts₂, hts₂, rfl⟩
  have hroot : ∀ s, RootFanOutCode (plug C (s.mol (α := α)))
      (phiIn C s (C.wire (.inl cIn0))) [] := fun s ↦
    RootFanOutCode.root
      (by rw [plug_wire_phiIn_symm, C.wire.symm_apply_apply]; simp [phiOut, cIn0])
  refine ⟨evalTok s₂ ts₁, evalTok s₂ ts₂, ?_, ?_, holeTrace_mono C s₁ s₂ hts₁ hts₂ hlt⟩
  · rw [← hphi s₂ j₁]; exact holeTrace_to_rootFanOutCode C s₂ hts₁ (hroot s₂)
  · rw [← hphi s₂ j₂]; exact holeTrace_to_rootFanOutCode C s₂ hts₂ (hroot s₂)

private lemma coAssocReduces_preserves_lex {α : Type u} {n : ℕ} {M₁ M₂ : Mol α 1 n}
    (hred : CoAssocReduces M₁ M₂) {j₁ j₂ : Fin n} {c₁ c₂ : List Bool}
    (h₁ : RootFanOutCode M₁ (.inl j₁) c₁) (h₂ : RootFanOutCode M₁ (.inl j₂) c₂)
    (hlt : BoolLexLt c₁ c₂) :
    ∃ c₁' c₂' : List Bool,
      RootFanOutCode M₂ (.inl j₁) c₁' ∧ RootFanOutCode M₂ (.inl j₂) c₂' ∧ BoolLexLt c₁' c₂' := by
  induction hred generalizing c₁ c₂ with
  | refl => exact ⟨c₁, c₂, h₁, h₂, hlt⟩
  | tail _ hstep ih =>
    obtain ⟨d₁, d₂, hd₁, hd₂, hdlt⟩ := ih h₁ h₂ hlt
    rcases hstep with hiso | ⟨C, hi1, hi2⟩ | ⟨C, hi1, hi2⟩
    · exact ⟨d₁, d₂, hd₁.molIso_inl hiso, hd₂.molIso_inl hiso, hdlt⟩
    · obtain ⟨c₁', c₂', h₁', h₂', hlt'⟩ := plug_coAssoc_preserves_lex C .lhs .rhs
        (hd₁.molIso_inl hi1) (hd₂.molIso_inl hi1) hdlt
      exact ⟨c₁', c₂', h₁'.molIso_inl hi2.symm, h₂'.molIso_inl hi2.symm, hlt'⟩
    · obtain ⟨c₁', c₂', h₁', h₂', hlt'⟩ := plug_coAssoc_preserves_lex C .rhs .lhs
        (hd₁.molIso_inl hi1) (hd₂.molIso_inl hi1) hdlt
      exact ⟨c₁', c₂', h₁'.molIso_inl hi2.symm, h₂'.molIso_inl hi2.symm, hlt'⟩

private lemma disentangleRHS_rootFanOutCodes {α : Type u} :
    RootFanOutCode (disentangleRHS (α := α)) (.inl 1) [false, true] ∧
    RootFanOutCode (disentangleRHS (α := α)) (.inl 2) [true, false] := by
  let p₀ : NodeOutPort (fanOutNode (α := α)).node := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩
  let p₁ : NodeOutPort (fanOutNode (α := α)).node := ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩
  let q₀ : NodeInPort (fanOutNode (α := α)).node := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩
  let v0 : Fin (disentangleRHS (α := α)).numNodes := ⟨0, Nat.zero_lt_succ 2⟩
  let v1 : Fin (disentangleRHS (α := α)).numNodes := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let v2 : Fin (disentangleRHS (α := α)).numNodes := ⟨2, Nat.lt_succ_self 2⟩
  have hnd : ∀ v : Fin (disentangleRHS (α := α)).numNodes,
      (disentangleRHS (α := α)).node v = .fanOut := fun v ↦ by fin_cases v <;> rfl
  have hroot : (disentangleRHS (α := α)).wire.symm (.inr ⟨v0, ⟨0, by simp [hnd]⟩⟩) = .inl 0 := by
    apply (disentangleRHS (α := α)).wire.symm_apply_eq.mpr
    have hR : tensorInEquiv (fanOutNode (α := α)) (tensor fanOutNode fanOutNode) (.inl q₀) =
        (⟨v0, ⟨0, by simp [hnd]⟩⟩ : NodeInPort (disentangleRHS (α := α)).node) :=
      sigma_fin_ext rfl rfl
    exact ((comp_wire_inl_of_node (fanOutNode (α := α)) (tensor fanOutNode fanOutNode)
      (i := 0) (qA := q₀) rfl).trans (congrArg Sum.inr hR)).symm
  have hc0 := RootFanOutCode.root (M := disentangleRHS (α := α)) hroot
  have h01 : (disentangleRHS (α := α)).wire.symm (.inr ⟨v1, ⟨0, by simp [hnd]⟩⟩) =
      .inr ⟨v0, ⟨0, by simp [hnd]⟩⟩ := by
    apply (disentangleRHS (α := α)).wire.symm_apply_eq.mpr
    have hq : (tensor (fanOutNode (α := α)) fanOutNode).wire (.inl (0 : Fin 2)) =
        .inr (tensorInEquiv fanOutNode fanOutNode (.inl q₀)) := by
      rw [show (0 : Fin 2) = finSumFinEquiv (m := 1) (n := 1) (.inl 0) from by decide,
        tensor_wire_inl_inl]
      rfl
    have hL : (⟨v0, ⟨0, by simp [hnd]⟩⟩ : NodeOutPort (disentangleRHS (α := α)).node) =
        tensorOutEquiv fanOutNode (tensor fanOutNode fanOutNode) (.inl p₀) :=
      sigma_fin_ext rfl rfl
    have hR : tensorInEquiv fanOutNode (tensor fanOutNode fanOutNode)
        (.inr (tensorInEquiv fanOutNode fanOutNode (.inl q₀))) =
        (⟨v1, ⟨0, by simp [hnd]⟩⟩ : NodeInPort (disentangleRHS (α := α)).node) :=
      sigma_fin_ext rfl rfl
    exact ((congrArg (disentangleRHS (α := α)).wire (congrArg Sum.inr hL)).trans
      ((comp_wire_internal_step (fanOutNode (α := α)) (tensor fanOutNode fanOutNode)
        (pA := p₀) (l := 0) rfl hq).trans (congrArg Sum.inr hR))).symm
  have h02 : (disentangleRHS (α := α)).wire.symm (.inr ⟨v2, ⟨0, by simp [hnd]⟩⟩) =
      .inr ⟨v0, ⟨1, by simp [hnd]⟩⟩ := by
    apply (disentangleRHS (α := α)).wire.symm_apply_eq.mpr
    have hq : (tensor (fanOutNode (α := α)) fanOutNode).wire (.inl (1 : Fin 2)) =
        .inr (tensorInEquiv fanOutNode fanOutNode (.inr q₀)) := by
      rw [show (1 : Fin 2) = finSumFinEquiv (m := 1) (n := 1) (.inr 0) from by decide,
        tensor_wire_inl_inr]
      rfl
    have hL : (⟨v0, ⟨1, by simp [hnd]⟩⟩ : NodeOutPort (disentangleRHS (α := α)).node) =
        tensorOutEquiv fanOutNode (tensor fanOutNode fanOutNode) (.inl p₁) :=
      sigma_fin_ext rfl rfl
    have hR : tensorInEquiv fanOutNode (tensor fanOutNode fanOutNode)
        (.inr (tensorInEquiv fanOutNode fanOutNode (.inr q₀))) =
        (⟨v2, ⟨0, by simp [hnd]⟩⟩ : NodeInPort (disentangleRHS (α := α)).node) :=
      sigma_fin_ext rfl rfl
    exact ((congrArg (disentangleRHS (α := α)).wire (congrArg Sum.inr hL)).trans
      ((comp_wire_internal_step (fanOutNode (α := α)) (tensor fanOutNode fanOutNode)
        (pA := p₁) (l := 1) rfl hq).trans (congrArg Sum.inr hR))).symm
  have h1out : (disentangleRHS (α := α)).wire.symm (.inl 1) = .inr ⟨v1, ⟨1, by simp [hnd]⟩⟩ := by
    apply (disentangleRHS (α := α)).wire.symm_apply_eq.mpr
    have hL : (⟨v1, ⟨1, by simp [hnd]⟩⟩ : NodeOutPort (disentangleRHS (α := α)).node) =
        tensorOutEquiv fanOutNode (tensor fanOutNode fanOutNode)
          (.inr (tensorOutEquiv fanOutNode fanOutNode (.inl p₁))) :=
      sigma_fin_ext rfl rfl
    exact ((congrArg (disentangleRHS (α := α)).wire (congrArg Sum.inr hL)).trans
      (comp_wire_exit_right (fanOutNode (α := α)) (tensor fanOutNode fanOutNode)
        (pB := tensorOutEquiv fanOutNode fanOutNode (.inl p₁)) (o := 1)
        (by rw [tensor_wire_inr_inl]; exact congrArg Sum.inl (Fin.ext rfl)))).symm
  have h2out : (disentangleRHS (α := α)).wire.symm (.inl 2) = .inr ⟨v2, ⟨0, by simp [hnd]⟩⟩ := by
    apply (disentangleRHS (α := α)).wire.symm_apply_eq.mpr
    have hL : (⟨v2, ⟨0, by simp [hnd]⟩⟩ : NodeOutPort (disentangleRHS (α := α)).node) =
        tensorOutEquiv fanOutNode (tensor fanOutNode fanOutNode)
          (.inr (tensorOutEquiv fanOutNode fanOutNode (.inr p₀))) :=
      sigma_fin_ext rfl rfl
    exact ((congrArg (disentangleRHS (α := α)).wire (congrArg Sum.inr hL)).trans
      (comp_wire_exit_right (fanOutNode (α := α)) (tensor fanOutNode fanOutNode)
        (pB := tensorOutEquiv fanOutNode fanOutNode (.inr p₀)) (o := 2)
        (by rw [tensor_wire_inr_inr]; exact congrArg Sum.inl (Fin.ext rfl)))).symm
  exact ⟨RootFanOutCode.fanOut (hnd v1) ⟨1, by simp [hnd]⟩ h1out
      (RootFanOutCode.fanOut (hnd v0) ⟨0, by simp [hnd]⟩ h01 hc0),
    RootFanOutCode.fanOut (hnd v2) ⟨0, by simp [hnd]⟩ h2out
      (RootFanOutCode.fanOut (hnd v0) ⟨1, by simp [hnd]⟩ h02 hc0)⟩

private lemma disentangleLHS_rootFanOutCodes {α : Type u} :
    RootFanOutCode (disentangleLHS (α := α)) (.inl 2) [false, true] ∧
    RootFanOutCode (disentangleLHS (α := α)) (.inl 1) [true, false] := by
  have hiso : MolIso
      (relabelMol (Equiv.refl (Fin 1)) (swapMiddleEquiv 1 1 1 1) (disentangleRHS (α := α)))
      disentangleLHS :=
    (comp_permMol_right (disentangleRHS (α := α)) (swapMiddleEquiv 1 1 1 1)).symm
  rcases disentangleRHS_rootFanOutCodes (α := α) with ⟨hr1, hr2⟩
  have hl1 := (rootFanOutCode_relabelOut (swapMiddleEquiv 1 1 1 1) hr1).molIso_inl hiso
  have hl2 := (rootFanOutCode_relabelOut (swapMiddleEquiv 1 1 1 1) hr2).molIso_inl hiso
  have he1 : swapMiddleEquiv 1 1 1 1 1 = 2 := by decide
  have he2 : swapMiddleEquiv 1 1 1 1 2 = 1 := by decide
  change RootFanOutCode (disentangleLHS (α := α)) (.inl (swapMiddleEquiv 1 1 1 1 1)) _ at hl1
  change RootFanOutCode (disentangleLHS (α := α)) (.inl (swapMiddleEquiv 1 1 1 1 2)) _ at hl2
  rw [he1] at hl1; rw [he2] at hl2
  exact ⟨hl1, hl2⟩

/-- `DISENTANGLE` obstruction (`concrete_machine.tex:688`): local `CO-ASSOC` (`α±`) moves alone
cannot disentangle `disentangleLHS` into `disentangleRHS` because every `CoAssocOnlyStep` preserves
the lexicographic order of `RootFanOutCode` branch words on external outputs. -/
theorem coAssoc_cannot_disentangle {α : Type u} :
    ¬ CoAssocReduces (disentangleLHS (α := α)) disentangleRHS := by
  intro hred
  rcases disentangleLHS_rootFanOutCodes (α := α) with ⟨hl2, hl1⟩
  obtain ⟨c₁', c₂', hr2', hr1', hlt⟩ :=
    coAssocReduces_preserves_lex hred hl2 hl1 BoolLexLt.diff
  rcases disentangleRHS_rootFanOutCodes (α := α) with ⟨hr1, hr2⟩
  rw [hr2'.unique hr2, hr1'.unique hr1] at hlt
  cases hlt

end CoAssocCounterexample

section DupAppAndPropagators

/-- Self-applying `1 → 1` propagator `dupApp := comp fanOutNode appNode` (`bckw_7.jpg`,
`concrete_machine.tex:708–716`). -/
@[expose] def dupApp {α : Type u} : Mol α 1 1 :=
  comp fanOutNode appNode

/-- `dupApp` uses only pure essential CCM nodes. -/
@[simp]
theorem dupApp_isPure {α : Type u} : (dupApp (α := α)).IsPure :=
  comp_isPure fanOutNode_isPure appNode_isPure

/-- `dupApp` is a propagator (`bckw_7.jpg`, `concrete_machine.tex:708–716`):
`comp dupApp fanOutNode` reduces in `ForwardReduces` via one `δ₁⁺` move (`distAppPlus`) followed
by `forwardReduces_disentangle` (`4 α± + 1 χ⁺`) to `comp fanOutNode (tensor dupApp dupApp)`. -/
theorem dupApp_isPropagator {α : Type u} : IsPropagator (dupApp (α := α)) := by
  have h1 : MolIso (comp (dupApp (α := α)) fanOutNode) (comp fanOutNode distAppLHS) :=
    comp_assoc fanOutNode appNode fanOutNode
  have h2 : ForwardReduces (comp fanOutNode (distAppLHS (α := α))) (comp fanOutNode distAppRHS) :=
    (ForwardReduces.single (forwardMove_root (Enzyme.isForward_plus .distApp))).comp_right
      fanOutNode
  have h3 : MolIso (comp fanOutNode (distAppRHS (α := α)))
      (comp disentangleLHS (tensor appNode appNode)) :=
    (comp_congr (MolIso.refl fanOutNode)
      (comp_assoc (tensor fanOutNode fanOutNode) swapMiddleFour
        (tensor appNode appNode)).symm).trans
      ((comp_assoc fanOutNode (comp (tensor fanOutNode fanOutNode) swapMiddleFour)
        (tensor appNode appNode)).symm.trans
        (comp_congr (comp_assoc fanOutNode (tensor fanOutNode fanOutNode) swapMiddleFour).symm
          (MolIso.refl _)))
  have h4 : ForwardReduces (comp disentangleLHS (tensor (appNode (α := α)) appNode))
      (comp disentangleRHS (tensor appNode appNode)) :=
    forwardReduces_disentangle.comp_left (tensor appNode appNode)
  have h5 : MolIso (comp disentangleRHS (tensor (appNode (α := α)) appNode))
      (comp fanOutNode (tensor dupApp dupApp)) :=
    (comp_assoc fanOutNode (tensor fanOutNode fanOutNode) (tensor appNode appNode)).trans
      (comp_congr (MolIso.refl fanOutNode)
        (tensor_comp fanOutNode appNode fanOutNode appNode).symm)
  exact ((ForwardReduces.iso h1).trans (h2.congr_right h3)).trans (h4.congr_right h5)

/-- A propagator `P : Mol α 1 1` placed on the left of `m` parallel identity wires propagates
across `tensor fanOutNode (idMol m)`. -/
theorem tensor_id_isPropagator_left {α : Type u} {P : Mol α 1 1} (hP : IsPropagator P) (m : ℕ) :
    ForwardReduces
      (comp (tensor P (idMol m)) (tensor fanOutNode (idMol m)))
      (comp (tensor fanOutNode (idMol m)) (tensor (tensor P P) (idMol m))) := by
  have h1 : MolIso (comp (tensor P (idMol m)) (tensor fanOutNode (idMol m)))
      (tensor (comp P fanOutNode) (idMol m)) :=
    (tensor_comp P fanOutNode (idMol m) (idMol m)).symm.trans
      (tensor_congr (MolIso.refl _) (comp_id_left (idMol m)))
  have h2 : MolIso (tensor (comp fanOutNode (tensor P P)) (idMol m))
      (comp (tensor fanOutNode (idMol m)) (tensor (tensor P P) (idMol m))) :=
    (tensor_congr (MolIso.refl _) (comp_id_left (idMol m)).symm).trans
      (tensor_comp fanOutNode (tensor P P) (idMol m) (idMol m))
  exact ((ForwardReduces.iso h1).trans (hP.tensor_left (idMol m))).congr_right h2

/-- A propagator `P : Mol α 1 1` placed on the right of `m` parallel identity wires propagates
across `tensor (idMol m) fanOutNode`. -/
theorem tensor_id_isPropagator_right {α : Type u} {P : Mol α 1 1} (hP : IsPropagator P) (m : ℕ) :
    ForwardReduces
      (comp (tensor (idMol m) P) (tensor (idMol m) fanOutNode))
      (comp (tensor (idMol m) fanOutNode) (tensor (idMol m) (tensor P P))) := by
  have h1 : MolIso (comp (tensor (idMol m) P) (tensor (idMol m) fanOutNode))
      (tensor (idMol m) (comp P fanOutNode)) :=
    (tensor_comp (idMol m) (idMol m) P fanOutNode).symm.trans
      (tensor_congr (comp_id_left (idMol m)) (MolIso.refl _))
  have h2 : MolIso (tensor (idMol m) (comp fanOutNode (tensor P P)))
      (comp (tensor (idMol m) fanOutNode) (tensor (idMol m) (tensor P P))) :=
    (tensor_congr (comp_id_left (idMol m)).symm (MolIso.refl _)).trans
      (tensor_comp (idMol m) (idMol m) fanOutNode (tensor P P))
  exact ((ForwardReduces.iso h1).trans (hP.tensor_right (idMol m))).congr_right h2

/-- Binary tree of `fanOut` gates with `n` output leaves (`concrete_machine.tex:725`). -/
inductive FanOutTree : ℕ → Type
  /-- Single identity wire leaf (`1` output). -/
  | leaf : FanOutTree 1
  /-- Binary `fanOut` node branching into left and right subtrees. -/
  | branch {n₁ n₂ : ℕ} (left : FanOutTree n₁) (right : FanOutTree n₂) : FanOutTree (n₁ + n₂)

/-- Realizes a `FanOutTree n` as a `1 → n` CCM molecule built from `idWire` and `fanOutNode`. -/
@[expose] def FanOutTree.toMol {α : Type u} : {n : ℕ} → FanOutTree n → Mol α 1 n
  | _, .leaf => idWire
  | _, .branch l r => comp fanOutNode (tensor l.toMol r.toMol)

/-- Parallel replication of a `1 → 1` molecule `P` across the `n` leaves of a `FanOutTree n`. -/
@[expose] def FanOutTree.replicateMol {α : Type u} (P : Mol α 1 1) :
    {n : ℕ} → FanOutTree n → Mol α n n
  | _, .leaf => P
  | _, .branch l r => tensor (l.replicateMol P) (r.replicateMol P)

/-- Every `FanOutTree.toMol` molecule uses only pure essential CCM nodes. -/
@[simp]
theorem FanOutTree.toMol_isPure {α : Type u} :
    ∀ {n : ℕ} (t : FanOutTree n), (t.toMol (α := α)).IsPure
  | _, .leaf => idWire_isPure
  | _, .branch l r => comp_isPure fanOutNode_isPure (tensor_isPure l.toMol_isPure r.toMol_isPure)

/-- Any propagator `P : Mol α 1 1` propagates across an arbitrary binary tree of `fanOut` gates
(`concrete_machine.tex:725`, `bckw_8.jpg`). -/
theorem IsPropagator.fanOutTree {α : Type u} {P : Mol α 1 1} (hP : IsPropagator P) :
    ∀ {n : ℕ} (t : FanOutTree n),
      ForwardReduces (Papers.arxiv_1309_6914.comp P t.toMol)
        (Papers.arxiv_1309_6914.comp t.toMol (t.replicateMol P))
  | _, .leaf =>
    .iso ((comp_id_right P).trans (comp_id_left P).symm)
  | _, .branch l r =>
    have hstep1 : ForwardReduces
        (Papers.arxiv_1309_6914.comp P (Papers.arxiv_1309_6914.comp fanOutNode
          (tensor l.toMol r.toMol)))
        (Papers.arxiv_1309_6914.comp fanOutNode
          (tensor (Papers.arxiv_1309_6914.comp P l.toMol)
            (Papers.arxiv_1309_6914.comp P r.toMol))) :=
      ((ForwardReduces.iso (comp_assoc P fanOutNode (tensor l.toMol r.toMol)).symm).trans
        (hP.comp_left (tensor l.toMol r.toMol))).congr_right
        ((comp_assoc fanOutNode (tensor P P) (tensor l.toMol r.toMol)).trans
          (comp_congr (MolIso.refl fanOutNode) (tensor_comp P l.toMol P r.toMol).symm))
    have hstep2 : ForwardReduces
        (Papers.arxiv_1309_6914.comp fanOutNode
          (tensor (Papers.arxiv_1309_6914.comp P l.toMol)
            (Papers.arxiv_1309_6914.comp P r.toMol)))
        (Papers.arxiv_1309_6914.comp fanOutNode
          (tensor (Papers.arxiv_1309_6914.comp l.toMol (l.replicateMol P))
            (Papers.arxiv_1309_6914.comp r.toMol (r.replicateMol P)))) :=
      (ForwardReduces.tensor_both (hP.fanOutTree l) (hP.fanOutTree r)).comp_right fanOutNode
    hstep1.trans (hstep2.congr_right
      ((comp_congr (MolIso.refl fanOutNode)
        (tensor_comp l.toMol (l.replicateMol P) r.toMol (r.replicateMol P))).trans
        (comp_assoc fanOutNode (tensor l.toMol r.toMol)
          (tensor (l.replicateMol P) (r.replicateMol P))).symm))

end DupAppAndPropagators

end

end Papers.arxiv_1309_6914
