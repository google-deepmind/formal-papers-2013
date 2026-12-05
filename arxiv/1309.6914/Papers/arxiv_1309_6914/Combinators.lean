module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.DistPropagators
public import Papers.arxiv_1309_6914.MovesInvariants
public import PaperLib.Computability.TypeTheory.BCKWAlgebra

import Mathlib.Tactic.FinCases

/-!
# Combinator Molecules, Multipliers, Inert Cores, and Normal Forms

This module defines the $B, C, K, W', I, W$ and Church boolean molecules (Definition 4.1,
`bckw_2.jpg`, `bckw_1111.jpg`) of Marius Buliga, *Chemical concrete machine* (`arXiv:1309.6914v1`),
proves that `bMol`, `cMol`, and `kMol` are multipliers (`bckw_3.jpg`, `bckw_6.jpg`), and
establishes inert-core / normal-form / non-joinability invariants separating `kMol`, `falseMol`,
`bMol`, and `trace 1 absNode` under standard Lean axioms:

1. **Combinator molecules (`bMol`, `cMol`, `wPrimeMol`, `kMol`, `iMol`, `wMol`, `trueMol`,
   `falseMol`, `ifThenElseMol`)**:
   Faithful planar CCM encodings matching `bckw_2.jpg` and `bckw_1111.jpg`, with `wMol` derived
   from `bMol, cMol, kMol, wPrimeMol` via `BCKWAlgebra.selfAppToWComb`.
2. **Multipliers (`bMol_isMultiplier`, `cMol_isMultiplier`, `kMol_isMultiplier`)**:
   Derived from `trace_absLadder_isMultiplier`.
3. **Inert cores, normal forms, and non-joinability (`kMol_isNormalForm`, `falseMol_isNormalForm`,
   `bMol_isNormalForm`, `trace_absNode_isNormalForm`, `kMol_not_joinable_falseMol`,
   `kMol_not_joinable_bMol`)**:
   Establishes `Mol.IsInertCore`, `ReachesRoot`, `backRootPort`, `Relation.IsNormalForm`, and
   `ForwardGarbReduces` non-joinability.

## Main declarations

- `Papers.«arxiv-1309.6914».abs2Ladder`, `Papers.«arxiv-1309.6914».abs3Ladder`,
  `Papers.«arxiv-1309.6914».bMol`, `Papers.«arxiv-1309.6914».cMol`,
  `Papers.«arxiv-1309.6914».wPrimeMol`, `Papers.«arxiv-1309.6914».kMol`,
  `Papers.«arxiv-1309.6914».iMol`, `Papers.«arxiv-1309.6914».wMol`:
  combinator molecules (`bckw_2.jpg`).
- `Papers.«arxiv-1309.6914».trueMol`, `Papers.«arxiv-1309.6914».falseMol`,
  `Papers.«arxiv-1309.6914».ifThenElseMol`: Church boolean molecules (`bckw_1111.jpg`).
- `Papers.«arxiv-1309.6914».bMol_isMultiplier`, `Papers.«arxiv-1309.6914».cMol_isMultiplier`,
  `Papers.«arxiv-1309.6914».kMol_isMultiplier`: multiplier proofs (`bckw_3.jpg`, `bckw_6.jpg`).
- `Papers.«arxiv-1309.6914».bMol_isNormalForm`, `Papers.«arxiv-1309.6914».kMol_isNormalForm`,
  `Papers.«arxiv-1309.6914».falseMol_isNormalForm`,
  `Papers.«arxiv-1309.6914».trace_absNode_isNormalForm`,
  `Papers.«arxiv-1309.6914».kMol_not_joinable_falseMol`,
  `Papers.«arxiv-1309.6914».kMol_not_joinable_bMol`: normal-form and separation invariants.

## Source correspondence

- `concrete_machine.tex` (Section 4, lines 585–754,
  `bckw_2.jpg`, `bckw_3.jpg`, `bckw_6.jpg`, `bckw_1111.jpg`, Definition 4.1, Theorem 4.2):
  combinator encodings, multipliers, and non-collapse (`arXiv:1309.6914v1`).

## Formalization notes

- **`W'` vs. Curry's `W` (`bckw_2.jpg` row 3, `concrete_machine.tex:596`)**: `bckw_2.jpg` depicts
  `wPrimeMol` ($W' f x = f (x x)$) rather than Curry's `wMol` ($W f x = f x x$); the two are
  separated in `Universality.lean` using `trace_absNode_isInertCore`,
  `trace_absNode_backRootPort_one`, and `kMol_backRootPort_one`.
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section CombinatorMolecules

/-- Two-step nested abstraction ladder `Mol α 1 3`. -/
@[expose] def abs2Ladder {α : Type u} : Mol α 1 3 := comp absNode (tensor absNode idWire)

/-- Three-step nested abstraction ladder `Mol α 1 4`. -/
@[expose] def abs3Ladder {α : Type u} : Mol α 1 4 :=
  comp absNode (comp (tensor absNode idWire) (tensor absNode (idMol 2)))

/-- Composition combinator `B` (Definition 4.1, `bckw_2.jpg` row 1): `B f g x = f (g x)`. -/
@[expose] def bMol {α : Type u} : Mol α 0 1 :=
  trace 3 (comp (comp (tensor (idWire (α := α)) appNode : Mol α 3 2) appNode) abs3Ladder)

/-- Argument-flipping combinator `C` (Definition 4.1, `bckw_2.jpg` row 2):
`C f x y = (f y) x`. -/
@[expose] def cMol {α : Type u} : Mol α 0 1 :=
  trace 3 (comp (comp (tensor (idWire (α := α)) swapMol : Mol α 3 3)
    (comp (tensor (appNode (α := α)) idWire : Mol α 3 2) appNode)) abs3Ladder)

/-- Self-application duplicator `W'` (Definition 4.1, `bckw_2.jpg` row 3): `W' f x = f (x x)`. -/
@[expose] def wPrimeMol {α : Type u} : Mol α 0 1 :=
  trace 2 (comp (comp (tensor (idWire (α := α)) (comp fanOutNode appNode) : Mol α 2 2) appNode)
    abs2Ladder)

/-- Constant combinator `K` (Definition 4.1, `bckw_2.jpg` row 4): `K x y = x`. -/
@[expose] def kMol {α : Type u} : Mol α 0 1 :=
  trace 1 (comp (comp absNode (tensor idWire terminalNode)) absNode)

/-- Derived identity combinator `I = (C K) K`. -/
@[expose] def iMol {α : Type u} : Mol α 0 1 := appMol (appMol cMol kMol) kMol

/-- Derived Curry duplicator `W = B (C B (C C)) (B W' (C (C K K)))` (`W f x = f x x`). -/
@[expose] def wMol {α : Type u} : Mol α 0 1 :=
  @BCKWAlgebra.selfAppToWComb (Mol α 0 1) ⟨appMol⟩ bMol cMol kMol wPrimeMol

/-- Church boolean `TRUE = K` (`bckw_1111.jpg` row 1). -/
@[expose] def trueMol {α : Type u} : Mol α 0 1 := kMol

/-- Church boolean `FALSE` (`bckw_1111.jpg` row 2): `λx. λy. y`. -/
@[expose] def falseMol {α : Type u} : Mol α 0 1 :=
  comp (trace 1 absNode) (comp absNode (tensor idWire terminalNode))

/-- Church conditional `IFTHENELSE` (`bckw_1111.jpg` row 3): `λc. λa. λb. c a b`. -/
@[expose] def ifThenElseMol {α : Type u} : Mol α 0 1 :=
  trace 3 (comp (comp (tensor (appNode (α := α)) idWire : Mol α 3 2) appNode) abs3Ladder)

@[simp] lemma abs2Ladder_isPure {α : Type u} : (abs2Ladder (α := α)).IsPure :=
  comp_isPure absNode_isPure (tensor_isPure absNode_isPure idWire_isPure)

@[simp] lemma abs3Ladder_isPure {α : Type u} : (abs3Ladder (α := α)).IsPure :=
  comp_isPure absNode_isPure (comp_isPure (tensor_isPure absNode_isPure idWire_isPure)
    (tensor_isPure absNode_isPure (idMol_isPure 2)))

@[simp] lemma bMol_isPure {α : Type u} : (bMol (α := α)).IsPure :=
  (trace_isPure 3 _).mpr (comp_isPure (comp_isPure (tensor_isPure (idWire_isPure (α := α))
    appNode_isPure : (tensor (idWire (α := α)) appNode : Mol α 3 2).IsPure) appNode_isPure)
    abs3Ladder_isPure)

@[simp] lemma cMol_isPure {α : Type u} : (cMol (α := α)).IsPure :=
  (trace_isPure 3 _).mpr (comp_isPure (comp_isPure (tensor_isPure (idWire_isPure (α := α))
    swapMol_isPure : (tensor (idWire (α := α)) swapMol : Mol α 3 3).IsPure)
    (comp_isPure (tensor_isPure (appNode_isPure (α := α)) idWire_isPure :
      (tensor (appNode (α := α)) idWire : Mol α 3 2).IsPure) appNode_isPure)) abs3Ladder_isPure)

@[simp] lemma wPrimeMol_isPure {α : Type u} : (wPrimeMol (α := α)).IsPure :=
  (trace_isPure 2 _).mpr (comp_isPure (comp_isPure (tensor_isPure (idWire_isPure (α := α))
    (comp_isPure fanOutNode_isPure appNode_isPure) :
    (tensor (idWire (α := α)) (comp fanOutNode appNode) : Mol α 2 2).IsPure) appNode_isPure)
    abs2Ladder_isPure)

@[simp] lemma kMol_isPure {α : Type u} : (kMol (α := α)).IsPure :=
  (trace_isPure 1 _).mpr (comp_isPure (comp_isPure absNode_isPure
    (tensor_isPure idWire_isPure terminalNode_isPure)) absNode_isPure)

@[simp] lemma iMol_isPure {α : Type u} : (iMol (α := α)).IsPure :=
  appMol_isPure (appMol_isPure cMol_isPure kMol_isPure) kMol_isPure

@[simp] lemma wMol_isPure {α : Type u} : (wMol (α := α)).IsPure := by
  let inst : Mul (Mol α 0 1) := ⟨appMol⟩
  rw [wMol, @BCKWAlgebra.selfAppToWComb_def (Mol α 0 1) inst]
  have hm : ∀ {A D : Mol α 0 1}, A.IsPure → D.IsPure →
      (@HMul.hMul _ _ _ (@instHMul _ inst) A D).IsPure := fun hA hD ↦ appMol_isPure hA hD
  exact hm (hm bMol_isPure (hm (hm cMol_isPure bMol_isPure) (hm cMol_isPure cMol_isPure)))
    (hm (hm bMol_isPure wPrimeMol_isPure) (hm cMol_isPure (hm (hm cMol_isPure kMol_isPure)
      kMol_isPure)))

@[simp] lemma trueMol_isPure {α : Type u} : (trueMol (α := α)).IsPure := kMol_isPure

@[simp] lemma falseMol_isPure {α : Type u} : (falseMol (α := α)).IsPure :=
  comp_isPure ((trace_isPure 1 _).mpr absNode_isPure)
    (comp_isPure absNode_isPure (tensor_isPure idWire_isPure terminalNode_isPure))

@[simp] lemma ifThenElseMol_isPure {α : Type u} : (ifThenElseMol (α := α)).IsPure :=
  (trace_isPure 3 _).mpr (comp_isPure (comp_isPure (tensor_isPure (appNode_isPure (α := α))
    idWire_isPure : (tensor (appNode (α := α)) idWire : Mol α 3 2).IsPure) appNode_isPure)
    abs3Ladder_isPure)

end CombinatorMolecules

section CombinatorMultipliers

private lemma equiv_eq_refl {n : ℕ} (e : Fin n ≃ Fin n) (h : ∀ x, (e x).val = x.val) :
    e = Equiv.refl (Fin n) := Equiv.ext fun x ↦ Fin.ext (h x)

/-- `absLadder 2` is isomorphic to `abs2Ladder`. -/
theorem absLadder_two_iso_abs2Ladder {α : Type u} :
    MolIso (absLadder (α := α) 2) abs2Ladder :=
  comp_congr (MolIso.refl absNode) (tensor_congr ((comp_congr (MolIso.refl absNode)
    (tensor_idMol 1 1)).trans (comp_id_right absNode)) (MolIso.refl idWire))

/-- `absLadder 3` is isomorphic to `abs3Ladder`. -/
theorem absLadder_three_iso_abs3Ladder {α : Type u} :
    MolIso (absLadder (α := α) 3) abs3Ladder := by
  have hass := tensor_assoc (absNode (α := α)) idWire idWire
  rw [equiv_eq_refl _ (finAddAssocEquiv_val 1 1 1), equiv_eq_refl _ (finAddAssocEquiv_val 2 1 1),
    relabelMol_refl_eq] at hass
  have hten : MolIso (tensor (tensor (absNode (α := α)) idWire) idWire)
      (@tensor α 1 2 2 2 absNode (idMol 2)) :=
    MolIso.trans (M₂ := @tensor α 1 2 (1 + 1) (1 + 1) absNode (tensor idWire idWire)) hass
      (tensor_congr (MolIso.refl (absNode (α := α))) (tensor_idMol 1 1))
  have hc := comp_congr (MolIso.refl (tensor (absNode (α := α)) idWire)) hten
  have ht : MolIso (tensor (abs2Ladder (α := α)) idWire)
      (comp (tensor absNode idWire) (@tensor α 1 2 2 2 absNode (idMol 2))) :=
    (tensor_congr (MolIso.refl abs2Ladder) (comp_id_right idWire).symm).trans
      ((tensor_comp absNode (tensor absNode idWire) idWire idWire).trans hc)
  exact comp_congr (MolIso.refl absNode)
    ((tensor_congr absLadder_two_iso_abs2Ladder (MolIso.refl idWire)).trans ht)

/-- `bMol` is a multiplier (`bckw_3.jpg`). -/
theorem bMol_isMultiplier {α : Type u} : IsMultiplier (bMol (α := α)) := by
  let B := comp (tensor (idWire (α := α)) appNode : Mol α 3 2) appNode
  have hB : IsDistPropagator B :=
    (idWire_isDistPropagator.tensor appNode_isDistPropagator).comp appNode_isDistPropagator
  refine (trace_absLadder_isMultiplier B hB).of_molIso ?_
  rw [equiv_eq_refl (finCastEquiv (Nat.zero_add 3).symm) fun x ↦ by fin_cases x <;> rfl]
  exact trace_congr 3 ((relabelMol_refl _).trans
    (comp_congr (MolIso.refl B) absLadder_three_iso_abs3Ladder))

/-- `cMol` is a multiplier. -/
theorem cMol_isMultiplier {α : Type u} : IsMultiplier (cMol (α := α)) := by
  let C := comp (tensor (idWire (α := α)) swapMol : Mol α 3 3)
    (comp (tensor (appNode (α := α)) idWire : Mol α 3 2) appNode)
  have hC : IsDistPropagator C := (idWire_isDistPropagator.tensor swapMol_isDistPropagator).comp
    ((appNode_isDistPropagator.tensor idWire_isDistPropagator).comp appNode_isDistPropagator)
  refine (trace_absLadder_isMultiplier C hC).of_molIso ?_
  rw [equiv_eq_refl (finCastEquiv (Nat.zero_add 3).symm) fun x ↦ by fin_cases x <;> rfl]
  exact trace_congr 3 ((relabelMol_refl _).trans
    (comp_congr (MolIso.refl C) absLadder_three_iso_abs3Ladder))

/-- `kMol` is a multiplier (`bckw_6.jpg`). -/
theorem kMol_isMultiplier {α : Type u} : IsMultiplier (kMol (α := α)) := by
  have hl : MolIso (absLadder (α := α) 1) absNode :=
    (comp_congr (MolIso.refl absNode) (tensor_idMol 1 1)).trans (comp_id_right absNode)
  refine (trace_absLadder_isMultiplier absTerm absTerm_isPropagator.isDistPropagator).of_molIso ?_
  rw [equiv_eq_refl (finCastEquiv (Nat.zero_add 1).symm) fun x ↦ by fin_cases x; rfl]
  exact trace_congr 1 ((relabelMol_refl _).trans (comp_congr (MolIso.refl absTerm) hl))

end CombinatorMultipliers

section InertCoresAndNormalForms

private lemma kMol_wire_eq {α : Type u} :
    (kMol (α := α)).wire (.inr ⟨(0 : Fin 3), ⟨0, Nat.zero_lt_two⟩⟩) =
      .inr ⟨(2 : Fin 3), ⟨0, Nat.zero_lt_one⟩⟩ ∧
    (kMol (α := α)).wire (.inr ⟨(0 : Fin 3), ⟨1, Nat.one_lt_two⟩⟩) =
      .inr ⟨(1 : Fin 3), ⟨0, Nat.zero_lt_one⟩⟩ ∧
    (kMol (α := α)).wire (.inr ⟨(2 : Fin 3), ⟨0, Nat.zero_lt_two⟩⟩) = .inl 0 ∧
    (kMol (α := α)).wire (.inr ⟨(2 : Fin 3), ⟨1, Nat.one_lt_two⟩⟩) =
      .inr ⟨(0 : Fin 3), ⟨0, Nat.zero_lt_one⟩⟩ := ⟨rfl, rfl, rfl, rfl⟩

private lemma falseMol_wire_eq {α : Type u} :
    (falseMol (α := α)).wire (.inr ⟨(0 : Fin 3), ⟨0, Nat.zero_lt_two⟩⟩) =
      .inr ⟨(1 : Fin 3), ⟨0, Nat.zero_lt_one⟩⟩ ∧
    (falseMol (α := α)).wire (.inr ⟨(0 : Fin 3), ⟨1, Nat.one_lt_two⟩⟩) =
      .inr ⟨(0 : Fin 3), ⟨0, Nat.zero_lt_one⟩⟩ ∧
    (falseMol (α := α)).wire (.inr ⟨(1 : Fin 3), ⟨0, Nat.zero_lt_two⟩⟩) = .inl 0 ∧
    (falseMol (α := α)).wire (.inr ⟨(1 : Fin 3), ⟨1, Nat.one_lt_two⟩⟩) =
      .inr ⟨(2 : Fin 3), ⟨0, Nat.zero_lt_one⟩⟩ := ⟨rfl, rfl, rfl, rfl⟩

private lemma trace_absNode_wire_eq {α : Type u} :
    (trace 1 (absNode (α := α))).wire (.inr ⟨(0 : Fin 1), ⟨0, Nat.zero_lt_two⟩⟩) = .inl 0 ∧
    (trace 1 (absNode (α := α))).wire (.inr ⟨(0 : Fin 1), ⟨1, Nat.one_lt_two⟩⟩) =
      .inr ⟨(0 : Fin 1), ⟨0, Nat.zero_lt_one⟩⟩ := ⟨rfl, rfl⟩

private lemma wire_out0_of_val {α : Type u} {m n : ℕ} {M : Mol α m n}
    {v w : Fin M.numNodes} {hv : 0 < (M.node v).outArity} {hw : 0 < (M.node w).outArity}
    {y z : Fin n ⊕ NodeInPort M.node}
    (hy : M.wire (.inr ⟨w, ⟨0, hw⟩⟩) = y) (hz : M.wire (.inr ⟨v, ⟨0, hv⟩⟩) = z)
    (hvw : v.val = w.val) : y = z :=
  hy.symm.trans ((congrArg (fun p : NodeOutPort M.node ↦ M.wire (.inr p))
    (sigma_fin_ext (Fin.ext hvw.symm) rfl :
      (⟨w, ⟨0, hw⟩⟩ : NodeOutPort M.node) = ⟨v, ⟨0, hv⟩⟩)).trans hz)

/-- `kMol` is an inert `.abs`/`.terminal` core. -/
theorem kMol_isInertCore {α : Type u} : (kMol (α := α)).IsInertCore := by
  refine ⟨fun (v : Fin 3) ↦ by fin_cases v <;> [exact .inl rfl; exact .inr rfl; exact .inl rfl],
    fun (v : Fin 3) hv q hq ↦ ?_⟩
  fin_cases v
  · cases Sum.inr.inj (wire_out0_of_val (kMol_wire_eq (α := α)).1 hq rfl); rintro ⟨⟩
  · cases hv
  · cases wire_out0_of_val (kMol_wire_eq (α := α)).2.2.1 hq rfl

/-- Every non-`.terminal` node of `kMol` reaches external output `0`. -/
theorem kMol_reachesRoot {α : Type u} : ∀ v : Fin (kMol (α := α)).numNodes,
    (kMol (α := α)).node v ≠ .terminal → ReachesRoot kMol v := fun (v : Fin 3) hv ↦ by
  fin_cases v
  · exact .step (kMol_wire_eq (α := α)).1 (.root (kMol_wire_eq (α := α)).2.2.1)
  · exact absurd rfl hv
  · exact .root (kMol_wire_eq (α := α)).2.2.1

/-- `falseMol` is an inert `.abs`/`.terminal` core. -/
theorem falseMol_isInertCore {α : Type u} : (falseMol (α := α)).IsInertCore := by
  refine ⟨fun (v : Fin 3) ↦ by fin_cases v <;> [exact .inl rfl; exact .inl rfl; exact .inr rfl],
    fun (v : Fin 3) hv q hq ↦ ?_⟩
  fin_cases v
  · cases Sum.inr.inj (wire_out0_of_val (falseMol_wire_eq (α := α)).1 hq rfl); rintro ⟨⟩
  · cases wire_out0_of_val (falseMol_wire_eq (α := α)).2.2.1 hq rfl
  · cases hv

/-- Every non-`.terminal` node of `falseMol` reaches external output `0`. -/
theorem falseMol_reachesRoot {α : Type u} : ∀ v : Fin (falseMol (α := α)).numNodes,
    (falseMol (α := α)).node v ≠ .terminal → ReachesRoot falseMol v := fun (v : Fin 3) hv ↦ by
  fin_cases v
  · exact .step (falseMol_wire_eq (α := α)).1 (.root (falseMol_wire_eq (α := α)).2.2.1)
  · exact .root (falseMol_wire_eq (α := α)).2.2.1
  · exact absurd rfl hv

/-- `trace 1 absNode` (`λy. y`) is an inert `.abs`/`.terminal` core. -/
theorem trace_absNode_isInertCore {α : Type u} : (trace 1 (absNode (α := α))).IsInertCore := by
  refine ⟨fun (v : Fin 1) ↦ by fin_cases v; exact .inl rfl, fun (v : Fin 1) _ _ hq ↦ ?_⟩
  fin_cases v
  cases wire_out0_of_val (trace_absNode_wire_eq (α := α)).1 hq rfl

/-- Every node of `trace 1 absNode` reaches external output `0`. -/
theorem trace_absNode_reachesRoot {α : Type u} :
    ∀ v : Fin (trace 1 (absNode (α := α))).numNodes, ReachesRoot (trace 1 absNode) v :=
  fun (v : Fin 1) ↦ by fin_cases v; exact .root (trace_absNode_wire_eq (α := α)).1

private lemma backRootPort_step {α : Type u} {M : Mol α 0 1} {d : ℕ}
    {y : Fin 1 ⊕ NodeInPort M.node} {p : NodeOutPort M.node}
    (hw : M.wire (.inr p) = y) (h : 0 < (M.node p.1).inArity) :
    backRootPort M (d + 1) y = backRootPort M d (.inr ⟨p.1, ⟨0, h⟩⟩) := by
  have hb : backSourcePort M y = p := by
    change (match M.wire.symm y with | .inl i => Fin.elim0 i | .inr p => p) = p
    rw [M.wire.symm_apply_eq.mpr hw.symm]
  have hs : ∀ q : NodeOutPort M.node, q = p →
      (if h' : 0 < (M.node q.1).inArity then backRootPort M d (.inr ⟨q.1, ⟨0, h'⟩⟩) else none) =
      backRootPort M d (.inr ⟨p.1, ⟨0, h⟩⟩) := by rintro q rfl; split_ifs; rfl
  exact hs (backSourcePort M y) hb

private lemma backRootPort_zero {α : Type u} {M : Mol α 0 1}
    {y : Fin 1 ⊕ NodeInPort M.node} {p : NodeOutPort M.node} (hw : M.wire (.inr p) = y) :
    backRootPort M 0 y = some p.2.val :=
  congrArg (fun z : NodeOutPort M.node ↦ some z.2.val) <| by
    change (match M.wire.symm y with | .inl i => Fin.elim0 i | .inr p => p) = p
    rw [M.wire.symm_apply_eq.mpr hw.symm]

/-- Depth-1 backward root-spine port index of `kMol` is `0`. -/
theorem kMol_backRootPort_one {α : Type u} :
    backRootPort (kMol (α := α)) 1 (.inl 0) = some 0 := by
  rw [backRootPort_step (kMol_wire_eq (α := α)).2.2.1 Nat.zero_lt_one,
    backRootPort_zero (kMol_wire_eq (α := α)).1]

/-- Depth-3 backward root-spine port index of `kMol` is `0`. -/
theorem kMol_backRootPort_three {α : Type u} :
    backRootPort (kMol (α := α)) 3 (.inl 0) = some 0 := by
  rw [backRootPort_step (kMol_wire_eq (α := α)).2.2.1 Nat.zero_lt_one,
    backRootPort_step (kMol_wire_eq (α := α)).1 Nat.zero_lt_one,
    backRootPort_step (kMol_wire_eq (α := α)).2.2.2 Nat.zero_lt_one,
    backRootPort_zero (kMol_wire_eq (α := α)).1]

/-- Depth-3 backward root-spine port index of `falseMol` is `1`. -/
theorem falseMol_backRootPort_three {α : Type u} :
    backRootPort (falseMol (α := α)) 3 (.inl 0) = some 1 := by
  rw [backRootPort_step (falseMol_wire_eq (α := α)).2.2.1 Nat.zero_lt_one,
    backRootPort_step (falseMol_wire_eq (α := α)).1 Nat.zero_lt_one,
    backRootPort_step (falseMol_wire_eq (α := α)).2.1 Nat.zero_lt_one,
    backRootPort_zero (falseMol_wire_eq (α := α)).2.1]

/-- Depth-1 backward root-spine port index of `trace 1 absNode` is `1`. -/
theorem trace_absNode_backRootPort_one {α : Type u} :
    backRootPort (trace 1 (absNode (α := α))) 1 (.inl 0) = some 1 := by
  rw [backRootPort_step (trace_absNode_wire_eq (α := α)).1 Nat.zero_lt_one,
    backRootPort_zero (trace_absNode_wire_eq (α := α)).2]

/-- If every non-`.terminal` node of `P : Mol α 0 1` reaches external output `0`, then
`EmbedsCore P (tensor M G)` implies `EmbedsCore P M` (even when `P` contains `.terminal` nodes). -/
theorem embedsCore_of_tensor_garb_nonTerm {α : Type u} {P M : Mol α 0 1} {G : Mol α 0 0}
    (hconn : ∀ v : Fin P.numNodes, P.node v ≠ .terminal → ReachesRoot P v)
    (hemb : EmbedsCore P (tensor M G)) : EmbedsCore P M := by
  rcases hemb with ⟨f, hf, hnode, hwire⟩
  have hreach (v : Fin P.numNodes) (hv : ReachesRoot P v) :
      ∃ w : Fin M.numNodes, f v = finSumFinEquiv (.inl w) := by
    induction hv with
    | @root p hp =>
      obtain ⟨pM | pG, hfp⟩ := (tensorOutEquiv M G).surjective (mapOutPort f hnode p)
      · exact ⟨pM.1, (congrArg Sigma.fst hfp).symm⟩
      · exfalso; have hw := hwire p; rw [hp] at hw; erw [← hfp, tensor_wire_inr_inr] at hw
        cases hgw : G.wire (.inr pG) with
        | inl o => exact Fin.elim0 o | inr _ => rw [hgw] at hw; cases hw
    | @step p q hpq _ ih =>
      rcases ih with ⟨_, hw_q⟩
      obtain ⟨pM | pG, hfp⟩ := (tensorOutEquiv M G).surjective (mapOutPort f hnode p)
      · exact ⟨pM.1, (congrArg Sigma.fst hfp).symm⟩
      · exfalso; have hw := hwire p; rw [hpq] at hw; erw [← hfp, tensor_wire_inr_inr] at hw
        cases hgw : G.wire (.inr pG) with
        | inl o => exact Fin.elim0 o
        | inr qG =>
          rw [hgw] at hw; have heq := (congrArg Sigma.fst (Sum.inr.inj hw)).trans hw_q
          cases finSumFinEquiv.injective heq
  have hin_left (v : Fin P.numNodes) : ∃ w : Fin M.numNodes, f v = finSumFinEquiv (.inl w) := by
    by_cases hvt : P.node v = .terminal
    · rcases embedsCore_inPort_closed hwire ⟨v, ⟨0, by simp [hvt]⟩⟩ with ⟨p, hpq, _⟩
      rcases hreach p.1 (hconn p.1 fun hpt ↦ by have := p.2.2; simp [hpt] at this) with ⟨w_p, hw_p⟩
      have hw := hwire p; rw [hpq] at hw
      have hout : mapOutPort f hnode p = tensorOutEquiv M G (.inl ⟨w_p, Fin.cast (by
          have hn := hnode p.1; change tensorNode M G (f p.1) = _ at hn
          rw [hw_p, tensorNode_inl] at hn; rw [hn]) p.2⟩) := sigma_fin_ext hw_p rfl
      erw [hout, tensor_wire_inr_inl] at hw
      cases hMw : M.wire (.inr _) with
      | inl o => rw [hMw] at hw; cases hw
      | inr qM => rw [hMw] at hw; exact ⟨qM.1, (congrArg Sigma.fst (Sum.inr.inj hw)).symm⟩
    · exact hreach v (hconn v hvt)
  let g : Fin P.numNodes → Fin M.numNodes := fun v ↦ (hin_left v).choose
  have hfg : ∀ v, f v = finSumFinEquiv (.inl (g v)) := fun v ↦ (hin_left v).choose_spec
  have hng : ∀ v, M.node (g v) = P.node v := fun v ↦ by
    have hn := hnode v; change tensorNode M G (f v) = P.node v at hn
    rwa [hfg v, tensorNode_inl] at hn
  refine ⟨g, fun a b hab ↦ hf ((hfg a).trans ((congrArg (fun z ↦ finSumFinEquiv (.inl z))
    hab).trans (hfg b).symm)), hng, fun p ↦ ?_⟩
  have hw := hwire p
  erw [show mapOutPort f hnode p = tensorOutEquiv M G (.inl (mapOutPort g hng p)) from
    sigma_fin_ext (hfg p.1) rfl, tensor_wire_inr_inl] at hw
  cases hM : M.wire (.inr (mapOutPort g hng p)) <;> cases hP : P.wire (.inr p)
  · simp only [hM, hP] at hw
    exact congrArg Sum.inl (Fin.ext (congrArg Fin.val (Sum.inl.inj hw)))
  · simp only [hM, hP] at hw; cases hw
  · simp only [hM, hP] at hw; cases hw
  · simp only [hM, hP] at hw
    have hqin := Sum.inr.inj hw; have h1 : finSumFinEquiv (.inl _) = f _ := congrArg Sigma.fst hqin
    rw [hfg _] at h1
    exact congrArg Sum.inr (sigma_fin_ext (Sum.inl.inj (finSumFinEquiv.injective h1))
      (congrArg (fun z ↦ z.2.1) hqin))

/-- `ForwardGarbReduces` preserves `EmbedsCore P` for any inert core `P` whose non-`.terminal`
nodes reach external output `0`. -/
theorem embedsCore_of_forwardGarbReduces_nonTerm {α : Type u} {P M₁ M₂ : Mol α 0 1}
    (hinert : P.IsInertCore) (hconn : ∀ v : Fin P.numNodes, P.node v ≠ .terminal → ReachesRoot P v)
    (hemb : EmbedsCore P M₁) (hred : ForwardGarbReduces M₁ M₂) : EmbedsCore P M₂ := by
  revert hemb; induction hred with
  | iso hi => exact fun hemb ↦ embedsCore_of_molIso hemb hi
  | step hs _ ih =>
    intro hemb; apply ih; cases hs with
    | move hm => exact embedsCore_of_forwardMove hinert hemb hm
    | shedGarb G hg => exact embedsCore_of_tensor_garb_nonTerm hconn (embedsCore_of_molIso hemb hg)

private lemma forwardGarbReduces_of_reflTrans {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n}
    (h : Relation.ReflTransGen ForwardGarbReduces M₁ M₂) : ForwardGarbReduces M₁ M₂ := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact ih.trans hs

/-- Any normal form `M` under `ForwardMove` and `ForwardGarbStep` only reduces via
`ForwardGarbReduces` to molecules isomorphic to `M`. -/
theorem ForwardGarbReduces.eq_molIso_of_normal {α : Type u} {m n : ℕ} {M N : Mol α m n}
    (hnf : ∀ {X : Mol α m n}, ForwardGarbStep M X → MolIso M X)
    (hred : ForwardGarbReduces M N) : MolIso M N := by
  induction hred with
  | iso hi => exact hi
  | step hs hrest ih =>
    have hiso := hnf hs
    exact hiso.trans (ih (fun hX ↦ hiso.symm.trans (hnf (hX.congr hiso (.refl _)))))

/-- `kMol` and `falseMol` are non-joinable under `ForwardGarbReduces` (`bckw_1111.jpg`). -/
theorem kMol_not_joinable_falseMol {α : Type u} :
    ¬ Relation.Joinable (ForwardGarbReduces (α := α) (m := 0) (n := 1)) kMol falseMol := by
  rintro ⟨N, h₁, h₂⟩
  have heK := embedsCore_of_forwardGarbReduces_nonTerm kMol_isInertCore kMol_reachesRoot
    (embedsCore_refl kMol) (forwardGarbReduces_of_reflTrans h₁)
  have heF := embedsCore_of_forwardGarbReduces_nonTerm falseMol_isInertCore falseMol_reachesRoot
    (embedsCore_refl falseMol) (forwardGarbReduces_of_reflTrans h₂)
  have h3 := (embedsCore_backRootPort_eq heK 3).symm.trans (embedsCore_backRootPort_eq heF 3)
  rw [kMol_backRootPort_three, falseMol_backRootPort_three] at h3; cases h3

/-- Every node of `bMol` reaches external output `0`. -/
theorem bMol_reachesRoot {α : Type u} : ∀ v : Fin (bMol (α := α)).numNodes, ReachesRoot bMol v := by
  have w0 : (bMol (α := α)).wire (.inr ⟨(0 : Fin 5), ⟨0, Nat.zero_lt_one⟩⟩) =
      .inr ⟨(1 : Fin 5), ⟨1, Nat.one_lt_two⟩⟩ := rfl
  have w1 : (bMol (α := α)).wire (.inr ⟨(1 : Fin 5), ⟨0, Nat.zero_lt_one⟩⟩) =
      .inr ⟨(2 : Fin 5), ⟨0, Nat.zero_lt_one⟩⟩ := rfl
  have w2 : (bMol (α := α)).wire (.inr ⟨(2 : Fin 5), ⟨0, Nat.zero_lt_two⟩⟩) =
      .inr ⟨(3 : Fin 5), ⟨0, Nat.zero_lt_one⟩⟩ := rfl
  have w3 : (bMol (α := α)).wire (.inr ⟨(3 : Fin 5), ⟨0, Nat.zero_lt_two⟩⟩) =
      .inr ⟨(4 : Fin 5), ⟨0, Nat.zero_lt_one⟩⟩ := rfl
  have w4 : (bMol (α := α)).wire (.inr ⟨(4 : Fin 5), ⟨0, Nat.zero_lt_two⟩⟩) = .inl 0 := rfl
  intro (v : Fin 5); fin_cases v
  · exact .step w0 (.step w1 (.step w2 (.step w3 (.root w4))))
  · exact .step w1 (.step w2 (.step w3 (.root w4)))
  · exact .step w2 (.step w3 (.root w4))
  · exact .step w3 (.root w4)
  · exact .root w4

private lemma exists_node_of_plug {α : Type u} {a b : ℕ} {M : Mol α 0 1}
    {C : Mol α (0 + b) (1 + a)} {L : Mol α a b} (h : MolIso M (plug C L)) (u : Fin L.numNodes) :
    ∃ v : Fin M.numNodes, M.node v = L.node u := by
  rcases h with ⟨_, σ, hnode, _⟩
  refine ⟨σ.symm (finCastEquiv rfl (finSumFinEquiv (.inr u))), ?_⟩
  have hn := hnode (σ.symm (finCastEquiv rfl (finSumFinEquiv (.inr u))))
  rw [σ.apply_symm_apply] at hn
  change tensorNode C L (finSumFinEquiv (.inr u)) = _ at hn
  rw [tensorNode_inr] at hn; exact hn.symm

private lemma plug_wire_inr_inr {α : Type u} {a b : ℕ} (C : Mol α (0 + b) (1 + a)) (L : Mol α a b)
    {pL : NodeOutPort L.node} {qL : NodeInPort L.node} (h : L.wire (.inr pL) = .inr qL) :
    (plug C L).wire (.inr (tensorOutEquiv C L (.inr pL))) = .inr (tensorInEquiv C L (.inr qL)) := by
  refine trace_eq_inl _ ?_
  change tracePortEquiv 1 (a + b) (((finAddAssocEquiv 1 a b).sumCongr (Equiv.refl _))
    ((tensor C L).wire (.inr (tensorOutEquiv C L (.inr pL))))) = _
  rw [tensor_wire_inr_inr, h]; rfl

private lemma shedGarb_iso_of_embed {α : Type u} {M N : Mol α 0 1} {G : Mol α 0 0}
    (hl : M.loops = 0) (hg : MolIso M (tensor (m₂ := 0) (n₂ := 0) N G))
    (hemb : EmbedsCore M N) : MolIso M N := by
  have hnum : M.numNodes ≤ N.numNodes := by
    rcases hemb with ⟨f, hf, _⟩; simpa using Fintype.card_le_of_injective f hf
  have hm := hg.numNodes_eq; have hlp := hg.loops_eq
  change M.numNodes = N.numNodes + G.numNodes at hm; change M.loops = N.loops + G.loops at hlp
  exact hg.trans ((tensor_congr (MolIso.refl N) (molIso_empty_of_zero (by omega) (by omega))).trans
    (tensor_emptyMol_right N))

private lemma no_kind_of_plug {α : Type u} {a b : ℕ} {M : Mol α 0 1}
    {C : Mol α (0 + b) (1 + a)} {L : Mol α a b} {k : NodeKind α}
    (hno : ∀ v : Fin M.numNodes, M.node v ≠ k) (u : Fin L.numNodes) (hu : L.node u = k)
    (h : MolIso M (plug C L)) : False := by
  rcases exists_node_of_plug h u with ⟨v, hv⟩; exact hno v (hv.trans hu)

private lemma forward_enzyme_cases {e : Enzyme} (hfwd : e.IsForward) :
    (∃ r₀, e = ⟨r₀, .plus⟩) ∨ e = .coCommMinus ∨ e = .coAssocMinus := by
  rcases e with ⟨r, pol⟩; rcases hfwd with h | h | h <;> dsimp at h <;> subst h
  · exact .inl ⟨r, rfl⟩
  · cases pol <;> [exact .inl ⟨.coComm, rfl⟩; exact .inr (.inl rfl)]
  · cases pol <;> [exact .inl ⟨.coAssoc, rfl⟩; exact .inr (.inr rfl)]

private lemma abs3Ladder_loops_eq_zero {α : Type u} : (abs3Ladder (α := α)).loops = 0 := by
  unfold abs3Ladder
  rw [comp_loops_eq, comp_loops_eq, tensor_loops, tensor_loops]
  rfl

private lemma bMol_loops_eq_zero {α : Type u} : (bMol (α := α)).loops = 0 := by
  let B₁ : Mol α 3 2 := tensor idWire appNode
  let B₂ := comp B₁ appNode
  let B₃ : Mol α (0 + 3) (1 + 3) := comp B₂ abs3Ladder
  have hB3 : B₃.loops = 0 := by
    dsimp only [B₃, B₂, B₁]
    rw [comp_loops_eq, comp_loops_eq, tensor_loops, abs3Ladder_loops_eq_zero]; rfl
  refine trace_loops_zero_of_no_exit B₃ hB3 fun l ↦ ?_
  have hw (x : Fin 3) : ∃ q, B₂.wire (.inl x) = .inr q := by
    rw [comp_wire_inl B₁ appNode x]; fin_cases x
    · erw [show B₁.wire (.inl (0 : Fin 3)) = .inl 0 from by
        change (tensor (idWire (α := α)) appNode).wire (.inl (finSumFinEquiv (.inl 0))) = _
        rw [tensor_wire_inl_inl]; rfl]; exact ⟨_, rfl⟩
    · erw [show B₁.wire (.inl (1 : Fin 3)) = .inr (tensorInEquiv idWire appNode
        (.inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩)) from by
        change (tensor (idWire (α := α)) appNode).wire (.inl (finSumFinEquiv (.inr 0))) = _
        rw [tensor_wire_inl_inr]; rfl]; exact ⟨_, rfl⟩
    · erw [show B₁.wire (.inl (2 : Fin 3)) = .inr (tensorInEquiv idWire appNode
        (.inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩)) from by
        change (tensor (idWire (α := α)) appNode).wire (.inl (finSumFinEquiv (.inr 1))) = _
        rw [tensor_wire_inl_inr]; rfl]; exact ⟨_, rfl⟩
  rcases hw l with ⟨q, hq⟩
  exact ⟨_, by rw [show finSumFinEquiv (.inr l) = l from Fin.ext (Nat.zero_add l.val),
    comp_wire_inl B₂ abs3Ladder l, hq]; rfl⟩

private lemma kMol_loops_eq_zero {α : Type u} : (kMol (α := α)).loops = 0 := by
  let K₀ := comp (absNode (α := α)) (tensor idWire terminalNode)
  have hK : (comp K₀ absNode : Mol α (0 + 1) (1 + 1)).loops = 0 := by
    dsimp [K₀]
    rw [comp_loops_eq, comp_loops_eq, tensor_loops]
    rfl
  refine trace_loops_zero_of_no_exit (comp K₀ absNode : Mol α (0 + 1) (1 + 1)) hK fun l ↦ ?_
  have h0 : K₀.wire (.inl l) = .inr (tensorInEquiv absNode _
      (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)) := by
    rw [comp_wire_inl absNode (tensor idWire terminalNode) l]; fin_cases l; rfl
  exact ⟨_, by rw [show finSumFinEquiv (.inr l) = l from Fin.ext (Nat.zero_add l.val),
    comp_wire_inl K₀ absNode l, h0]; rfl⟩

private lemma trace_absNode_loops_eq_zero {α : Type u} :
    (trace 1 (absNode (α := α))).loops = 0 :=
  trace_loops_zero_of_no_exit (m := 0) (n := 1) (k := 1) absNode rfl fun (l : Fin 1) ↦
    ⟨_, by fin_cases l; rfl⟩

private lemma falseMol_loops_eq_zero {α : Type u} : (falseMol (α := α)).loops = 0 := by
  change (comp (trace 1 (absNode (α := α))) (comp absNode (tensor idWire terminalNode))).loops = 0
  rw [comp_loops_eq, comp_loops_eq, tensor_loops, trace_absNode_loops_eq_zero]; rfl

private lemma not_forwardMove_common {α : Type u} {M N : Mol α 0 1}
    (hno_fo : ∀ v : Fin M.numNodes, M.node v ≠ .fanOut)
    (hno_fi : ∀ v : Fin M.numNodes, M.node v ≠ .fanIn) (hl : M.loops = 0)
    (hbeta : ∀ C : Mol α (0 + 2) (1 + 2), ¬ MolIso M (plug C betaLHS))
    (hpapp : ∀ C : Mol α (0 + 0) (1 + 2), ¬ MolIso M (plug C pruneAppLHS))
    (hpabs : ∀ C : Mol α (0 + 0) (1 + 1), ¬ MolIso M (plug C pruneAbsLHS)) :
    ¬ ForwardMove M N := by
  rintro ⟨e, hfwd, C, hc, _⟩
  rcases forward_enzyme_cases hfwd with ⟨r₀, rfl⟩ | rfl | rfl
  · cases r₀ with
    | beta => exact hbeta C hc
    | phi | pruneFanIn =>
      exact no_kind_of_plug hno_fi (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)) rfl hc
    | coComm | coAssoc | pruneFanOutLeft | pruneFanOutRight =>
      exact no_kind_of_plug hno_fo (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)) rfl hc
    | distApp => exact no_kind_of_plug hno_fo (finSumFinEquiv (.inr ⟨0, Nat.zero_lt_one⟩)) rfl hc
    | distAbs =>
      exact no_kind_of_plug hno_fo
        (finSumFinEquiv (.inr (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)))) rfl hc
    | pruneApp => exact hpapp C hc
    | pruneAbs => exact hpabs C hc
    | loopElim =>
      have hlp := hc.loops_eq
      change M.loops = (C.loops + 1) + traceLoops _ at hlp; rw [hl] at hlp; omega
  · exact no_kind_of_plug hno_fo ⟨0, Nat.zero_lt_one⟩ rfl hc
  · exact no_kind_of_plug hno_fo (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)) rfl hc

/-- `bMol` is a normal form under both `ForwardMove` and `ForwardGarbStep`. -/
theorem bMol_isNormalForm {α : Type u} :
    Relation.IsNormalForm (ForwardMove (α := α) (m := 0) (n := 1)) bMol ∧
    ∀ {N : Mol α 0 1}, ForwardGarbStep bMol N → MolIso bMol N := by
  have hno_fo : ∀ v : Fin (bMol (α := α)).numNodes, bMol.node v ≠ .fanOut := fun (v : Fin 5) ↦ by
    fin_cases v <;> rintro ⟨⟩
  have hno_fi : ∀ v : Fin (bMol (α := α)).numNodes, bMol.node v ≠ .fanIn := fun (v : Fin 5) ↦ by
    fin_cases v <;> rintro ⟨⟩
  have hno_tm : ∀ v : Fin (bMol (α := α)).numNodes, bMol.node v ≠ .terminal := fun (v : Fin 5) ↦ by
    fin_cases v <;> rintro ⟨⟩
  have hno_abs_app : ∀ (v : Fin (bMol (α := α)).numNodes) (hv : bMol.node v = .abs)
      (q : NodeInPort (bMol (α := α)).node),
      bMol.wire (.inr ⟨v, ⟨0, by simp [hv]⟩⟩) = .inr q → bMol.node q.1 ≠ .app := by
    have w2 : (bMol (α := α)).wire (.inr ⟨(2 : Fin 5), ⟨0, Nat.zero_lt_two⟩⟩) =
        .inr ⟨(3 : Fin 5), ⟨0, Nat.zero_lt_one⟩⟩ := rfl
    have w3 : (bMol (α := α)).wire (.inr ⟨(3 : Fin 5), ⟨0, Nat.zero_lt_two⟩⟩) =
        .inr ⟨(4 : Fin 5), ⟨0, Nat.zero_lt_one⟩⟩ := rfl
    have w4 : (bMol (α := α)).wire (.inr ⟨(4 : Fin 5), ⟨0, Nat.zero_lt_two⟩⟩) = .inl 0 := rfl
    intro (v : Fin 5) hv q hq
    fin_cases v
    · cases hv
    · cases hv
    · cases Sum.inr.inj (wire_out0_of_val w2 hq rfl); rintro ⟨⟩
    · cases Sum.inr.inj (wire_out0_of_val w3 hq rfl); rintro ⟨⟩
    · cases wire_out0_of_val w4 hq rfl
  have hbeta : ∀ C : Mol α (0 + 2) (1 + 2), ¬ MolIso (bMol (α := α)) (plug C betaLHS) := by
    rintro C ⟨_, σ, hnode, hwire⟩
    let u₀ : Fin (betaLHS (α := α)).numNodes :=
      finSumFinEquiv (.inl (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)))
    let u₁ : Fin (betaLHS (α := α)).numNodes :=
      finSumFinEquiv (.inr (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)))
    have hu₀ : (betaLHS (α := α)).node u₀ = .abs := rfl
    have hu₁ : (betaLHS (α := α)).node u₁ = .app := rfl
    let v := σ.symm (finCastEquiv rfl (finSumFinEquiv (.inr u₀)))
    have hv : (bMol (α := α)).node v = .abs := by
      have hn := hnode v
      rw [show σ v = finCastEquiv rfl (finSumFinEquiv (.inr u₀)) from σ.apply_symm_apply _] at hn
      change tensorNode C betaLHS (finSumFinEquiv (.inr u₀)) = _ at hn
      rw [tensorNode_inr] at hn; exact hn.symm.trans hu₀
    have hw := hwire (.inr ⟨v, ⟨0, by simp [hv]⟩⟩)
    have hout : nodeOutEquiv σ hnode ⟨v, ⟨0, by simp [hv]⟩⟩ =
        tensorOutEquiv C betaLHS (.inr ⟨u₀, ⟨0, by simp [hu₀]⟩⟩) :=
      sigma_fin_ext (by dsimp [v]; rw [σ.apply_symm_apply]; rfl) rfl
    have hwL := plug_wire_inr_inr C (betaLHS (α := α))
      (pL := ⟨u₀, ⟨0, by simp [hu₀]⟩⟩) (qL := ⟨u₁, ⟨0, by simp [hu₁]⟩⟩) rfl
    change _ = (plug C betaLHS).wire (.inr (nodeOutEquiv σ hnode _)) at hw
    rw [hout, hwL] at hw
    cases hbw : (bMol (α := α)).wire (.inr ⟨v, ⟨0, by simp [hv]⟩⟩) with
    | inl _ => rw [hbw] at hw; cases hw
    | inr q =>
      rw [hbw] at hw
      refine hno_abs_app v hv q hbw ?_
      have hn := hnode q.1
      rw [(nodeInEquiv_fst σ hnode q).symm.trans (congrArg Sigma.fst (Sum.inr.inj hw))] at hn
      change tensorNode C betaLHS (finSumFinEquiv (.inr u₁)) = _ at hn
      rw [tensorNode_inr] at hn; exact hn.symm
  have hmove : ∀ {N : Mol α 0 1}, ¬ ForwardMove (α := α) bMol N := fun {_} ↦
    not_forwardMove_common hno_fo hno_fi bMol_loops_eq_zero hbeta
      (fun C hc ↦ no_kind_of_plug hno_tm (finSumFinEquiv (.inr ⟨0, Nat.zero_lt_one⟩)) rfl hc)
      (fun C hc ↦ no_kind_of_plug hno_tm
        (finSumFinEquiv (.inr (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)))) rfl hc)
  refine ⟨Relation.isNormalForm_iff.mpr fun _ ↦ hmove, fun hs ↦ ?_⟩
  cases hs with
  | move hm => exact absurd hm hmove
  | shedGarb G hg =>
    exact shedGarb_iso_of_embed bMol_loops_eq_zero hg (embedsCore_of_tensor_garb bMol_reachesRoot
      (embedsCore_of_molIso (embedsCore_refl bMol) hg))

private lemma twoTerm_not_plug_pruneAbs {α : Type u} {M : Mol α 0 1} {idx : ℕ}
    (hv : ∀ v : Fin M.numNodes, M.node v = .terminal → v.val = idx)
    (C : Mol α (0 + 0) (1 + 1)) : ¬ MolIso M (plug C pruneAbsLHS) := by
  intro ⟨_, σ, hnode, _⟩
  let u₁ : Fin (pruneAbsLHS (α := α)).numNodes :=
    finSumFinEquiv (.inr (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)))
  let u₂ : Fin (pruneAbsLHS (α := α)).numNodes :=
    finSumFinEquiv (.inr (finSumFinEquiv (.inr ⟨0, Nat.zero_lt_one⟩)))
  have htm (u : Fin (pruneAbsLHS (α := α)).numNodes) (hu : pruneAbsLHS.node u = .terminal) :
      M.node (σ.symm (finCastEquiv rfl (finSumFinEquiv (.inr u)))) = .terminal := by
    have hn := hnode (σ.symm (finCastEquiv rfl (finSumFinEquiv (.inr u))))
    rw [σ.apply_symm_apply] at hn
    change tensorNode C pruneAbsLHS (finSumFinEquiv (.inr u)) = _ at hn
    rw [tensorNode_inr] at hn; exact hn.symm.trans hu
  have hne : u₁ ≠ u₂ := fun h ↦ by cases Sum.inr.inj (finSumFinEquiv.injective h)
  exact hne (Sum.inr.inj (finSumFinEquiv.injective (finCastEquiv rfl |>.injective
    (σ.symm.injective (Fin.ext ((hv _ (htm u₁ rfl)).trans (hv _ (htm u₂ rfl)).symm))))))

/-- `kMol` is a normal form under both `ForwardMove` and `ForwardGarbStep`. -/
theorem kMol_isNormalForm {α : Type u} :
    Relation.IsNormalForm (ForwardMove (α := α) (m := 0) (n := 1)) kMol ∧
    ∀ {N : Mol α 0 1}, ForwardGarbStep kMol N → MolIso kMol N := by
  have hno_ap : ∀ v : Fin (kMol (α := α)).numNodes, kMol.node v ≠ .app := fun (v : Fin 3) ↦ by
    fin_cases v <;> rintro ⟨⟩
  have hno_fo : ∀ v : Fin (kMol (α := α)).numNodes, kMol.node v ≠ .fanOut := fun (v : Fin 3) ↦ by
    fin_cases v <;> rintro ⟨⟩
  have hno_fi : ∀ v : Fin (kMol (α := α)).numNodes, kMol.node v ≠ .fanIn := fun (v : Fin 3) ↦ by
    fin_cases v <;> rintro ⟨⟩
  have hv_val : ∀ v : Fin (kMol (α := α)).numNodes, (kMol (α := α)).node v = .terminal →
      v.val = 1 := fun (v : Fin 3) hv ↦ by fin_cases v <;> [cases hv; rfl; cases hv]
  have hmove : ∀ {N : Mol α 0 1}, ¬ ForwardMove (α := α) kMol N := fun {_} ↦
    not_forwardMove_common hno_fo hno_fi kMol_loops_eq_zero
      (fun C hc ↦ no_kind_of_plug hno_ap
        (finSumFinEquiv (.inr (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)))) rfl hc)
      (fun C hc ↦ no_kind_of_plug hno_ap (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)) rfl hc)
      (twoTerm_not_plug_pruneAbs hv_val)
  refine ⟨Relation.isNormalForm_iff.mpr fun _ ↦ hmove, fun hs ↦ ?_⟩
  cases hs with
  | move hm => exact absurd hm hmove
  | shedGarb G hg =>
    exact shedGarb_iso_of_embed kMol_loops_eq_zero hg (embedsCore_of_tensor_garb_nonTerm
      kMol_reachesRoot (embedsCore_of_molIso (embedsCore_refl kMol) hg))

/-- `falseMol` is a normal form under both `ForwardMove` and `ForwardGarbStep`. -/
theorem falseMol_isNormalForm {α : Type u} :
    Relation.IsNormalForm (ForwardMove (α := α) (m := 0) (n := 1)) falseMol ∧
    ∀ {N : Mol α 0 1}, ForwardGarbStep falseMol N → MolIso falseMol N := by
  have hno_ap : ∀ v : Fin (falseMol (α := α)).numNodes, falseMol.node v ≠ .app :=
    fun (v : Fin 3) ↦ by fin_cases v <;> rintro ⟨⟩
  have hno_fo : ∀ v : Fin (falseMol (α := α)).numNodes, falseMol.node v ≠ .fanOut :=
    fun (v : Fin 3) ↦ by fin_cases v <;> rintro ⟨⟩
  have hno_fi : ∀ v : Fin (falseMol (α := α)).numNodes, falseMol.node v ≠ .fanIn :=
    fun (v : Fin 3) ↦ by fin_cases v <;> rintro ⟨⟩
  have hv_val : ∀ v : Fin (falseMol (α := α)).numNodes, (falseMol (α := α)).node v = .terminal →
      v.val = 2 := fun (v : Fin 3) hv ↦ by fin_cases v <;> [cases hv; cases hv; rfl]
  have hmove : ∀ {N : Mol α 0 1}, ¬ ForwardMove (α := α) falseMol N := fun {_} ↦
    not_forwardMove_common hno_fo hno_fi falseMol_loops_eq_zero
      (fun C hc ↦ no_kind_of_plug hno_ap
        (finSumFinEquiv (.inr (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)))) rfl hc)
      (fun C hc ↦ no_kind_of_plug hno_ap (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)) rfl hc)
      (twoTerm_not_plug_pruneAbs hv_val)
  refine ⟨Relation.isNormalForm_iff.mpr fun _ ↦ hmove, fun hs ↦ ?_⟩
  cases hs with
  | move hm => exact absurd hm hmove
  | shedGarb G hg =>
    exact shedGarb_iso_of_embed falseMol_loops_eq_zero hg (embedsCore_of_tensor_garb_nonTerm
      falseMol_reachesRoot (embedsCore_of_molIso (embedsCore_refl falseMol) hg))

/-- `trace 1 absNode` is a normal form under both `ForwardMove` and `ForwardGarbStep`. -/
theorem trace_absNode_isNormalForm {α : Type u} :
    Relation.IsNormalForm (ForwardMove (α := α) (m := 0) (n := 1)) (trace 1 absNode) ∧
    ∀ {N : Mol α 0 1}, ForwardGarbStep (trace 1 absNode) N → MolIso (trace 1 absNode) N := by
  have hno_ap : ∀ v : Fin (trace 1 (absNode (α := α))).numNodes,
      (trace 1 absNode).node v ≠ .app := fun (v : Fin 1) ↦ by fin_cases v; rintro ⟨⟩
  have hno_fo : ∀ v : Fin (trace 1 (absNode (α := α))).numNodes,
      (trace 1 absNode).node v ≠ .fanOut := fun (v : Fin 1) ↦ by fin_cases v; rintro ⟨⟩
  have hno_fi : ∀ v : Fin (trace 1 (absNode (α := α))).numNodes,
      (trace 1 absNode).node v ≠ .fanIn := fun (v : Fin 1) ↦ by fin_cases v; rintro ⟨⟩
  have hno_tm : ∀ v : Fin (trace 1 (absNode (α := α))).numNodes,
      (trace 1 absNode).node v ≠ .terminal := fun (v : Fin 1) ↦ by fin_cases v; rintro ⟨⟩
  have hmove : ∀ {N : Mol α 0 1}, ¬ ForwardMove (trace 1 (absNode (α := α))) N := fun {_} ↦
    not_forwardMove_common hno_fo hno_fi trace_absNode_loops_eq_zero
      (fun C hc ↦ no_kind_of_plug hno_ap
        (finSumFinEquiv (.inr (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)))) rfl hc)
      (fun C hc ↦ no_kind_of_plug hno_ap (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)) rfl hc)
      (fun C hc ↦ no_kind_of_plug hno_tm
        (finSumFinEquiv (.inr (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)))) rfl hc)
  refine ⟨Relation.isNormalForm_iff.mpr fun _ ↦ hmove, fun hs ↦ ?_⟩
  cases hs with
  | move hm => exact absurd hm hmove
  | shedGarb G hg =>
    exact shedGarb_iso_of_embed trace_absNode_loops_eq_zero hg
      (embedsCore_of_tensor_garb trace_absNode_reachesRoot
        (embedsCore_of_molIso (embedsCore_refl _) hg))

/-- `kMol` and `bMol` are non-joinable under `ForwardGarbReduces` (`numNodes` `3 ≠ 5`). -/
theorem kMol_not_joinable_bMol {α : Type u} :
    ¬ Relation.Joinable (ForwardGarbReduces (α := α) (m := 0) (n := 1)) kMol bMol := by
  rintro ⟨N, h₁, h₂⟩
  have hk := ForwardGarbReduces.eq_molIso_of_normal kMol_isNormalForm.2
    (forwardGarbReduces_of_reflTrans h₁)
  have hb := ForwardGarbReduces.eq_molIso_of_normal bMol_isNormalForm.2
    (forwardGarbReduces_of_reflTrans h₂)
  have hnum := (hk.trans hb.symm).numNodes_eq
  change (3 : ℕ) = 5 at hnum
  omega

end InertCoresAndNormalForms

end

end Papers.arxiv_1309_6914
