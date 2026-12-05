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
# Core-Embedding Preservation and Non-Collapse Invariants of Directed CCM Rewriting

This module proves the global non-collapse invariants for directed Chemical Concrete Machine
reduction (`ForwardMove`, `ForwardReduces`, `ForwardGarbReduces`) and contrasts them with the
complete collapse of unrestricted bidirectional reaction equivalence modulo `GARB`
(`AllMovesGarbStep`), formalizing the directionality discipline of Definition 2.2
(`ess_102.jpg`, `ess_3.jpg`, Theorem 4.2, `arXiv:1309.6914v1`) under standard Lean axioms:

1. **Inert `.abs`/`.terminal` core preservation (`Mol.IsInertCore`, `embedsCore_plug_replace`,
   `embedsCore_of_forwardMove`, `embedsCore_of_forwardGarbReduces`)**:
   Every forward CCM reaction schema (`+` enzymes and `χ±`, `α±`) is structurally disjoint from any
   port-closed `.abs`/`.terminal` core `P : Mol α 0 1`, so `EmbedsCore P` is preserved across
   arbitrary `ForwardMove` and `ForwardGarbReduces` chains.
2. **Non-joinability criterion (`not_joinable_of_inertCore_backRootPort_ne`)**:
   Two `0 → 1` molecules carrying root-connected inert cores with distinct backward root-spine port
   sequences (`backRootPort`) cannot be joined by `ForwardGarbReduces`.
3. **Symmetric collapse modulo `GARB` (`cospan_forwardGarbReduces`,
   `eqvGen_allMoves_garb_collapses`)**:
   Allowing `φ⁻` alongside `χ⁻ + φ⁺ + GARB` collapses every pair of `0 → 1` molecules into a single
   equivalence class, proving that unidirectional enzyme polarity is essential for non-trivial
   computation.

## Main declarations

- `Papers.«arxiv-1309.6914».Mol.IsInertCore`, `Papers.«arxiv-1309.6914».IsCoreDisjointLHS`:
  inert `.abs`/`.terminal` core and redex-disjointness predicates.
- `Papers.«arxiv-1309.6914».embedsCore_plug_replace`,
  `Papers.«arxiv-1309.6914».embedsCore_of_forwardMove`,
  `Papers.«arxiv-1309.6914».embedsCore_of_forwardGarbReduces`:
  invariance of `EmbedsCore` under arbitrary contextual forward moves and `GARB` shedding.
- `Papers.«arxiv-1309.6914».not_joinable_of_inertCore_backRootPort_ne`:
  backward spine obstruction to `Relation.Joinable ForwardGarbReduces`.
- `Papers.«arxiv-1309.6914».cospan_forwardGarbReduces`,
  `Papers.«arxiv-1309.6914».AllMovesGarbStep`,
  `Papers.«arxiv-1309.6914».eqvGen_allMoves_garb_collapses`:
  universal forward cospan and collapse of symmetric reaction equivalence modulo `GARB`.

## Source correspondence

- `concrete_machine.tex` (Definition 2.2, `ess_102.jpg`,
  `ess_3.jpg`, Theorem 4.2): enzyme polarity (`+` vs. `-`), `GARB` collection, and non-trivial
  distinction of normal-form molecules (`arXiv:1309.6914v1`).
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section CorePreservationAndCollapse

/-- A `0 → 1` molecule `P` is an inert `.abs`/`.terminal` core if every node of `P` is `.abs` or
`.terminal` and no `.abs` node sends its main output (`out 0`) directly to a `.terminal` node
(holding for normal boolean and `K` molecules such as `trueMol` and `falseMol`). -/
@[expose] def Mol.IsInertCore {α : Type u} (P : Mol α 0 1) : Prop :=
  (∀ v : Fin P.numNodes, P.node v = .abs ∨ P.node v = .terminal) ∧
  ∀ (v : Fin P.numNodes) (h : P.node v = .abs) (q : NodeInPort P.node),
    P.wire (.inr ⟨v, ⟨0, by simp [h]⟩⟩) = .inr q → P.node q.1 ≠ .terminal

/-- Structural redex disjointness conditions ensuring no node or outgoing wire of an `IsInertCore`
embedding `EmbedsCore P (plug C L)` can intersect `L`. -/
structure IsCoreDisjointLHS {α : Type u} {a b : ℕ} (L : Mol α a b) : Prop where
  /-- Every boundary input of `L` enters an internal node of `L` (no pass-through wire). -/
  no_pass : ∀ i : Fin a, ∃ q : NodeInPort L.node, L.wire (.inl i) = .inr q
  /-- Every `.abs` node of `L` sends its main output (`out 0`) to a non-`.abs`, non-`.terminal`
  node of `L`. -/
  abs_out : ∀ (u : Fin L.numNodes) (h : L.node u = .abs),
    ∃ q : NodeInPort L.node,
      L.wire (.inr ⟨u, ⟨0, by simp [h]⟩⟩) = .inr q ∧
        L.node q.1 ≠ .abs ∧ L.node q.1 ≠ .terminal
  /-- Every `.terminal` node of `L` receives its input (`in 0`) from a non-`.abs`, non-`.terminal`
  node of `L`. -/
  term_in : ∀ (u : Fin L.numNodes) (h : L.node u = .terminal),
    ∃ p : NodeOutPort L.node,
      L.wire (.inr p) = .inr ⟨u, ⟨0, by simp [h]⟩⟩ ∧
        L.node p.1 ≠ .abs ∧ L.node p.1 ≠ .terminal

private lemma comp_wire_inl_of_node {α : Type u} {a m b : ℕ}
    (A : Mol α a m) (B : Mol α m b) {i : Fin a} {qA : NodeInPort A.node}
    (hq : A.wire (.inl i) = .inr qA) :
    (comp A B).wire (.inl i) = .inr (tensorInEquiv A B (.inl qA)) := by
  let N := relabelMol (Equiv.refl (Fin (a + m))) (finAddCommEquiv m b) (tensor A B)
  have hbase : traceRawWire m N (.inl (.inl i)) = .inl (.inr (tensorInEquiv A B (.inl qA))) := by
    change tracePortEquiv b m (((finAddCommEquiv m b).sumCongr (Equiv.refl _))
      ((tensor A B).wire (.inl (finSumFinEquiv (.inl i))))) = _
    rw [tensor_wire_inl_inl, hq]
    rfl
  exact (traceEquiv_apply_eq_iff (traceRawWire m N) (.inl i) _).mpr (TracePath.base hbase)

private lemma comp_wire_internal_step {α : Type u} {a m b : ℕ}
    (A : Mol α a m) (B : Mol α m b) {pA : NodeOutPort A.node} {l : Fin m}
    {qB : NodeInPort B.node}
    (hp : A.wire (.inr pA) = .inl l) (hq : B.wire (.inl l) = .inr qB) :
    (comp A B).wire (.inr (tensorOutEquiv A B (.inl pA))) =
      .inr (tensorInEquiv A B (.inr qB)) := by
  let N := relabelMol (Equiv.refl (Fin (a + m))) (finAddCommEquiv m b) (tensor A B)
  have hs1 : traceRawWire m N (.inl (.inr (tensorOutEquiv A B (.inl pA)))) = .inr l := by
    change tracePortEquiv b m (((finAddCommEquiv m b).sumCongr (Equiv.refl _))
      ((tensor A B).wire (.inr (tensorOutEquiv A B (.inl pA))))) = .inr l
    rw [tensor_wire_inr_inl, hp]
    change tracePortEquiv b m (.inl (finAddCommEquiv m b (finSumFinEquiv (.inl l)))) = .inr l
    rw [finAddCommEquiv_inl]
    erw [tracePortEquiv_inl_inr]
  have hs2 : traceRawWire m N (.inr l) = .inl (.inr (tensorInEquiv A B (.inr qB))) := by
    change tracePortEquiv b m (((finAddCommEquiv m b).sumCongr (Equiv.refl _))
      ((tensor A B).wire (.inl (finSumFinEquiv (.inr l))))) = _
    rw [tensor_wire_inl_inr, hq]
    rfl
  exact (traceEquiv_apply_eq_iff (traceRawWire m N) _ _).mpr
    (TracePath.step hs1 (TracePath.base hs2))

private lemma fin_singleNode_eq {α : Type u} {k : NodeKind α}
    (u : Fin (singleNodeMol k).numNodes) : u = ⟨0, Nat.zero_lt_one⟩ := by
  have h : u.val < 1 := u.is_lt
  exact Fin.ext (Nat.lt_one_iff.mp h)

private lemma isCoreDisjoint_of_no_abs_term {α : Type u} {a b : ℕ} {L : Mol α a b}
    (hpass : ∀ i : Fin a, ∃ q : NodeInPort L.node, L.wire (.inl i) = .inr q)
    (hno : ∀ u : Fin L.numNodes, L.node u ≠ .abs ∧ L.node u ≠ .terminal) :
    IsCoreDisjointLHS L :=
  ⟨hpass, fun u hu ↦ absurd hu (hno u).1, fun u hu ↦ absurd hu (hno u).2⟩

private lemma isCoreDisjoint_betaLHS {α : Type u} : IsCoreDisjointLHS (betaLHS (α := α)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · have hq : (relabelMol (Equiv.refl (Fin 2)) (relabelRight 1 (finAddCommEquiv 1 1))
          (tensor (absNode (α := α)) idWire)).wire (.inl 0) =
          .inr (tensorInEquiv (absNode (α := α)) idWire
            (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)) := by
        change ((relabelRight 1 (finAddCommEquiv 1 1)).sumCongr (Equiv.refl _))
          ((tensor (absNode (α := α)) idWire).wire
            (.inl (finSumFinEquiv (.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1)))) = _
        rw [tensor_wire_inl_inl]
        rfl
      exact ⟨_, comp_wire_inl_of_node _ (tensor appNode idWire) hq⟩
    · let A := relabelMol (Equiv.refl (Fin 2)) (relabelRight 1 (finAddCommEquiv 1 1))
        (tensor (absNode (α := α)) idWire)
      let B := tensor (appNode (α := α)) idWire
      let N := relabelMol (Equiv.refl (Fin (2 + 3))) (finAddCommEquiv 3 2) (tensor A B)
      have hs1 : traceRawWire 3 N (.inl (.inl 1)) = .inr 1 := by
        change tracePortEquiv 2 3 (((finAddCommEquiv 3 2).sumCongr (Equiv.refl _))
          ((tensor A B).wire
            (.inl (finSumFinEquiv
              (.inl (finSumFinEquiv (.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)) : Fin 2 ⊕ Fin 3))))) =
          .inr 1
        rw [tensor_wire_inl_inl]
        have ha1 : A.wire (.inl (finSumFinEquiv (.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1))) =
            .inl (1 : Fin 3) := by
          change ((relabelRight 1 (finAddCommEquiv 1 1)).sumCongr (Equiv.refl _))
            ((tensor (absNode (α := α)) idWire).wire
              (.inl (finSumFinEquiv (.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)))) = _
          rw [tensor_wire_inl_inr]
          have h2 : finSumFinEquiv (m := 2) (n := 1) (.inr 0) =
              finSumFinEquiv (m := 1) (n := 1 + 1)
                (.inr (finSumFinEquiv (.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1))) := rfl
          change Sum.inl (relabelRight 1 (finAddCommEquiv 1 1)
            (finSumFinEquiv (m := 2) (n := 1) (.inr 0))) = .inl (1 : Fin 3)
          rw [h2, relabelRight_inr, finAddCommEquiv_inr]
          rfl
        rw [ha1]
        change tracePortEquiv 2 3
          (.inl (finAddCommEquiv 3 2 (finSumFinEquiv (.inl (1 : Fin 3) : Fin 3 ⊕ Fin 2)))) = .inr 1
        rw [finAddCommEquiv_inl]
        erw [tracePortEquiv_inl_inr]
      have hs2 : traceRawWire 3 N (.inr 1) =
          .inl (.inr (tensorInEquiv A B (.inr (tensorInEquiv appNode idWire
            (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩))))) := by
        change tracePortEquiv 2 3 (((finAddCommEquiv 3 2).sumCongr (Equiv.refl _))
          ((tensor A B).wire
            (.inl (finSumFinEquiv
              (.inr (finSumFinEquiv (.inl (1 : Fin 2) : Fin 2 ⊕ Fin 1)) : Fin 2 ⊕ Fin 3))))) = _
        rw [tensor_wire_inl_inr, tensor_wire_inl_inl]
        rfl
      exact ⟨_, (traceEquiv_apply_eq_iff (traceRawWire 3 N) (.inl 1) _).mpr
        (TracePath.step hs1 (TracePath.base hs2))⟩
  · intro u hu
    obtain ⟨uA | uB, rfl⟩ := finSumFinEquiv.surjective u
    · obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective uA
      · obtain rfl := fin_singleNode_eq u₁
        have hp : (relabelMol (Equiv.refl (Fin 2)) (relabelRight 1 (finAddCommEquiv 1 1))
            (tensor (absNode (α := α)) idWire)).wire
              (.inr (tensorOutEquiv absNode idWire
                (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩))) =
            .inl (0 : Fin 3) := by
          change ((relabelRight 1 (finAddCommEquiv 1 1)).sumCongr (Equiv.refl _))
            ((tensor (absNode (α := α)) idWire).wire
              (.inr (tensorOutEquiv absNode idWire
                (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩)))) = _
          rw [tensor_wire_inr_inl]
          have h0 : finSumFinEquiv (m := 2) (n := 1) (.inl 0) =
              finSumFinEquiv (m := 1) (n := 1 + 1) (.inl 0) := rfl
          change Sum.inl (relabelRight 1 (finAddCommEquiv 1 1)
            (finSumFinEquiv (m := 2) (n := 1) (.inl 0))) = .inl (0 : Fin 3)
          rw [h0, relabelRight_inl]
          rfl
        have hq : (tensor (appNode (α := α)) idWire : Mol α 3 2).wire (.inl (0 : Fin 3)) =
            .inr (tensorInEquiv appNode idWire
              (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩)) := by
          have h0 : (0 : Fin 3) = finSumFinEquiv (m := 2) (n := 1) (.inl 0) := rfl
          rw [h0, tensor_wire_inl_inl]
          rfl
        have hstep := comp_wire_internal_step
          (relabelMol (Equiv.refl (Fin 2)) (relabelRight 1 (finAddCommEquiv 1 1))
            (tensor (absNode (α := α)) idWire))
          (tensor (appNode (α := α)) idWire : Mol α 3 2) hp hq
        refine ⟨tensorInEquiv _ (tensor (appNode (α := α)) idWire : Mol α 3 2)
          (.inr (tensorInEquiv appNode idWire
            (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩))), ?_, ?_, ?_⟩
        · exact (congrArg (betaLHS (α := α)).wire
            (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans hstep
        · change NodeKind.app ≠ NodeKind.abs
          rintro ⟨⟩
        · change NodeKind.app ≠ NodeKind.terminal
          rintro ⟨⟩
      · exact Fin.elim0 u₂
    · obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective uB
      · obtain rfl := fin_singleNode_eq u₁
        change NodeKind.app = NodeKind.abs at hu
        cases hu
      · exact Fin.elim0 u₂
  · intro u hu
    obtain ⟨uA | uB, rfl⟩ := finSumFinEquiv.surjective u
    · obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective uA
      · obtain rfl := fin_singleNode_eq u₁
        change NodeKind.abs = NodeKind.terminal at hu
        cases hu
      · exact Fin.elim0 u₂
    · obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective uB
      · obtain rfl := fin_singleNode_eq u₁
        change NodeKind.app = NodeKind.terminal at hu
        cases hu
      · exact Fin.elim0 u₂

private lemma isCoreDisjoint_distAbsLHS {α : Type u} :
    IsCoreDisjointLHS (distAbsLHS (α := α)) := by
  refine ⟨fun i ↦ ⟨_, comp_wire_inl_of_node absNode (tensor fanOutNode idWire) rfl⟩, ?_, ?_⟩
  · intro u hu
    obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
    · obtain rfl := fin_singleNode_eq u₁
      have hq : (tensor (fanOutNode (α := α)) idWire).wire
          (.inl (finSumFinEquiv (.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1))) =
          .inr (tensorInEquiv fanOutNode idWire
            (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)) := by
        rw [tensor_wire_inl_inl]
        rfl
      have hstep := comp_wire_internal_step (absNode (α := α)) (tensor fanOutNode idWire)
        (pA := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩) rfl hq
      refine ⟨tensorInEquiv absNode (tensor fanOutNode idWire)
          (.inr (tensorInEquiv fanOutNode idWire
            (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩))), ?_, ?_, ?_⟩
      · exact (congrArg (distAbsLHS (α := α)).wire
          (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans hstep
      · change NodeKind.fanOut ≠ NodeKind.abs
        rintro ⟨⟩
      · change NodeKind.fanOut ≠ NodeKind.terminal
        rintro ⟨⟩
    · obtain ⟨u₂₁ | u₂₂, rfl⟩ := finSumFinEquiv.surjective u₂
      · obtain rfl := fin_singleNode_eq u₂₁
        change NodeKind.fanOut = NodeKind.abs at hu
        cases hu
      · exact Fin.elim0 u₂₂
  · intro u hu
    obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
    · obtain rfl := fin_singleNode_eq u₁
      change NodeKind.abs = NodeKind.terminal at hu
      cases hu
    · obtain ⟨u₂₁ | u₂₂, rfl⟩ := finSumFinEquiv.surjective u₂
      · obtain rfl := fin_singleNode_eq u₂₁
        change NodeKind.fanOut = NodeKind.terminal at hu
        cases hu
      · exact Fin.elim0 u₂₂

private lemma isCoreDisjoint_pruneAppLHS {α : Type u} :
    IsCoreDisjointLHS (pruneAppLHS (α := α)) := by
  refine ⟨fun i ↦ ⟨_, comp_wire_inl_of_node appNode terminalNode rfl⟩, ?_, ?_⟩
  · intro u hu
    obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
    · obtain rfl := fin_singleNode_eq u₁; change NodeKind.app = NodeKind.abs at hu; cases hu
    · obtain rfl := fin_singleNode_eq u₂; change NodeKind.terminal = NodeKind.abs at hu; cases hu
  · intro u hu
    obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
    · obtain rfl := fin_singleNode_eq u₁; change NodeKind.app = NodeKind.terminal at hu; cases hu
    · obtain rfl := fin_singleNode_eq u₂
      have hstep := comp_wire_internal_step (appNode (α := α)) terminalNode
        (pA := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)
        (qB := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩) rfl rfl
      refine ⟨_, hstep.trans (congrArg Sum.inr (sigma_fin_ext rfl rfl)), ?_, ?_⟩
      · change NodeKind.app ≠ NodeKind.abs; rintro ⟨⟩
      · change NodeKind.app ≠ NodeKind.terminal; rintro ⟨⟩

private lemma isCoreDisjoint_pruneFanInLHS {α : Type u} :
    IsCoreDisjointLHS (pruneFanInLHS (α := α)) := by
  refine ⟨fun i ↦ ⟨_, comp_wire_inl_of_node fanInNode terminalNode rfl⟩, ?_, ?_⟩
  · intro u hu
    obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
    · obtain rfl := fin_singleNode_eq u₁; change NodeKind.fanIn = NodeKind.abs at hu; cases hu
    · obtain rfl := fin_singleNode_eq u₂; change NodeKind.terminal = NodeKind.abs at hu; cases hu
  · intro u hu
    obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
    · obtain rfl := fin_singleNode_eq u₁; change NodeKind.fanIn = NodeKind.terminal at hu; cases hu
    · obtain rfl := fin_singleNode_eq u₂
      have hstep := comp_wire_internal_step (fanInNode (α := α)) terminalNode
        (pA := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)
        (qB := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩) rfl rfl
      refine ⟨_, hstep.trans (congrArg Sum.inr (sigma_fin_ext rfl rfl)), ?_, ?_⟩
      · change NodeKind.fanIn ≠ NodeKind.abs; rintro ⟨⟩
      · change NodeKind.fanIn ≠ NodeKind.terminal; rintro ⟨⟩

private lemma isCoreDisjoint_pruneFanOutLeftLHS {α : Type u} :
    IsCoreDisjointLHS (pruneFanOutLeftLHS (α := α)) := by
  refine ⟨fun i ↦ ⟨_, comp_wire_inl_of_node fanOutNode (tensor terminalNode idWire) rfl⟩, ?_, ?_⟩
  · intro u hu
    obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
    · obtain rfl := fin_singleNode_eq u₁; change NodeKind.fanOut = NodeKind.abs at hu; cases hu
    · obtain ⟨u₂₁ | u₂₂, rfl⟩ := finSumFinEquiv.surjective u₂
      · obtain rfl := fin_singleNode_eq u₂₁
        change NodeKind.terminal = NodeKind.abs at hu; cases hu
      · exact Fin.elim0 u₂₂
  · intro u hu
    obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
    · obtain rfl := fin_singleNode_eq u₁
      change NodeKind.fanOut = NodeKind.terminal at hu; cases hu
    · obtain ⟨u₂₁ | u₂₂, rfl⟩ := finSumFinEquiv.surjective u₂
      · obtain rfl := fin_singleNode_eq u₂₁
        have hq : (tensor (terminalNode (α := α)) idWire).wire
            (.inl (finSumFinEquiv (.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1))) =
            .inr (tensorInEquiv terminalNode idWire
              (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)) := by
          rw [tensor_wire_inl_inl]
          rfl
        have hstep := comp_wire_internal_step (fanOutNode (α := α)) (tensor terminalNode idWire)
          (pA := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩) rfl hq
        refine ⟨_, hstep.trans (congrArg Sum.inr (sigma_fin_ext rfl rfl)), ?_, ?_⟩
        · change NodeKind.fanOut ≠ NodeKind.abs; rintro ⟨⟩
        · change NodeKind.fanOut ≠ NodeKind.terminal; rintro ⟨⟩
      · exact Fin.elim0 u₂₂

private lemma isCoreDisjoint_pruneFanOutRightLHS {α : Type u} :
    IsCoreDisjointLHS (pruneFanOutRightLHS (α := α)) := by
  refine ⟨fun i ↦ ⟨_, comp_wire_inl_of_node fanOutNode (tensor idWire terminalNode) rfl⟩, ?_, ?_⟩
  · intro u hu
    obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
    · obtain rfl := fin_singleNode_eq u₁; change NodeKind.fanOut = NodeKind.abs at hu; cases hu
    · obtain ⟨u₂₁ | u₂₂, rfl⟩ := finSumFinEquiv.surjective u₂
      · exact Fin.elim0 u₂₁
      · obtain rfl := fin_singleNode_eq u₂₂
        change NodeKind.terminal = NodeKind.abs at hu; cases hu
  · intro u hu
    obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
    · obtain rfl := fin_singleNode_eq u₁
      change NodeKind.fanOut = NodeKind.terminal at hu; cases hu
    · obtain ⟨u₂₁ | u₂₂, rfl⟩ := finSumFinEquiv.surjective u₂
      · exact Fin.elim0 u₂₁
      · obtain rfl := fin_singleNode_eq u₂₂
        have hq : (tensor (idWire (α := α)) terminalNode).wire
            (.inl (finSumFinEquiv (.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1))) =
            .inr (tensorInEquiv idWire terminalNode
              (.inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)) := by
          rw [tensor_wire_inl_inr]
          rfl
        have hstep := comp_wire_internal_step (fanOutNode (α := α)) (tensor idWire terminalNode)
          (pA := ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩) rfl hq
        refine ⟨_, hstep.trans (congrArg Sum.inr (sigma_fin_ext rfl rfl)), ?_, ?_⟩
        · change NodeKind.fanOut ≠ NodeKind.abs; rintro ⟨⟩
        · change NodeKind.fanOut ≠ NodeKind.terminal; rintro ⟨⟩

private lemma forward_lhs_isCoreDisjoint {α : Type u} {e : Enzyme}
    (hfwd : e.IsForward) (hne : e.rule ≠ .pruneAbs) :
    IsCoreDisjointLHS (e.lhs (α := α)) := by
  have he : (∃ r, e = ⟨r, .plus⟩) ∨ e = .coCommMinus ∨ e = .coAssocMinus := by
    rcases e with ⟨r, pol⟩
    rcases hfwd with hp | hc | ha
    · dsimp at hp; subst hp; exact Or.inl ⟨r, rfl⟩
    · dsimp at hc; subst hc
      cases pol
      · exact Or.inl ⟨.coComm, rfl⟩
      · exact Or.inr (Or.inl rfl)
    · dsimp at ha; subst ha
      cases pol
      · exact Or.inl ⟨.coAssoc, rfl⟩
      · exact Or.inr (Or.inr rfl)
  rcases he with ⟨r, rfl⟩ | rfl | rfl
  · cases r with
    | beta => exact isCoreDisjoint_betaLHS
    | phi =>
      refine isCoreDisjoint_of_no_abs_term
        (fun i ↦ ⟨_, comp_wire_inl_of_node fanInNode fanOutNode rfl⟩) (fun u ↦ ?_)
      obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
      · obtain rfl := fin_singleNode_eq u₁
        exact ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
      · obtain rfl := fin_singleNode_eq u₂
        exact ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
    | coComm =>
      refine isCoreDisjoint_of_no_abs_term
        (fun i ↦ ⟨_, comp_wire_inl_of_node fanOutNode swapMol rfl⟩) (fun u ↦ ?_)
      obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
      · obtain rfl := fin_singleNode_eq u₁
        exact ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
      · exact Fin.elim0 u₂
    | coAssoc =>
      refine isCoreDisjoint_of_no_abs_term
        (fun i ↦ ⟨_, comp_wire_inl_of_node fanOutNode (tensor fanOutNode idWire) rfl⟩)
        (fun u ↦ ?_)
      obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
      · obtain rfl := fin_singleNode_eq u₁
        exact ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
      · obtain ⟨u₂₁ | u₂₂, rfl⟩ := finSumFinEquiv.surjective u₂
        · obtain rfl := fin_singleNode_eq u₂₁
          exact ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
        · exact Fin.elim0 u₂₂
    | distApp =>
      refine isCoreDisjoint_of_no_abs_term
        (fun i ↦ ⟨_, comp_wire_inl_of_node appNode fanOutNode rfl⟩) (fun u ↦ ?_)
      obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
      · obtain rfl := fin_singleNode_eq u₁
        exact ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
      · obtain rfl := fin_singleNode_eq u₂
        exact ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
    | distAbs => exact isCoreDisjoint_distAbsLHS
    | pruneApp => exact isCoreDisjoint_pruneAppLHS
    | pruneFanIn => exact isCoreDisjoint_pruneFanInLHS
    | pruneFanOutLeft => exact isCoreDisjoint_pruneFanOutLeftLHS
    | pruneFanOutRight => exact isCoreDisjoint_pruneFanOutRightLHS
    | pruneAbs => exact absurd rfl hne
    | loopElim =>
      exact ⟨fun i ↦ Fin.elim0 i, fun u ↦ Fin.elim0 u, fun u ↦ Fin.elim0 u⟩
  · exact isCoreDisjoint_of_no_abs_term (fun i ↦ ⟨⟨⟨0, Nat.zero_lt_one⟩, i⟩, rfl⟩)
      (fun u ↦ by
        obtain rfl := fin_singleNode_eq u
        exact ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩)
  · refine isCoreDisjoint_of_no_abs_term
      (fun i ↦ ⟨_, comp_wire_inl_of_node fanOutNode (tensor idWire fanOutNode) rfl⟩)
      (fun u ↦ ?_)
    obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
    · obtain rfl := fin_singleNode_eq u₁
      exact ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
    · obtain ⟨u₂₁ | u₂₂, rfl⟩ := finSumFinEquiv.surjective u₂
      · exact Fin.elim0 u₂₁
      · obtain rfl := fin_singleNode_eq u₂₂
        exact ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩

private lemma plug_wire_internal_right {α : Type u} {a b : ℕ}
    (C : Mol α (0 + b) (1 + a)) (L : Mol α a b)
    {pL : NodeOutPort L.node} {qL : NodeInPort L.node} (h : L.wire (.inr pL) = .inr qL) :
    (plug C L).wire (.inr (tensorOutEquiv C L (.inr pL))) =
      .inr (tensorInEquiv C L (.inr qL)) := by
  let M := relabelMol (plugInEquiv 0 a b) (finAddAssocEquiv 1 a b) (tensor C L)
  have hbase : traceRawWire (a + b) M (.inl (.inr (tensorOutEquiv C L (.inr pL)))) =
      .inl (.inr (tensorInEquiv C L (.inr qL))) := by
    change tracePortEquiv 1 (a + b) (((finAddAssocEquiv 1 a b).sumCongr (Equiv.refl _))
      ((tensor C L).wire (.inr (tensorOutEquiv C L (.inr pL))))) = _
    rw [tensor_wire_inr_inr, h]
    rfl
  exact (traceEquiv_apply_eq_iff (traceRawWire (a + b) M) _ _).mpr (TracePath.base hbase)

private lemma plug_wire_cut_into_node {α : Type u} {a b : ℕ}
    (C : Mol α (0 + b) (1 + a)) (L : Mol α a b)
    {pC : NodeOutPort C.node} {i : Fin a} {qL : NodeInPort L.node}
    (hC : C.wire (.inr pC) = .inl (finSumFinEquiv (.inr i)))
    (hL : L.wire (.inl i) = .inr qL) :
    (plug C L).wire (.inr (tensorOutEquiv C L (.inl pC))) =
      .inr (tensorInEquiv C L (.inr qL)) := by
  let M := relabelMol (plugInEquiv 0 a b) (finAddAssocEquiv 1 a b) (tensor C L)
  have hs1 : traceRawWire (a + b) M (.inl (.inr (tensorOutEquiv C L (.inl pC)))) =
      .inr (finSumFinEquiv (.inl i)) := by
    change tracePortEquiv 1 (a + b) (((finAddAssocEquiv 1 a b).sumCongr (Equiv.refl _))
      ((tensor C L).wire (.inr (tensorOutEquiv C L (.inl pC))))) = _
    rw [tensor_wire_inr_inl, hC]
    change tracePortEquiv 1 (a + b)
      (.inl (finAddAssocEquiv 1 a b (finSumFinEquiv (.inl (finSumFinEquiv (.inr i)))))) = _
    rw [finAddAssocEquiv_inl_inr]
    erw [tracePortEquiv_inl_inr]
    rfl
  have hs2 : traceRawWire (a + b) M (.inr (finSumFinEquiv (.inl i))) =
      .inl (.inr (tensorInEquiv C L (.inr qL))) := by
    have hsrc : (plugInEquiv 0 a b).symm (finSumFinEquiv (.inr (finSumFinEquiv (.inl i)))) =
        finSumFinEquiv (.inr i) :=
      (Equiv.symm_apply_eq _).mpr (plugInEquiv_inr 0 a b i).symm
    change tracePortEquiv 1 (a + b) (((finAddAssocEquiv 1 a b).sumCongr (Equiv.refl _))
      ((tensor C L).wire
        (.inl ((plugInEquiv 0 a b).symm (finSumFinEquiv (.inr (finSumFinEquiv (.inl i)))))))) = _
    rw [hsrc, tensor_wire_inl_inr, hL]
    rfl
  exact (traceEquiv_apply_eq_iff (traceRawWire (a + b) M) _ _).mpr
    (TracePath.step hs1 (TracePath.base hs2))

private lemma plug_wire_ext_left {α : Type u} {a b : ℕ}
    (C : Mol α (0 + b) (1 + a)) (R : Mol α a b)
    {pC : NodeOutPort C.node} {o : Fin 1}
    (hC : C.wire (.inr pC) = .inl (finSumFinEquiv (.inl o))) :
    (plug C R).wire (.inr (tensorOutEquiv C R (.inl pC))) = .inl o := by
  let M := relabelMol (plugInEquiv 0 a b) (finAddAssocEquiv 1 a b) (tensor C R)
  have hbase : traceRawWire (a + b) M (.inl (.inr (tensorOutEquiv C R (.inl pC)))) =
      .inl (.inl o) := by
    change tracePortEquiv 1 (a + b) (((finAddAssocEquiv 1 a b).sumCongr (Equiv.refl _))
      ((tensor C R).wire (.inr (tensorOutEquiv C R (.inl pC))))) = .inl (.inl o)
    rw [tensor_wire_inr_inl, hC]
    change tracePortEquiv 1 (a + b)
      (.inl (finAddAssocEquiv 1 a b (finSumFinEquiv (.inl (finSumFinEquiv (.inl o)))))) = _
    rw [finAddAssocEquiv_inl_inl]
    erw [tracePortEquiv_inl_inl]
  exact (traceEquiv_apply_eq_iff (traceRawWire (a + b) M) _ _).mpr (TracePath.base hbase)

private lemma plug_wire_internal_left {α : Type u} {a b : ℕ}
    (C : Mol α (0 + b) (1 + a)) (R : Mol α a b)
    {pC : NodeOutPort C.node} {qC : NodeInPort C.node}
    (hC : C.wire (.inr pC) = .inr qC) :
    (plug C R).wire (.inr (tensorOutEquiv C R (.inl pC))) =
      .inr (tensorInEquiv C R (.inl qC)) := by
  let M := relabelMol (plugInEquiv 0 a b) (finAddAssocEquiv 1 a b) (tensor C R)
  have hbase : traceRawWire (a + b) M (.inl (.inr (tensorOutEquiv C R (.inl pC)))) =
      .inl (.inr (tensorInEquiv C R (.inl qC))) := by
    change tracePortEquiv 1 (a + b) (((finAddAssocEquiv 1 a b).sumCongr (Equiv.refl _))
      ((tensor C R).wire (.inr (tensorOutEquiv C R (.inl pC))))) = _
    rw [tensor_wire_inr_inl, hC]
    rfl
  exact (traceEquiv_apply_eq_iff (traceRawWire (a + b) M) _ _).mpr (TracePath.base hbase)

private lemma embedsCore_plug_of_hin {α : Type u} {a b : ℕ} {P : Mol α 0 1}
    (C : Mol α (0 + b) (1 + a)) {L : Mol α a b} (R : Mol α a b)
    (hpass : ∀ i : Fin a, ∃ q : NodeInPort L.node, L.wire (.inl i) = .inr q)
    {f : Fin P.numNodes → Fin (plug C L).numNodes} (hf : Function.Injective f)
    (hnode : ∀ v, (plug C L).node (f v) = P.node v)
    (hwire : ∀ p : NodeOutPort P.node,
      (plug C L).wire (.inr (mapOutPort f hnode p)) =
        match P.wire (.inr p) with
        | .inl o => .inl o
        | .inr q => .inr (mapInPort f hnode q))
    (hin_C : ∀ v : Fin P.numNodes, ∃ w : Fin C.numNodes, f v = finSumFinEquiv (.inl w)) :
    EmbedsCore P (plug C R) := by
  let g : Fin P.numNodes → Fin C.numNodes := fun v ↦
    match h : finSumFinEquiv.symm (f v) with
    | .inl w => w
    | .inr _ => False.elim (by
        rcases hin_C v with ⟨w, hw⟩
        rw [hw, finSumFinEquiv.symm_apply_apply] at h
        cases h)
  have hfg : ∀ v, f v = finSumFinEquiv (.inl (g v)) := by
    intro v
    rcases hin_C v with ⟨w, hw⟩
    have hg : g v = w := by
      dsimp only [g]
      split
      · next w' hw' =>
        rw [hw, finSumFinEquiv.symm_apply_apply] at hw'
        exact (Sum.inl.inj hw').symm
      · next _ hw' =>
        exfalso; rw [hw, finSumFinEquiv.symm_apply_apply] at hw'; cases hw'
    rw [hg, hw]
  have hng : ∀ v, C.node (g v) = P.node v := fun v ↦ by
    have hn := hnode v
    change tensorNode C L (f v) = P.node v at hn
    rwa [hfg v, tensorNode_inl] at hn
  let fR : Fin P.numNodes → Fin (plug C R).numNodes := fun v ↦ finSumFinEquiv (.inl (g v))
  have hfR_inj : Function.Injective fR := fun v₁ v₂ hv ↦ by
    have hg_eq : g v₁ = g v₂ := Sum.inl.inj (finSumFinEquiv.injective hv)
    exact hf ((hfg v₁).trans
      ((congrArg (fun z ↦ finSumFinEquiv (.inl z)) hg_eq).trans (hfg v₂).symm))
  have hnfR : ∀ v, (plug C R).node (fR v) = P.node v := fun v ↦ by
    change tensorNode C R (finSumFinEquiv (.inl (g v))) = P.node v
    rw [tensorNode_inl, hng v]
  refine ⟨fR, hfR_inj, hnfR, fun p ↦ ?_⟩
  let pC : NodeOutPort C.node := mapOutPort g hng p
  have hpL : mapOutPort f hnode p = tensorOutEquiv C L (.inl pC) :=
    sigma_fin_ext (hfg p.1) rfl
  have hpR : mapOutPort fR hnfR p = tensorOutEquiv C R (.inl pC) :=
    sigma_fin_ext rfl rfl
  have hw := hwire p
  rw [hpL] at hw
  rw [hpR]
  rcases hCw : C.wire (.inr pC) with idx | qC
  · obtain ⟨o | i, rfl⟩ := finSumFinEquiv.surjective idx
    · rw [plug_wire_ext_left C L hCw] at hw
      rw [plug_wire_ext_left C R hCw]
      cases hPp : P.wire (.inr p) with
      | inl oP =>
        rw [hPp] at hw
        exact congrArg Sum.inl (Sum.inl.inj hw)
      | inr qP => rw [hPp] at hw; cases hw
    · exfalso
      rcases hpass i with ⟨qL, hLq⟩
      rw [plug_wire_cut_into_node C L hCw hLq] at hw
      cases hPp : P.wire (.inr p) with
      | inl oP => rw [hPp] at hw; cases hw
      | inr qP =>
        rw [hPp] at hw
        have hfst : finSumFinEquiv (.inr qL.1) = f qP.1 :=
          congrArg Sigma.fst (Sum.inr.inj hw)
        rw [hfg qP.1] at hfst
        cases finSumFinEquiv.injective hfst
  · rw [plug_wire_internal_left C L hCw] at hw
    rw [plug_wire_internal_left C R hCw]
    cases hPp : P.wire (.inr p) with
    | inl oP => rw [hPp] at hw; cases hw
    | inr qP =>
      rw [hPp] at hw
      have hqin : tensorInEquiv C L (.inl qC) = mapInPort f hnode qP := Sum.inr.inj hw
      have hfst : qC.1 = g qP.1 := by
        have h1 : finSumFinEquiv (.inl qC.1) = f qP.1 := congrArg Sigma.fst hqin
        rw [hfg qP.1] at h1
        exact Sum.inl.inj (finSumFinEquiv.injective h1)
      have hsnd : qC.2.1 = qP.2.1 := congrArg (fun z ↦ z.2.1) hqin
      exact congrArg Sum.inr
        (sigma_fin_ext (congrArg (fun z ↦ finSumFinEquiv (.inl z)) hfst) hsnd)

/-- Replacing a core-disjoint redex `L` by any `R : Mol α a b` inside `plug C ·` preserves
`EmbedsCore P` for every inert `.abs`/`.terminal` core `P : Mol α 0 1`. -/
theorem embedsCore_plug_replace {α : Type u} {a b : ℕ} {P : Mol α 0 1}
    (hinert : P.IsInertCore) (C : Mol α (0 + b) (1 + a)) {L : Mol α a b} (R : Mol α a b)
    (hdisj : IsCoreDisjointLHS L) (hemb : EmbedsCore P (plug C L)) :
    EmbedsCore P (plug C R) := by
  rcases hemb with ⟨f, hf, hnode, hwire⟩
  have hin_C : ∀ v : Fin P.numNodes, ∃ w : Fin C.numNodes, f v = finSumFinEquiv (.inl w) := by
    intro v
    obtain ⟨w | u, hfv⟩ := finSumFinEquiv.surjective (f v)
    · exact ⟨w, hfv.symm⟩
    · exfalso
      have hnu : L.node u = P.node v := by
        have hn := hnode v
        change tensorNode C L (f v) = P.node v at hn
        rwa [← hfv, tensorNode_inr] at hn
      rcases hinert.1 v with hp_abs | hp_term
      · have hu_abs : L.node u = .abs := hnu.trans hp_abs
        rcases hdisj.abs_out u hu_abs with ⟨qL, hLq, hq_abs, hq_term⟩
        have hout_eq : mapOutPort f hnode ⟨v, ⟨0, by simp [hp_abs]⟩⟩ =
            tensorOutEquiv C L (.inr ⟨u, ⟨0, by simp [hu_abs]⟩⟩) :=
          sigma_fin_ext hfv.symm rfl
        have hw := hwire ⟨v, ⟨0, by simp [hp_abs]⟩⟩
        rw [hout_eq, plug_wire_internal_right C L hLq] at hw
        cases hPv : P.wire (.inr ⟨v, ⟨0, by simp [hp_abs]⟩⟩) with
        | inl o => rw [hPv] at hw; cases hw
        | inr qP =>
          rw [hPv] at hw
          have hfst : finSumFinEquiv (.inr qL.1) = f qP.1 :=
            congrArg Sigma.fst (Sum.inr.inj hw)
          have hnq : L.node qL.1 = P.node qP.1 := by
            have hn := hnode qP.1
            change tensorNode C L (f qP.1) = P.node qP.1 at hn
            rwa [← hfst, tensorNode_inr] at hn
          rcases hinert.1 qP.1 with h1 | h2
          · exact hq_abs (hnq.trans h1)
          · exact hq_term (hnq.trans h2)
      · have hu_term : L.node u = .terminal := hnu.trans hp_term
        rcases hdisj.term_in u hu_term with ⟨pL, hLp, hp_nabs, hp_nterm⟩
        rcases embedsCore_inPort_closed hwire ⟨v, ⟨0, by simp [hp_term]⟩⟩ with ⟨pP, _, hsymm⟩
        have hin_eq : mapInPort f hnode ⟨v, ⟨0, by simp [hp_term]⟩⟩ =
            tensorInEquiv C L (.inr ⟨u, ⟨0, by simp [hu_term]⟩⟩) :=
          sigma_fin_ext hfv.symm rfl
        have hCL := plug_wire_internal_right C L hLp
        have hsymm' : (plug C L).wire.symm
            (.inr (tensorInEquiv C L (.inr ⟨u, ⟨0, by simp [hu_term]⟩⟩))) =
            .inr (tensorOutEquiv C L (.inr pL)) :=
          (plug C L).wire.symm_apply_eq.mpr hCL.symm
        rw [hin_eq, hsymm'] at hsymm
        have hfst : finSumFinEquiv (.inr pL.1) = f pP.1 :=
          congrArg Sigma.fst (Sum.inr.inj hsymm)
        have hnp : L.node pL.1 = P.node pP.1 := by
          have hn := hnode pP.1
          change tensorNode C L (f pP.1) = P.node pP.1 at hn
          rwa [← hfst, tensorNode_inr] at hn
        rcases hinert.1 pP.1 with h1 | h2
        · exact hp_nabs (hnp.trans h1)
        · exact hp_nterm (hnp.trans h2)
  exact embedsCore_plug_of_hin C R hdisj.no_pass hf hnode hwire hin_C

private lemma embedsCore_plug_pruneAbs {α : Type u} {P : Mol α 0 1}
    (hinert : P.IsInertCore) (C : Mol α (0 + 0) (1 + 1))
    (hemb : EmbedsCore P (plug C pruneAbsLHS)) :
    EmbedsCore P (plug C pruneAbsRHS) := by
  rcases hemb with ⟨f, hf, hnode, hwire⟩
  have hpass : ∀ i : Fin 1, ∃ q : NodeInPort (pruneAbsLHS (α := α)).node,
      (pruneAbsLHS (α := α)).wire (.inl i) = .inr q := fun i ↦
    ⟨_, comp_wire_inl_of_node absNode (tensor terminalNode terminalNode) rfl⟩
  let uAbs : Fin (pruneAbsLHS (α := α)).numNodes := finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)
  let uTermL : Fin (pruneAbsLHS (α := α)).numNodes :=
    finSumFinEquiv (.inr (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)))
  let uTermR : Fin (pruneAbsLHS (α := α)).numNodes :=
    finSumFinEquiv (.inr (finSumFinEquiv (.inr ⟨0, Nat.zero_lt_one⟩)))
  have huAbs_node : (pruneAbsLHS (α := α)).node uAbs = .abs := rfl
  have huTermL_node : (pruneAbsLHS (α := α)).node uTermL = .terminal := rfl
  have huTermR_node : (pruneAbsLHS (α := α)).node uTermR = .terminal := rfl
  have hqL : (tensor (terminalNode (α := α)) terminalNode).wire
      (.inl (finSumFinEquiv (.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1))) =
      .inr (tensorInEquiv terminalNode terminalNode
        (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)) := by
    rw [tensor_wire_inl_inl]
    rfl
  have hqR : (tensor (terminalNode (α := α)) terminalNode).wire
      (.inl (finSumFinEquiv (.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1))) =
      .inr (tensorInEquiv terminalNode terminalNode
        (.inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)) := by
    rw [tensor_wire_inl_inr]
    rfl
  have hL_abs_termL : (pruneAbsLHS (α := α)).wire
      (.inr ⟨uAbs, ⟨0, by simp [huAbs_node]⟩⟩) =
      .inr ⟨uTermL, ⟨0, by simp [huTermL_node]⟩⟩ := by
    have hstep := comp_wire_internal_step (absNode (α := α))
      (tensor terminalNode terminalNode)
      (pA := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩) rfl hqL
    refine (congrArg (pruneAbsLHS (α := α)).wire
      (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans ?_
    exact hstep.trans (congrArg Sum.inr (sigma_fin_ext rfl rfl))
  have hL_abs_termR : (pruneAbsLHS (α := α)).wire
      (.inr ⟨uAbs, ⟨1, by simp [huAbs_node]⟩⟩) =
      .inr ⟨uTermR, ⟨0, by simp [huTermR_node]⟩⟩ := by
    have hstep := comp_wire_internal_step (absNode (α := α))
      (tensor terminalNode terminalNode)
      (pA := ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩) rfl hqR
    refine (congrArg (pruneAbsLHS (α := α)).wire
      (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans ?_
    exact hstep.trans (congrArg Sum.inr (sigma_fin_ext rfl rfl))
  have hnot_abs : ∀ v : Fin P.numNodes, f v ≠ finSumFinEquiv (.inr uAbs) := by
    intro v hfv
    have hnu : (pruneAbsLHS (α := α)).node uAbs = P.node v := by
      have hn := hnode v
      change tensorNode C pruneAbsLHS (f v) = P.node v at hn
      rwa [hfv, tensorNode_inr] at hn
    have hp_abs : P.node v = .abs := hnu.symm.trans huAbs_node
    have hout_eq : mapOutPort f hnode ⟨v, ⟨0, by simp [hp_abs]⟩⟩ =
        tensorOutEquiv C pruneAbsLHS (.inr ⟨uAbs, ⟨0, by simp [huAbs_node]⟩⟩) :=
      sigma_fin_ext hfv rfl
    have hw := hwire ⟨v, ⟨0, by simp [hp_abs]⟩⟩
    rw [hout_eq, plug_wire_internal_right C pruneAbsLHS hL_abs_termL] at hw
    cases hPv : P.wire (.inr ⟨v, ⟨0, by simp [hp_abs]⟩⟩) with
    | inl o => rw [hPv] at hw; cases hw
    | inr qP =>
      rw [hPv] at hw
      have hfst : finSumFinEquiv (.inr uTermL) = f qP.1 :=
        congrArg Sigma.fst (Sum.inr.inj hw)
      have hnq : P.node qP.1 = .terminal := by
        have hn := hnode qP.1
        change tensorNode C pruneAbsLHS (f qP.1) = P.node qP.1 at hn
        rw [← hfst, tensorNode_inr] at hn
        exact hn.symm.trans huTermL_node
      exact hinert.2 v hp_abs qP hPv hnq
  have hin_C : ∀ v : Fin P.numNodes, ∃ w : Fin C.numNodes, f v = finSumFinEquiv (.inl w) := by
    intro v
    obtain ⟨w | u, hfv⟩ := finSumFinEquiv.surjective (f v)
    · exact ⟨w, hfv.symm⟩
    · exfalso
      obtain ⟨u₁ | u₂, hu⟩ := finSumFinEquiv.surjective u
      · obtain rfl := fin_singleNode_eq u₁
        have hu_eq : u = uAbs := hu.symm
        exact hnot_abs v (hfv.symm.trans (congrArg (fun z ↦ finSumFinEquiv (.inr z)) hu_eq))
      · obtain ⟨u₂₁ | u₂₂, hu₂⟩ := finSumFinEquiv.surjective u₂
        · obtain rfl := fin_singleNode_eq u₂₁
          have hu_eq : u = uTermL :=
            hu.symm.trans (congrArg (fun z ↦ finSumFinEquiv (.inr z)) hu₂.symm)
          have hfv' : f v = finSumFinEquiv (.inr uTermL) :=
            hfv.symm.trans (congrArg (fun z ↦ finSumFinEquiv (.inr z)) hu_eq)
          have hnu : (pruneAbsLHS (α := α)).node uTermL = P.node v := by
            have hn := hnode v
            change tensorNode C pruneAbsLHS (f v) = P.node v at hn
            rwa [hfv', tensorNode_inr] at hn
          have hp_term : P.node v = .terminal := hnu.symm.trans huTermL_node
          rcases embedsCore_inPort_closed hwire ⟨v, ⟨0, by simp [hp_term]⟩⟩ with ⟨pP, _, hsymm⟩
          have hCL := plug_wire_internal_right C pruneAbsLHS hL_abs_termL
          have hin_eq : mapInPort f hnode ⟨v, ⟨0, by simp [hp_term]⟩⟩ =
              tensorInEquiv C pruneAbsLHS (.inr ⟨uTermL, ⟨0, by simp [huTermL_node]⟩⟩) :=
            sigma_fin_ext hfv' rfl
          have hsymm' : (plug C pruneAbsLHS).wire.symm
              (.inr (tensorInEquiv C pruneAbsLHS (.inr ⟨uTermL, ⟨0, by simp [huTermL_node]⟩⟩))) =
              .inr (tensorOutEquiv C pruneAbsLHS (.inr ⟨uAbs, ⟨0, by simp [huAbs_node]⟩⟩)) :=
            (plug C pruneAbsLHS).wire.symm_apply_eq.mpr hCL.symm
          rw [hin_eq, hsymm'] at hsymm
          exact hnot_abs pP.1 (congrArg Sigma.fst (Sum.inr.inj hsymm)).symm
        · obtain rfl := fin_singleNode_eq u₂₂
          have hu_eq : u = uTermR :=
            hu.symm.trans (congrArg (fun z ↦ finSumFinEquiv (.inr z)) hu₂.symm)
          have hfv' : f v = finSumFinEquiv (.inr uTermR) :=
            hfv.symm.trans (congrArg (fun z ↦ finSumFinEquiv (.inr z)) hu_eq)
          have hnu : (pruneAbsLHS (α := α)).node uTermR = P.node v := by
            have hn := hnode v
            change tensorNode C pruneAbsLHS (f v) = P.node v at hn
            rwa [hfv', tensorNode_inr] at hn
          have hp_term : P.node v = .terminal := hnu.symm.trans huTermR_node
          rcases embedsCore_inPort_closed hwire ⟨v, ⟨0, by simp [hp_term]⟩⟩ with ⟨pP, _, hsymm⟩
          have hCL := plug_wire_internal_right C pruneAbsLHS hL_abs_termR
          have hin_eq : mapInPort f hnode ⟨v, ⟨0, by simp [hp_term]⟩⟩ =
              tensorInEquiv C pruneAbsLHS (.inr ⟨uTermR, ⟨0, by simp [huTermR_node]⟩⟩) :=
            sigma_fin_ext hfv' rfl
          have hsymm' : (plug C pruneAbsLHS).wire.symm
              (.inr (tensorInEquiv C pruneAbsLHS (.inr ⟨uTermR, ⟨0, by simp [huTermR_node]⟩⟩))) =
              .inr (tensorOutEquiv C pruneAbsLHS (.inr ⟨uAbs, ⟨1, by simp [huAbs_node]⟩⟩)) :=
            (plug C pruneAbsLHS).wire.symm_apply_eq.mpr hCL.symm
          rw [hin_eq, hsymm'] at hsymm
          exact hnot_abs pP.1 (congrArg Sigma.fst (Sum.inr.inj hsymm)).symm
  exact embedsCore_plug_of_hin C pruneAbsRHS hpass hf hnode hwire hin_C

/-- Every `ForwardMove` preserves `EmbedsCore P` for any inert `.abs`/`.terminal` core `P`. -/
theorem embedsCore_of_forwardMove {α : Type u} {P M₁ M₂ : Mol α 0 1}
    (hinert : P.IsInertCore) (hemb : EmbedsCore P M₁) (hmove : ForwardMove M₁ M₂) :
    EmbedsCore P M₂ := by
  rcases hmove with ⟨e, hfwd, C, h₁, h₂⟩
  by_cases hrule : e.rule = .pruneAbs
  · have hpol : e.pol = .plus := by
      rcases hfwd with hp | hc | ha
      · exact hp
      · rw [hrule] at hc; cases hc
      · rw [hrule] at ha; cases ha
    rcases e with ⟨r, pol⟩
    dsimp at hrule hpol
    subst hrule hpol
    exact embedsCore_of_molIso
      (embedsCore_plug_pruneAbs hinert C (embedsCore_of_molIso hemb h₁)) h₂.symm
  · exact embedsCore_of_molIso
      (embedsCore_plug_replace hinert C e.rhs (forward_lhs_isCoreDisjoint hfwd hrule)
        (embedsCore_of_molIso hemb h₁))
      h₂.symm

/-- Every `ForwardGarbReduces` path preserves `EmbedsCore P` for any root-connected inert core
`P : Mol α 0 1`. -/
theorem embedsCore_of_forwardGarbReduces {α : Type u} {P M₁ M₂ : Mol α 0 1}
    (hinert : P.IsInertCore) (hconn : ∀ v : Fin P.numNodes, ReachesRoot P v)
    (hemb : EmbedsCore P M₁) (hred : ForwardGarbReduces M₁ M₂) :
    EmbedsCore P M₂ := by
  revert hemb
  induction hred with
  | iso hi =>
    intro hemb
    exact embedsCore_of_molIso hemb hi
  | step hs _ ih =>
    intro hemb
    apply ih
    cases hs with
    | move hm => exact embedsCore_of_forwardMove hinert hemb hm
    | shedGarb G hg =>
      exact embedsCore_of_tensor_garb hconn (embedsCore_of_molIso hemb hg)

private lemma forwardGarbReduces_of_reflTransGen {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n}
    (h : Relation.ReflTransGen ForwardGarbReduces M₁ M₂) : ForwardGarbReduces M₁ M₂ := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact ih.trans hs

/-- Two `0 → 1` molecules carrying root-connected inert `.abs`/`.terminal` cores with distinct
backward root-spine port indices (`backRootPort`) at some depth `d` cannot be joined under
`ForwardGarbReduces`. -/
theorem not_joinable_of_inertCore_backRootPort_ne {α : Type u} {P Q M₁ M₂ : Mol α 0 1}
    (hP_inert : P.IsInertCore) (hP_conn : ∀ v : Fin P.numNodes, ReachesRoot P v)
    (hP_emb : EmbedsCore P M₁)
    (hQ_inert : Q.IsInertCore) (hQ_conn : ∀ v : Fin Q.numNodes, ReachesRoot Q v)
    (hQ_emb : EmbedsCore Q M₂)
    {d : ℕ} (hne : backRootPort P d (.inl 0) ≠ backRootPort Q d (.inl 0)) :
    ¬ Relation.Joinable (ForwardGarbReduces (α := α) (m := 0) (n := 1)) M₁ M₂ := by
  rintro ⟨N, h₁, h₂⟩
  have heP := embedsCore_of_forwardGarbReduces hP_inert hP_conn hP_emb
    (forwardGarbReduces_of_reflTransGen h₁)
  have heQ := embedsCore_of_forwardGarbReduces hQ_inert hQ_conn hQ_emb
    (forwardGarbReduces_of_reflTransGen h₂)
  have hbP := embedsCore_backRootPort_eq heP d
  have hbQ := embedsCore_backRootPort_eq heQ d
  exact hne (hbP.symm.trans hbQ)

/-- Any two `0 → 1` molecules `M₁, M₂` admit a common source `N : Mol α 0 1` reducing via
`ForwardGarbReduces` to `M₁` (using `χ⁻ + φ⁺ + GARB`) and to `M₂` (using `φ⁺ + GARB`). -/
theorem cospan_forwardGarbReduces {α : Type u} (M₁ M₂ : Mol α 0 1) :
    ∃ N : Mol α 0 1, ForwardGarbReduces N M₁ ∧ ForwardGarbReduces N M₂ := by
  let N : Mol α 0 1 := comp (tensor M₁ M₂) (comp (comp fanInNode fanOutNode)
    (tensor idWire terminalNode))
  refine ⟨N, ?_, ?_⟩
  · have h0 : ForwardReduces (comp (fanInNode (α := α)) fanOutNode) (idMol 2) :=
      (ForwardReduces.single (forwardMove_root Enzyme.isForward_coCommMinus)).comp_right fanInNode
        |>.congr_right (comp_assoc fanInNode fanOutNode swapMol).symm
        |>.trans ((ForwardReduces.single
          (forwardMove_root (Enzyme.isForward_plus .phi))).comp_left swapMol)
        |>.congr_right swapMol_comp_swapMol
    have h1 : ForwardReduces (comp (comp (fanInNode (α := α)) fanOutNode)
        (tensor idWire terminalNode)) (tensor idWire terminalNode) :=
      (h0.comp_left (tensor idWire terminalNode)).congr_right (comp_id_left _)
    have h2 : MolIso (comp (tensor M₁ M₂) (tensor idWire terminalNode))
        (tensor (m₂ := 0) (n₂ := 0) M₁ (comp M₂ terminalNode)) :=
      (tensor_comp M₁ idWire M₂ terminalNode).symm.trans
        (tensor_congr (comp_id_right M₁) (MolIso.refl _))
    exact (ForwardGarbReduces.of_forwardReduces (h1.comp_right (tensor M₁ M₂))).congr_right h2
      |>.trans (ForwardGarbReduces.shedGarb M₁ (comp M₂ terminalNode))
  · have hswap_eq : swapMol (α := α) = permMol (finAddCommEquiv 1 1) := by
      refine mol_eq_of_parts rfl (fun x ↦ ?_)
      rcases x with i | p
      · fin_cases i <;> rfl
      · exact Fin.elim0 p.1
    have h0 : ForwardReduces (comp (fanInNode (α := α)) fanOutNode) swapMol :=
      ForwardReduces.single (forwardMove_root (Enzyme.isForward_plus .phi))
    have h1 : ForwardReduces N
        (comp (comp (tensor M₁ M₂) swapMol) (tensor idWire terminalNode)) :=
      (h0.comp_left (tensor idWire terminalNode)).comp_right (tensor M₁ M₂)
        |>.congr_right (comp_assoc (tensor M₁ M₂) swapMol (tensor idWire terminalNode)).symm
    have hcomm : MolIso (comp (tensor M₁ M₂) swapMol) (tensor M₂ M₁) := by
      rw [hswap_eq]
      refine (comp_permMol_right (tensor M₁ M₂) (finAddCommEquiv 1 1)).trans ?_
      have hc0 : finAddCommEquiv 0 0 = Equiv.refl (Fin 0) := by
        ext i; exact Fin.elim0 i
      have hc := tensor_comm M₁ M₂
      change MolIso (relabelMol (finAddCommEquiv 0 0) (finAddCommEquiv 1 1) (tensor M₁ M₂))
        (tensor M₂ M₁) at hc
      rwa [hc0] at hc
    have h2 : MolIso (comp (comp (tensor M₁ M₂) swapMol) (tensor idWire terminalNode))
        (tensor (m₂ := 0) (n₂ := 0) M₂ (comp M₁ terminalNode)) :=
      (comp_congr hcomm (MolIso.refl _)).trans
        ((tensor_comp M₂ idWire M₁ terminalNode).symm.trans
          (tensor_congr (comp_id_right M₂) (MolIso.refl _)))
    exact (ForwardGarbReduces.of_forwardReduces h1).congr_right h2
      |>.trans (ForwardGarbReduces.shedGarb M₂ (comp M₁ terminalNode))

/-- Unrestricted bidirectional CCM reaction-or-`GARB` step (allowing both `+` and `-` enzymes and
arbitrary `GARB` introduction/removal). -/
inductive AllMovesGarbStep {α : Type u} {m n : ℕ} : Mol α m n → Mol α m n → Prop
  | iso {M₁ M₂ : Mol α m n} (h : MolIso M₁ M₂) : AllMovesGarbStep M₁ M₂
  | enzyme (e : Enzyme) {M₁ M₂ : Mol α m n} (h : EnzymeStep e M₁ M₂) : AllMovesGarbStep M₁ M₂
  | shedGarb {M₁ M₂ : Mol α m n} (G : Mol α 0 0)
      (h : MolIso M₁ (tensor (m₂ := 0) (n₂ := 0) M₂ G)) : AllMovesGarbStep M₁ M₂

/-- Bidirectional CCM equivalence with `GARB` (`φ⁻ + χ + φ⁺ + GARB`) collapses all `0 → 1`
molecules into a single equivalence class, demonstrating why CCM computation requires directed
forward rewriting (`ForwardGarbReduces`). -/
theorem eqvGen_allMoves_garb_collapses {α : Type u} (M₁ M₂ : Mol α 0 1) :
    Relation.EqvGen AllMovesGarbStep M₁ M₂ := by
  have hlift : ∀ {A B : Mol α 0 1}, ForwardGarbReduces A B →
      Relation.EqvGen AllMovesGarbStep A B := by
    intro A B h
    induction h with
    | iso hi => exact .rel _ _ (.iso hi)
    | step hs _ ih =>
      refine .trans _ _ _ ?_ ih
      cases hs with
      | move hm =>
        rcases hm with ⟨e, _, he⟩
        exact .rel _ _ (.enzyme e he)
      | shedGarb G hg => exact .rel _ _ (.shedGarb G hg)
  rcases cospan_forwardGarbReduces M₁ M₂ with ⟨N, hN₁, hN₂⟩
  exact .trans _ _ _ (.symm _ _ (hlift hN₁)) (hlift hN₂)

end CorePreservationAndCollapse

end

end Papers.arxiv_1309_6914
