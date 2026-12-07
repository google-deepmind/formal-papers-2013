module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.PortNet

import Mathlib.Data.Fin.Basic

/-!
# Boundary Relabeling and Disjoint Juxtaposition of Port-Graph Molecules

This module constructs boundary relabeling (`relabelMol`) and disjoint juxtaposition (`tensor`) on
Chemical Concrete Machine molecules (Definition 2.1, `arXiv:1309.6914v1`), proving `MolIso`
congruence, `Mol.IsPure` preservation, and monoidal coherence for closed `0 → 0` garbage molecules
(`tensor_emptyMol_right`, `tensor_garb_comm`, `tensor_garb_assoc`, `tensor_assoc`) under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-1309.6914».relabelMol`, `Papers.«arxiv-1309.6914».relabelMol_congr`,
  `Papers.«arxiv-1309.6914».relabelMol_isPure`: boundary port relabeling and its invariance laws.
- `Papers.«arxiv-1309.6914».tensor`, `Papers.«arxiv-1309.6914».tensor_congr`,
  `Papers.«arxiv-1309.6914».tensor_isPure`, `Papers.«arxiv-1309.6914».tensor_assoc`:
  disjoint union of molecules and general associativity up to `finAddAssocEquiv`.
- `Papers.«arxiv-1309.6914».tensor_emptyMol_right`, `Papers.«arxiv-1309.6914».tensor_garb_comm`,
  `Papers.«arxiv-1309.6914».tensor_garb_assoc`: monoidal unit, symmetry, and associativity laws for
  closed `0 → 0` garbage molecules (`GARB`).

## Source correspondence

- `concrete_machine.tex` (Definition 2.1, Definition 2.2):
  finite disconnected unions of molecules and `GARB` side-product collection (`arXiv:1309.6914v1`).
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section SpatialOperations

/-- Canonical associativity equivalence `Fin ((a + b) + c) ≃ Fin (a + (b + c))`. -/
@[expose] def finAddAssocEquiv (a b c : ℕ) : Fin ((a + b) + c) ≃ Fin (a + (b + c)) :=
  (finSumFinEquiv.symm.trans ((finSumFinEquiv.symm.sumCongr (Equiv.refl (Fin c))).trans
    (Equiv.sumAssoc (Fin a) (Fin b) (Fin c)))).trans
    (((Equiv.refl (Fin a)).sumCongr finSumFinEquiv).trans finSumFinEquiv)

lemma finAddAssocEquiv_inl_inl (a b c : ℕ) (i : Fin a) :
    finAddAssocEquiv a b c (finSumFinEquiv (.inl (finSumFinEquiv (.inl i)))) =
      finSumFinEquiv (.inl i) := by
  simp only [finAddAssocEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.refl_apply, Equiv.sumAssoc_apply_inl_inl]

lemma finAddAssocEquiv_inl_inr (a b c : ℕ) (j : Fin b) :
    finAddAssocEquiv a b c (finSumFinEquiv (.inl (finSumFinEquiv (.inr j)))) =
      finSumFinEquiv (.inr (finSumFinEquiv (.inl j))) := by
  simp only [finAddAssocEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.sumAssoc_apply_inl_inr]

lemma finAddAssocEquiv_inr (a b c : ℕ) (k : Fin c) :
    finAddAssocEquiv a b c (finSumFinEquiv (.inr k)) =
      finSumFinEquiv (.inr (finSumFinEquiv (.inr k))) := by
  simp only [finAddAssocEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inr, Equiv.refl_apply, Equiv.sumAssoc_apply_inr]

/-- Relabels the external incoming and outgoing boundary ports of `M` along `eIn` and `eOut`. -/
@[expose] def relabelMol {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂) (M : Mol α m₁ n₁) : Mol α m₂ n₂ where
  numNodes := M.numNodes
  node := M.node
  wire := (eIn.symm.sumCongr (Equiv.refl _)).trans (M.wire.trans (eOut.sumCongr (Equiv.refl _)))
  loops := M.loops

@[simp]
lemma relabelMol_numNodes {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂) (M : Mol α m₁ n₁) :
    (relabelMol eIn eOut M).numNodes = M.numNodes := rfl

lemma relabelMol_node {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂) (M : Mol α m₁ n₁) :
    (relabelMol eIn eOut M).node = M.node := rfl

@[simp]
lemma relabelMol_loops {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂) (M : Mol α m₁ n₁) :
    (relabelMol eIn eOut M).loops = M.loops := rfl

lemma relabelMol_wire_inl {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂) (M : Mol α m₁ n₁) (i : Fin m₂) :
    (relabelMol eIn eOut M).wire (.inl i) =
      (eOut.sumCongr (Equiv.refl (NodeInPort M.node))) (M.wire (.inl (eIn.symm i))) := rfl

lemma relabelMol_wire_inr {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂) (M : Mol α m₁ n₁)
    (p : NodeOutPort M.node) :
    (relabelMol eIn eOut M).wire (.inr p) =
      (eOut.sumCongr (Equiv.refl (NodeInPort M.node))) (M.wire (.inr p)) := rfl

/-- `relabelMol` preserves `MolIso`. -/
theorem relabelMol_congr {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂)
    {M₁ M₂ : Mol α m₁ n₁} (h : MolIso M₁ M₂) :
    MolIso (relabelMol eIn eOut M₁) (relabelMol eIn eOut M₂) := by
  rcases h with ⟨hl, σ, hnode, hwire⟩
  refine ⟨hl, σ, hnode, fun x ↦ ?_⟩
  rcases x with i | (p : NodeOutPort M₁.node)
  · have h1 := hwire (.inl (eIn.symm i))
    change ((Equiv.refl (Fin n₂)).sumCongr (nodeInEquiv σ hnode))
        ((relabelMol eIn eOut M₁).wire (.inl i)) =
      (relabelMol eIn eOut M₂).wire (.inl i)
    rw [relabelMol_wire_inl, relabelMol_wire_inl]
    change ((Equiv.refl (Fin n₁)).sumCongr (nodeInEquiv σ hnode)) (M₁.wire (.inl (eIn.symm i))) =
      M₂.wire (.inl (eIn.symm i)) at h1
    rw [← h1]
    cases M₁.wire (.inl (eIn.symm i)) <;> rfl
  · have h1 := hwire (.inr p)
    change ((Equiv.refl (Fin n₂)).sumCongr (nodeInEquiv σ hnode))
        ((eOut.sumCongr (Equiv.refl (NodeInPort M₁.node))) (M₁.wire (.inr p))) =
      (eOut.sumCongr (Equiv.refl (NodeInPort M₂.node))) (M₂.wire (.inr (nodeOutEquiv σ hnode p)))
    change ((Equiv.refl (Fin n₁)).sumCongr (nodeInEquiv σ hnode)) (M₁.wire (.inr p)) =
      M₂.wire (.inr (nodeOutEquiv σ hnode p)) at h1
    rw [← h1]
    cases M₁.wire (.inr p) <;> rfl

/-- `relabelMol` by identity equivalences is isomorphic to the original molecule. -/
theorem relabelMol_refl {α : Type u} {m n : ℕ} (M : Mol α m n) :
    MolIso (relabelMol (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) M) M := by
  have hnode : ∀ v : Fin M.numNodes, M.node (Equiv.refl (Fin M.numNodes) v) = M.node v :=
    fun _ ↦ rfl
  refine ⟨rfl, Equiv.refl (Fin M.numNodes), hnode, fun x ↦ ?_⟩
  have hout : nodeOutEquiv (Equiv.refl (Fin M.numNodes)) hnode =
      Equiv.refl (NodeOutPort M.node) := by
    ext p : 1
    exact sigma_fin_ext rfl rfl
  have hin : nodeInEquiv (Equiv.refl (Fin M.numNodes)) hnode =
      Equiv.refl (NodeInPort M.node) := by
    ext p : 1
    exact sigma_fin_ext rfl rfl
  rcases x with i | (p : NodeOutPort M.node)
  · change ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv (Equiv.refl _) hnode))
        ((relabelMol (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) M).wire (.inl i)) =
      M.wire (.inl i)
    rw [hin, relabelMol_wire_inl]
    change ((Equiv.refl (Fin n)).sumCongr (Equiv.refl _))
        (((Equiv.refl (Fin n)).sumCongr (Equiv.refl _)) (M.wire (.inl i))) = M.wire (.inl i)
    cases M.wire (.inl i) <;> rfl
  · change ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv (Equiv.refl _) hnode))
        (((Equiv.refl (Fin n)).sumCongr (Equiv.refl _)) (M.wire (.inr p))) =
      M.wire (.inr (nodeOutEquiv (Equiv.refl _) hnode p))
    rw [hin, hout, Equiv.refl_apply]
    cases M.wire (.inr p) <;> rfl

/-- `relabelMol` composes contravariantly/covariantly with equivalences. -/
theorem relabelMol_relabelMol {α : Type u} {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (eIn₁ : Fin m₁ ≃ Fin m₂) (eOut₁ : Fin n₁ ≃ Fin n₂)
    (eIn₂ : Fin m₂ ≃ Fin m₃) (eOut₂ : Fin n₂ ≃ Fin n₃) (M : Mol α m₁ n₁) :
    MolIso (relabelMol eIn₂ eOut₂ (relabelMol eIn₁ eOut₁ M))
      (relabelMol (eIn₁.trans eIn₂) (eOut₁.trans eOut₂) M) := by
  have hnode : ∀ v : Fin M.numNodes, M.node (Equiv.refl (Fin M.numNodes) v) = M.node v :=
    fun _ ↦ rfl
  refine ⟨rfl, Equiv.refl (Fin M.numNodes), hnode, fun x ↦ ?_⟩
  have hout : nodeOutEquiv (Equiv.refl (Fin M.numNodes)) hnode =
      Equiv.refl (NodeOutPort M.node) := by
    ext p : 1
    exact sigma_fin_ext rfl rfl
  have hin : nodeInEquiv (Equiv.refl (Fin M.numNodes)) hnode =
      Equiv.refl (NodeInPort M.node) := by
    ext p : 1
    exact sigma_fin_ext rfl rfl
  rcases x with i | (p : NodeOutPort M.node)
  · change ((Equiv.refl (Fin n₃)).sumCongr (nodeInEquiv (Equiv.refl _) hnode))
        ((relabelMol eIn₂ eOut₂ (relabelMol eIn₁ eOut₁ M)).wire (.inl i)) =
      (relabelMol (eIn₁.trans eIn₂) (eOut₁.trans eOut₂) M).wire (.inl i)
    rw [hin, relabelMol_wire_inl, relabelMol_wire_inl, relabelMol_wire_inl]
    have hsymm : (eIn₁.trans eIn₂).symm i = eIn₁.symm (eIn₂.symm i) := rfl
    rw [hsymm]
    cases M.wire (.inl (eIn₁.symm (eIn₂.symm i))) <;> rfl
  · change ((Equiv.refl (Fin n₃)).sumCongr (nodeInEquiv (Equiv.refl _) hnode))
        ((eOut₂.sumCongr (Equiv.refl _)) ((eOut₁.sumCongr (Equiv.refl _)) (M.wire (.inr p)))) =
      ((eOut₁.trans eOut₂).sumCongr (Equiv.refl _))
        (M.wire (.inr (nodeOutEquiv (Equiv.refl _) hnode p)))
    rw [hin, hout, Equiv.refl_apply]
    cases M.wire (.inr p) <;> rfl

/-- `relabelMol` preserves `Mol.IsPure`. -/
@[simp]
theorem relabelMol_isPure {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂) (M : Mol α m₁ n₁) :
    (relabelMol eIn eOut M).IsPure ↔ M.IsPure :=
  (Iff.rfl : (relabelMol eIn eOut M).IsPure ↔ M.IsPure)

/-- Node indexing of the disjoint juxtaposition `tensor M₁ M₂`. -/
@[expose] def tensorNode {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) (v : Fin (M₁.numNodes + M₂.numNodes)) : NodeKind α :=
  Sum.elim M₁.node M₂.node (finSumFinEquiv.symm v)

lemma tensorNode_inl {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) (v₁ : Fin M₁.numNodes) :
    tensorNode M₁ M₂ (finSumFinEquiv (.inl v₁)) = M₁.node v₁ := by
  change Sum.elim M₁.node M₂.node (finSumFinEquiv.symm (finSumFinEquiv (.inl v₁))) = M₁.node v₁
  rw [finSumFinEquiv.symm_apply_apply]
  rfl

lemma tensorNode_inr {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) (v₂ : Fin M₂.numNodes) :
    tensorNode M₁ M₂ (finSumFinEquiv (.inr v₂)) = M₂.node v₂ := by
  change Sum.elim M₁.node M₂.node (finSumFinEquiv.symm (finSumFinEquiv (.inr v₂))) = M₂.node v₂
  rw [finSumFinEquiv.symm_apply_apply]
  rfl

@[simp]
lemma tensorNode_castAdd {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) (v₁ : Fin M₁.numNodes) :
    tensorNode M₁ M₂ (Fin.castAdd M₂.numNodes v₁) = M₁.node v₁ :=
  tensorNode_inl M₁ M₂ v₁

@[simp]
lemma tensorNode_natAdd {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) (v₂ : Fin M₂.numNodes) :
    tensorNode M₁ M₂ (Fin.natAdd M₁.numNodes v₂) = M₂.node v₂ :=
  tensorNode_inr M₁ M₂ v₂

/-- Auxiliary inverse of `tensorOutEquiv` on `(Fin M₁.numNodes ⊕ Fin M₂.numNodes)`. -/
@[expose] def tensorOutInv {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) :
    (s : Fin M₁.numNodes ⊕ Fin M₂.numNodes) →
      Fin (Sum.elim M₁.node M₂.node s).outArity →
      NodeOutPort M₁.node ⊕ NodeOutPort M₂.node
  | .inl v₁, j₁ => .inl ⟨v₁, j₁⟩
  | .inr v₂, j₂ => .inr ⟨v₂, j₂⟩

/-- Characterization of `tensorOutInv` on `.inl` and `.inr` indices. -/
lemma tensorOutInv_gen {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂)
    (s : Fin M₁.numNodes ⊕ Fin M₂.numNodes) :
    (∀ (v₁ : Fin M₁.numNodes), s = .inl v₁ →
      ∀ (j : Fin (Sum.elim M₁.node M₂.node s).outArity) (j₁ : Fin (M₁.node v₁).outArity),
        j.1 = j₁.1 → tensorOutInv M₁ M₂ s j = .inl ⟨v₁, j₁⟩) ∧
    (∀ (v₂ : Fin M₂.numNodes), s = .inr v₂ →
      ∀ (j : Fin (Sum.elim M₁.node M₂.node s).outArity) (j₂ : Fin (M₂.node v₂).outArity),
        j.1 = j₂.1 → tensorOutInv M₁ M₂ s j = .inr ⟨v₂, j₂⟩) := by
  cases s with
  | inl v₁ =>
    constructor
    · intro v₁' h j j₁ hj
      have hv : v₁ = v₁' := Sum.inl.inj h
      subst hv
      cases Fin.ext hj
      rfl
    · intro _ h
      cases h
  | inr v₂ =>
    constructor
    · intro _ h
      cases h
    · intro v₂' h j j₂ hj
      have hv : v₂ = v₂' := Sum.inr.inj h
      subst hv
      cases Fin.ext hj
      rfl

/-- Auxiliary inverse of `tensorInEquiv` on `(Fin M₁.numNodes ⊕ Fin M₂.numNodes)`. -/
@[expose] def tensorInInv {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) :
    (s : Fin M₁.numNodes ⊕ Fin M₂.numNodes) →
      Fin (Sum.elim M₁.node M₂.node s).inArity →
      NodeInPort M₁.node ⊕ NodeInPort M₂.node
  | .inl v₁, j₁ => .inl ⟨v₁, j₁⟩
  | .inr v₂, j₂ => .inr ⟨v₂, j₂⟩

/-- Characterization of `tensorInInv` on `.inl` and `.inr` indices. -/
lemma tensorInInv_gen {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂)
    (s : Fin M₁.numNodes ⊕ Fin M₂.numNodes) :
    (∀ (v₁ : Fin M₁.numNodes), s = .inl v₁ →
      ∀ (j : Fin (Sum.elim M₁.node M₂.node s).inArity) (j₁ : Fin (M₁.node v₁).inArity),
        j.1 = j₁.1 → tensorInInv M₁ M₂ s j = .inl ⟨v₁, j₁⟩) ∧
    (∀ (v₂ : Fin M₂.numNodes), s = .inr v₂ →
      ∀ (j : Fin (Sum.elim M₁.node M₂.node s).inArity) (j₂ : Fin (M₂.node v₂).inArity),
        j.1 = j₂.1 → tensorInInv M₁ M₂ s j = .inr ⟨v₂, j₂⟩) := by
  cases s with
  | inl v₁ =>
    constructor
    · intro v₁' h j j₁ hj
      have hv : v₁ = v₁' := Sum.inl.inj h
      subst hv
      cases Fin.ext hj
      rfl
    · intro _ h
      cases h
  | inr v₂ =>
    constructor
    · intro _ h
      cases h
    · intro v₂' h j j₂ hj
      have hv : v₂ = v₂' := Sum.inr.inj h
      subst hv
      cases Fin.ext hj
      rfl

/-- Outgoing node-port equivalence for `tensor M₁ M₂`. -/
@[expose] def tensorOutEquiv {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) :
    (NodeOutPort M₁.node ⊕ NodeOutPort M₂.node) ≃ NodeOutPort (tensorNode M₁ M₂) where
  toFun
    | .inl ⟨v₁, j₁⟩ => ⟨finSumFinEquiv (.inl v₁), Fin.cast (by simp) j₁⟩
    | .inr ⟨v₂, j₂⟩ => ⟨finSumFinEquiv (.inr v₂), Fin.cast (by simp) j₂⟩
  invFun p := tensorOutInv M₁ M₂ (finSumFinEquiv.symm p.1) p.2
  left_inv
    | .inl ⟨v₁, j₁⟩ =>
      (tensorOutInv_gen M₁ M₂ _).1 v₁ (finSumFinEquiv.symm_apply_apply (.inl v₁)) _ j₁ rfl
    | .inr ⟨v₂, j₂⟩ =>
      (tensorOutInv_gen M₁ M₂ _).2 v₂ (finSumFinEquiv.symm_apply_apply (.inr v₂)) _ j₂ rfl
  right_inv p := by
    rcases p with ⟨v, j⟩
    obtain ⟨v₁ | v₂, rfl⟩ := finSumFinEquiv.surjective v
    · have h := (tensorOutInv_gen M₁ M₂ (finSumFinEquiv.symm (finSumFinEquiv (.inl v₁)))).1
        v₁ (finSumFinEquiv.symm_apply_apply (.inl v₁)) j (Fin.cast (by simp) j) rfl
      change (match tensorOutInv M₁ M₂ (finSumFinEquiv.symm (finSumFinEquiv (.inl v₁))) j with
        | .inl ⟨v₁, j₁⟩ =>
          (⟨finSumFinEquiv (.inl v₁), Fin.cast _ j₁⟩ : NodeOutPort (tensorNode M₁ M₂))
        | .inr ⟨v₂, j₂⟩ => ⟨finSumFinEquiv (.inr v₂), Fin.cast _ j₂⟩) = _
      rw [h]
      exact sigma_fin_ext rfl rfl
    · have h := (tensorOutInv_gen M₁ M₂ (finSumFinEquiv.symm (finSumFinEquiv (.inr v₂)))).2
        v₂ (finSumFinEquiv.symm_apply_apply (.inr v₂)) j (Fin.cast (by simp) j) rfl
      change (match tensorOutInv M₁ M₂ (finSumFinEquiv.symm (finSumFinEquiv (.inr v₂))) j with
        | .inl ⟨v₁, j₁⟩ =>
          (⟨finSumFinEquiv (.inl v₁), Fin.cast _ j₁⟩ : NodeOutPort (tensorNode M₁ M₂))
        | .inr ⟨v₂, j₂⟩ => ⟨finSumFinEquiv (.inr v₂), Fin.cast _ j₂⟩) = _
      rw [h]
      exact sigma_fin_ext rfl rfl

/-- Incoming node-port equivalence for `tensor M₁ M₂`. -/
@[expose] def tensorInEquiv {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) :
    (NodeInPort M₁.node ⊕ NodeInPort M₂.node) ≃ NodeInPort (tensorNode M₁ M₂) where
  toFun
    | .inl ⟨v₁, j₁⟩ => ⟨finSumFinEquiv (.inl v₁), Fin.cast (by simp) j₁⟩
    | .inr ⟨v₂, j₂⟩ => ⟨finSumFinEquiv (.inr v₂), Fin.cast (by simp) j₂⟩
  invFun p := tensorInInv M₁ M₂ (finSumFinEquiv.symm p.1) p.2
  left_inv
    | .inl ⟨v₁, j₁⟩ =>
      (tensorInInv_gen M₁ M₂ _).1 v₁ (finSumFinEquiv.symm_apply_apply (.inl v₁)) _ j₁ rfl
    | .inr ⟨v₂, j₂⟩ =>
      (tensorInInv_gen M₁ M₂ _).2 v₂ (finSumFinEquiv.symm_apply_apply (.inr v₂)) _ j₂ rfl
  right_inv p := by
    rcases p with ⟨v, j⟩
    obtain ⟨v₁ | v₂, rfl⟩ := finSumFinEquiv.surjective v
    · have h := (tensorInInv_gen M₁ M₂ (finSumFinEquiv.symm (finSumFinEquiv (.inl v₁)))).1
        v₁ (finSumFinEquiv.symm_apply_apply (.inl v₁)) j (Fin.cast (by simp) j) rfl
      change (match tensorInInv M₁ M₂ (finSumFinEquiv.symm (finSumFinEquiv (.inl v₁))) j with
        | .inl ⟨v₁, j₁⟩ =>
          (⟨finSumFinEquiv (.inl v₁), Fin.cast _ j₁⟩ : NodeInPort (tensorNode M₁ M₂))
        | .inr ⟨v₂, j₂⟩ => ⟨finSumFinEquiv (.inr v₂), Fin.cast _ j₂⟩) = _
      rw [h]
      exact sigma_fin_ext rfl rfl
    · have h := (tensorInInv_gen M₁ M₂ (finSumFinEquiv.symm (finSumFinEquiv (.inr v₂)))).2
        v₂ (finSumFinEquiv.symm_apply_apply (.inr v₂)) j (Fin.cast (by simp) j) rfl
      change (match tensorInInv M₁ M₂ (finSumFinEquiv.symm (finSumFinEquiv (.inr v₂))) j with
        | .inl ⟨v₁, j₁⟩ =>
          (⟨finSumFinEquiv (.inl v₁), Fin.cast _ j₁⟩ : NodeInPort (tensorNode M₁ M₂))
        | .inr ⟨v₂, j₂⟩ => ⟨finSumFinEquiv (.inr v₂), Fin.cast _ j₂⟩) = _
      rw [h]
      exact sigma_fin_ext rfl rfl

/-- Port-wiring bijection of `tensor M₁ M₂`. -/
@[expose] def tensorWire {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) :
    (Fin (m₁ + m₂) ⊕ NodeOutPort (tensorNode M₁ M₂)) ≃
      (Fin (n₁ + n₂) ⊕ NodeInPort (tensorNode M₁ M₂)) :=
  let eSrc : (Fin (m₁ + m₂) ⊕ NodeOutPort (tensorNode M₁ M₂)) ≃
      ((Fin m₁ ⊕ NodeOutPort M₁.node) ⊕ (Fin m₂ ⊕ NodeOutPort M₂.node)) :=
    (finSumFinEquiv.symm.sumCongr (tensorOutEquiv M₁ M₂).symm).trans
      (Equiv.sumSumSumComm _ _ _ _)
  let eTgt : ((Fin n₁ ⊕ NodeInPort M₁.node) ⊕ (Fin n₂ ⊕ NodeInPort M₂.node)) ≃
      (Fin (n₁ + n₂) ⊕ NodeInPort (tensorNode M₁ M₂)) :=
    (Equiv.sumSumSumComm _ _ _ _).trans
      (finSumFinEquiv.sumCongr (tensorInEquiv M₁ M₂))
  eSrc.trans ((M₁.wire.sumCongr M₂.wire).trans eTgt)

/-- Disjoint juxtaposition (finite union) of two molecules `M₁` and `M₂` (Definition 2.1). -/
@[expose] def tensor {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) : Mol α (m₁ + m₂) (n₁ + n₂) where
  numNodes := M₁.numNodes + M₂.numNodes
  node := tensorNode M₁ M₂
  wire := tensorWire M₁ M₂
  loops := M₁.loops + M₂.loops

@[simp]
lemma tensor_numNodes {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) :
    (tensor M₁ M₂).numNodes = M₁.numNodes + M₂.numNodes := rfl

lemma tensor_node {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) :
    (tensor M₁ M₂).node = tensorNode M₁ M₂ := rfl

@[simp]
lemma tensor_loops {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) :
    (tensor M₁ M₂).loops = M₁.loops + M₂.loops := rfl

/-- `tensor M₁ M₂` is pure when both `M₁` and `M₂` are pure. -/
theorem tensor_isPure {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    {M₁ : Mol α m₁ n₁} {M₂ : Mol α m₂ n₂} (h₁ : M₁.IsPure) (h₂ : M₂.IsPure) :
    (tensor M₁ M₂).IsPure := by
  intro v
  change (tensorNode M₁ M₂ v).isPure = true
  obtain ⟨v₁ | v₂, rfl⟩ := finSumFinEquiv.surjective v
  · rw [tensorNode_inl]
    exact h₁ v₁
  · rw [tensorNode_inr]
    exact h₂ v₂

lemma tensor_wire_inl_inl {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) (i₁ : Fin m₁) :
    (tensor M₁ M₂).wire (.inl (finSumFinEquiv (.inl i₁))) =
      match M₁.wire (.inl i₁) with
      | .inl o₁ => .inl (finSumFinEquiv (.inl o₁))
      | .inr q₁ => .inr (tensorInEquiv M₁ M₂ (.inl q₁)) := by
  change (tensorWire M₁ M₂).toFun (.inl (finSumFinEquiv (.inl i₁))) = _
  simp only [tensorWire, Equiv.toFun_as_coe, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    finSumFinEquiv.symm_apply_apply]
  change Sum.map (⇑finSumFinEquiv) (⇑(tensorInEquiv M₁ M₂))
    ((Equiv.sumSumSumComm _ _ _ _) (.inl (M₁.wire (.inl i₁)))) = _
  cases h : M₁.wire (.inl i₁) <;> rfl

lemma tensor_wire_inl_inr {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) (i₂ : Fin m₂) :
    (tensor M₁ M₂).wire (.inl (finSumFinEquiv (.inr i₂))) =
      match M₂.wire (.inl i₂) with
      | .inl o₂ => .inl (finSumFinEquiv (.inr o₂))
      | .inr q₂ => .inr (tensorInEquiv M₁ M₂ (.inr q₂)) := by
  change (tensorWire M₁ M₂).toFun (.inl (finSumFinEquiv (.inr i₂))) = _
  simp only [tensorWire, Equiv.toFun_as_coe, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    finSumFinEquiv.symm_apply_apply]
  change Sum.map (⇑finSumFinEquiv) (⇑(tensorInEquiv M₁ M₂))
    ((Equiv.sumSumSumComm _ _ _ _) (.inr (M₂.wire (.inl i₂)))) = _
  cases h : M₂.wire (.inl i₂) <;> rfl

lemma tensor_wire_inr_inl {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) (p₁ : NodeOutPort M₁.node) :
    (tensor M₁ M₂).wire (.inr (tensorOutEquiv M₁ M₂ (.inl p₁))) =
      match M₁.wire (.inr p₁) with
      | .inl o₁ => .inl (finSumFinEquiv (.inl o₁))
      | .inr q₁ => .inr (tensorInEquiv M₁ M₂ (.inl q₁)) := by
  change (tensorWire M₁ M₂).toFun (.inr (tensorOutEquiv M₁ M₂ (.inl p₁))) = _
  simp only [tensorWire, Equiv.toFun_as_coe, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.symm_apply_apply]
  change Sum.map (⇑finSumFinEquiv) (⇑(tensorInEquiv M₁ M₂))
    ((Equiv.sumSumSumComm _ _ _ _) (.inl (M₁.wire (.inr p₁)))) = _
  cases h : M₁.wire (.inr p₁) <;> rfl

lemma tensor_wire_inr_inr {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) (p₂ : NodeOutPort M₂.node) :
    (tensor M₁ M₂).wire (.inr (tensorOutEquiv M₁ M₂ (.inr p₂))) =
      match M₂.wire (.inr p₂) with
      | .inl o₂ => .inl (finSumFinEquiv (.inr o₂))
      | .inr q₂ => .inr (tensorInEquiv M₁ M₂ (.inr q₂)) := by
  change (tensorWire M₁ M₂).toFun (.inr (tensorOutEquiv M₁ M₂ (.inr p₂))) = _
  simp only [tensorWire, Equiv.toFun_as_coe, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.symm_apply_apply]
  change Sum.map (⇑finSumFinEquiv) (⇑(tensorInEquiv M₁ M₂))
    ((Equiv.sumSumSumComm _ _ _ _) (.inr (M₂.wire (.inr p₂)))) = _
  cases h : M₂.wire (.inr p₂) <;> rfl

/-- Congruence of `tensor` with respect to `MolIso`. -/
theorem tensor_congr {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    {M₁ M₁' : Mol α m₁ n₁} {M₂ M₂' : Mol α m₂ n₂}
    (h₁ : MolIso M₁ M₁') (h₂ : MolIso M₂ M₂') :
    MolIso (tensor M₁ M₂) (tensor M₁' M₂') := by
  rcases h₁ with ⟨hl₁, σ₁, hn₁, hw₁⟩
  rcases h₂ with ⟨hl₂, σ₂, hn₂, hw₂⟩
  let σ : Fin (M₁.numNodes + M₂.numNodes) ≃ Fin (M₁'.numNodes + M₂'.numNodes) :=
    finSumFinEquiv.symm.trans ((σ₁.sumCongr σ₂).trans finSumFinEquiv)
  have hσ_inl : ∀ v₁ : Fin M₁.numNodes,
      σ (finSumFinEquiv (.inl v₁)) = finSumFinEquiv (.inl (σ₁ v₁)) := by
    intro v₁
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
  have hσ_inr : ∀ v₂ : Fin M₂.numNodes,
      σ (finSumFinEquiv (.inr v₂)) = finSumFinEquiv (.inr (σ₂ v₂)) := by
    intro v₂
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
  have hnode : ∀ v, (tensor M₁' M₂').node (σ v) = (tensor M₁ M₂).node v := by
    intro v
    dsimp only [tensor]
    obtain ⟨v₁ | v₂, rfl⟩ := finSumFinEquiv.surjective v
    · rw [hσ_inl]
      simpa using hn₁ v₁
    · rw [hσ_inr]
      simpa using hn₂ v₂
  refine ⟨by dsimp [tensor]; omega, σ, hnode, fun x ↦ ?_⟩
  have hout_comm : ∀ s : NodeOutPort M₁.node ⊕ NodeOutPort M₂.node,
      nodeOutEquiv σ hnode (tensorOutEquiv M₁ M₂ s) =
        tensorOutEquiv M₁' M₂' ((nodeOutEquiv σ₁ hn₁).sumCongr (nodeOutEquiv σ₂ hn₂) s) := by
    rintro (⟨v₁, j₁⟩ | ⟨v₂, j₂⟩)
    · exact sigma_fin_ext (hσ_inl v₁) rfl
    · exact sigma_fin_ext (hσ_inr v₂) rfl
  have hin_comm : ∀ s : NodeInPort M₁.node ⊕ NodeInPort M₂.node,
      nodeInEquiv σ hnode (tensorInEquiv M₁ M₂ s) =
        tensorInEquiv M₁' M₂' ((nodeInEquiv σ₁ hn₁).sumCongr (nodeInEquiv σ₂ hn₂) s) := by
    rintro (⟨v₁, j₁⟩ | ⟨v₂, j₂⟩)
    · exact sigma_fin_ext (hσ_inl v₁) rfl
    · exact sigma_fin_ext (hσ_inr v₂) rfl
  rcases x with ib | p
  · obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective ib
    · have h1 := hw₁ (.inl i₁)
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
          ((tensor M₁ M₂).wire (.inl (finSumFinEquiv (.inl i₁)))) =
        (tensor M₁' M₂').wire (.inl (finSumFinEquiv (.inl i₁)))
      rw [tensor_wire_inl_inl, tensor_wire_inl_inl]
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ₁ hn₁)) (M₁.wire (.inl i₁)) =
        M₁'.wire (.inl i₁) at h1
      rw [← h1]
      cases M₁.wire (.inl i₁) with
      | inl o₁ => rfl
      | inr q₁ => exact congrArg Sum.inr (hin_comm (.inl q₁))
    · have h2 := hw₂ (.inl i₂)
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
          ((tensor M₁ M₂).wire (.inl (finSumFinEquiv (.inr i₂)))) =
        (tensor M₁' M₂').wire (.inl (finSumFinEquiv (.inr i₂)))
      rw [tensor_wire_inl_inr, tensor_wire_inl_inr]
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ₂ hn₂)) (M₂.wire (.inl i₂)) =
        M₂'.wire (.inl i₂) at h2
      rw [← h2]
      cases M₂.wire (.inl i₂) with
      | inl o₂ => rfl
      | inr q₂ => exact congrArg Sum.inr (hin_comm (.inr q₂))
  · obtain ⟨p₁ | p₂, rfl⟩ := (tensorOutEquiv M₁ M₂).surjective p
    · have h1 := hw₁ (.inr p₁)
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
          ((tensor M₁ M₂).wire (.inr (tensorOutEquiv M₁ M₂ (.inl p₁)))) =
        (tensor M₁' M₂').wire (.inr (nodeOutEquiv σ hnode (tensorOutEquiv M₁ M₂ (.inl p₁))))
      rw [hout_comm (.inl p₁), tensor_wire_inr_inl]
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode)) _ =
        (tensor M₁' M₂').wire (.inr (tensorOutEquiv M₁' M₂' (.inl (nodeOutEquiv σ₁ hn₁ p₁))))
      rw [tensor_wire_inr_inl]
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ₁ hn₁)) (M₁.wire (.inr p₁)) =
        M₁'.wire (.inr (nodeOutEquiv σ₁ hn₁ p₁)) at h1
      rw [← h1]
      cases M₁.wire (.inr p₁) with
      | inl o₁ => rfl
      | inr q₁ => exact congrArg Sum.inr (hin_comm (.inl q₁))
    · have h2 := hw₂ (.inr p₂)
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
          ((tensor M₁ M₂).wire (.inr (tensorOutEquiv M₁ M₂ (.inr p₂)))) =
        (tensor M₁' M₂').wire (.inr (nodeOutEquiv σ hnode (tensorOutEquiv M₁ M₂ (.inr p₂))))
      rw [hout_comm (.inr p₂), tensor_wire_inr_inr]
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode)) _ =
        (tensor M₁' M₂').wire (.inr (tensorOutEquiv M₁' M₂' (.inr (nodeOutEquiv σ₂ hn₂ p₂))))
      rw [tensor_wire_inr_inr]
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ₂ hn₂)) (M₂.wire (.inr p₂)) =
        M₂'.wire (.inr (nodeOutEquiv σ₂ hn₂ p₂)) at h2
      rw [← h2]
      cases M₂.wire (.inr p₂) with
      | inl o₂ => rfl
      | inr q₂ => exact congrArg Sum.inr (hin_comm (.inr q₂))

/-- General associativity of `tensor`: `tensor (tensor M₁ M₂) M₃`, relabeled along
`finAddAssocEquiv`, is isomorphic to `tensor M₁ (tensor M₂ M₃)`. -/
theorem tensor_assoc {α : Type u} {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) (M₃ : Mol α m₃ n₃) :
    MolIso
      (relabelMol (finAddAssocEquiv m₁ m₂ m₃) (finAddAssocEquiv n₁ n₂ n₃)
        (tensor (tensor M₁ M₂) M₃))
      (tensor M₁ (tensor M₂ M₃)) := by
  let σ : Fin ((M₁.numNodes + M₂.numNodes) + M₃.numNodes) ≃
      Fin (M₁.numNodes + (M₂.numNodes + M₃.numNodes)) :=
    finAddAssocEquiv M₁.numNodes M₂.numNodes M₃.numNodes
  have hnode : ∀ v,
      (tensor M₁ (tensor M₂ M₃)).node (σ v) =
        (relabelMol (finAddAssocEquiv m₁ m₂ m₃) (finAddAssocEquiv n₁ n₂ n₃)
          (tensor (tensor M₁ M₂) M₃)).node v := by
    intro v
    change tensorNode M₁ (tensor M₂ M₃) (σ v) = tensorNode (tensor M₁ M₂) M₃ v
    obtain ⟨va | v₃, rfl⟩ := finSumFinEquiv.surjective v
    · obtain ⟨v₁ | v₂, rfl⟩ := finSumFinEquiv.surjective va
      · rw [show σ (finSumFinEquiv (.inl (finSumFinEquiv (.inl v₁)))) = finSumFinEquiv (.inl v₁)
            from finAddAssocEquiv_inl_inl _ _ _ v₁]
        erw [tensorNode_inl, tensorNode_inl, tensor_node, tensorNode_inl]
      · rw [show σ (finSumFinEquiv (.inl (finSumFinEquiv (.inr v₂)))) =
              finSumFinEquiv (.inr (finSumFinEquiv (.inl v₂)))
            from finAddAssocEquiv_inl_inr _ _ _ v₂]
        erw [tensorNode_inr, tensor_node, tensorNode_inl, tensorNode_inl, tensor_node,
          tensorNode_inr]
    · rw [show σ (finSumFinEquiv (.inr v₃)) = finSumFinEquiv (.inr (finSumFinEquiv (.inr v₃)))
          from finAddAssocEquiv_inr _ _ _ v₃]
      erw [tensorNode_inr, tensor_node, tensorNode_inr, tensorNode_inr]
  refine ⟨Nat.add_assoc M₁.loops M₂.loops M₃.loops, σ, hnode, fun x ↦ ?_⟩
  rcases x with i | p
  · obtain ⟨i₁ | ib, rfl⟩ := finSumFinEquiv.surjective i
    · have hsymm : (finAddAssocEquiv m₁ m₂ m₃).symm (finSumFinEquiv (.inl i₁)) =
          finSumFinEquiv (.inl (finSumFinEquiv (.inl i₁))) :=
        (Equiv.symm_apply_eq _).mpr (finAddAssocEquiv_inl_inl m₁ m₂ m₃ i₁).symm
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
          ((finAddAssocEquiv n₁ n₂ n₃).sumCongr (Equiv.refl _)
            ((tensor (tensor M₁ M₂) M₃).wire
              (.inl ((finAddAssocEquiv m₁ m₂ m₃).symm (finSumFinEquiv (.inl i₁)))))) =
        (tensor M₁ (tensor M₂ M₃)).wire (.inl (finSumFinEquiv (.inl i₁)))
      rw [hsymm]
      erw [tensor_wire_inl_inl, tensor_wire_inl_inl, tensor_wire_inl_inl]
      cases M₁.wire (.inl i₁) with
      | inl o₁ =>
        exact congrArg Sum.inl (finAddAssocEquiv_inl_inl n₁ n₂ n₃ o₁)
      | inr q₁ =>
        rcases q₁ with ⟨w₁, k₁⟩
        exact congrArg Sum.inr (sigma_fin_ext (finAddAssocEquiv_inl_inl _ _ _ w₁) rfl)
    · obtain ⟨i₂ | i₃, rfl⟩ := finSumFinEquiv.surjective ib
      · have hsymm : (finAddAssocEquiv m₁ m₂ m₃).symm
            (finSumFinEquiv (.inr (finSumFinEquiv (.inl i₂)))) =
            finSumFinEquiv (.inl (finSumFinEquiv (.inr i₂))) :=
          (Equiv.symm_apply_eq _).mpr (finAddAssocEquiv_inl_inr m₁ m₂ m₃ i₂).symm
        change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
            ((finAddAssocEquiv n₁ n₂ n₃).sumCongr (Equiv.refl _)
              ((tensor (tensor M₁ M₂) M₃).wire
                (.inl ((finAddAssocEquiv m₁ m₂ m₃).symm
                  (finSumFinEquiv (.inr (finSumFinEquiv (.inl i₂)))))))) =
          (tensor M₁ (tensor M₂ M₃)).wire (.inl (finSumFinEquiv (.inr (finSumFinEquiv (.inl i₂)))))
        rw [hsymm]
        erw [tensor_wire_inl_inl, tensor_wire_inl_inr, tensor_wire_inl_inr, tensor_wire_inl_inl]
        cases M₂.wire (.inl i₂) with
        | inl o₂ =>
          exact congrArg Sum.inl (finAddAssocEquiv_inl_inr n₁ n₂ n₃ o₂)
        | inr q₂ =>
          rcases q₂ with ⟨w₂, k₂⟩
          exact congrArg Sum.inr (sigma_fin_ext (finAddAssocEquiv_inl_inr _ _ _ w₂) rfl)
      · have hsymm : (finAddAssocEquiv m₁ m₂ m₃).symm
            (finSumFinEquiv (.inr (finSumFinEquiv (.inr i₃)))) =
            finSumFinEquiv (.inr i₃) :=
          (Equiv.symm_apply_eq _).mpr (finAddAssocEquiv_inr m₁ m₂ m₃ i₃).symm
        change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
            ((finAddAssocEquiv n₁ n₂ n₃).sumCongr (Equiv.refl _)
              ((tensor (tensor M₁ M₂) M₃).wire
                (.inl ((finAddAssocEquiv m₁ m₂ m₃).symm
                  (finSumFinEquiv (.inr (finSumFinEquiv (.inr i₃)))))))) =
          (tensor M₁ (tensor M₂ M₃)).wire (.inl (finSumFinEquiv (.inr (finSumFinEquiv (.inr i₃)))))
        rw [hsymm]
        erw [tensor_wire_inl_inr, tensor_wire_inl_inr, tensor_wire_inl_inr]
        cases M₃.wire (.inl i₃) with
        | inl o₃ =>
          exact congrArg Sum.inl (finAddAssocEquiv_inr n₁ n₂ n₃ o₃)
        | inr q₃ =>
          rcases q₃ with ⟨w₃, k₃⟩
          exact congrArg Sum.inr (sigma_fin_ext (finAddAssocEquiv_inr _ _ _ w₃) rfl)
  · obtain ⟨pa | ⟨v₃, j₃⟩, rfl⟩ := (tensorOutEquiv (tensor M₁ M₂) M₃).surjective p
    · obtain ⟨⟨v₁, j₁⟩ | ⟨v₂, j₂⟩, rfl⟩ := (tensorOutEquiv M₁ M₂).surjective pa
      · have hout1 : nodeOutEquiv σ hnode
            (tensorOutEquiv (tensor M₁ M₂) M₃ (.inl (tensorOutEquiv M₁ M₂ (.inl ⟨v₁, j₁⟩)))) =
            tensorOutEquiv M₁ (tensor M₂ M₃) (.inl ⟨v₁, j₁⟩) :=
          sigma_fin_ext (finAddAssocEquiv_inl_inl _ _ _ v₁) rfl
        have lhs1 : (tensor (tensor M₁ M₂) M₃).wire
            (.inr (tensorOutEquiv (tensor M₁ M₂) M₃
              (.inl (tensorOutEquiv M₁ M₂ (.inl ⟨v₁, j₁⟩))))) =
            match M₁.wire (.inr ⟨v₁, j₁⟩) with
            | .inl o₁ => .inl (finSumFinEquiv (.inl (finSumFinEquiv (.inl o₁))))
            | .inr q₁ =>
              .inr (tensorInEquiv (tensor M₁ M₂) M₃ (.inl (tensorInEquiv M₁ M₂ (.inl q₁)))) := by
          erw [tensor_wire_inr_inl, tensor_wire_inr_inl]
          cases M₁.wire (.inr ⟨v₁, j₁⟩) <;> rfl
        change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
            ((finAddAssocEquiv n₁ n₂ n₃).sumCongr (Equiv.refl _)
              ((tensor (tensor M₁ M₂) M₃).wire
                (.inr (tensorOutEquiv (tensor M₁ M₂) M₃
                  (.inl (tensorOutEquiv M₁ M₂ (.inl ⟨v₁, j₁⟩))))))) =
          (tensor M₁ (tensor M₂ M₃)).wire
            (.inr (nodeOutEquiv σ hnode
              (tensorOutEquiv (tensor M₁ M₂) M₃
                (.inl (tensorOutEquiv M₁ M₂ (.inl ⟨v₁, j₁⟩))))))
        rw [lhs1, hout1, tensor_wire_inr_inl]
        cases M₁.wire (.inr ⟨v₁, j₁⟩) with
        | inl o₁ =>
          exact congrArg Sum.inl (finAddAssocEquiv_inl_inl n₁ n₂ n₃ o₁)
        | inr q₁ =>
          rcases q₁ with ⟨w₁, k₁⟩
          exact congrArg Sum.inr (sigma_fin_ext (finAddAssocEquiv_inl_inl _ _ _ w₁) rfl)
      · have hout2 : nodeOutEquiv σ hnode
            (tensorOutEquiv (tensor M₁ M₂) M₃ (.inl (tensorOutEquiv M₁ M₂ (.inr ⟨v₂, j₂⟩)))) =
            tensorOutEquiv M₁ (tensor M₂ M₃) (.inr (tensorOutEquiv M₂ M₃ (.inl ⟨v₂, j₂⟩))) :=
          sigma_fin_ext (finAddAssocEquiv_inl_inr _ _ _ v₂) rfl
        have lhs2 : (tensor (tensor M₁ M₂) M₃).wire
            (.inr (tensorOutEquiv (tensor M₁ M₂) M₃
              (.inl (tensorOutEquiv M₁ M₂ (.inr ⟨v₂, j₂⟩))))) =
            match M₂.wire (.inr ⟨v₂, j₂⟩) with
            | .inl o₂ => .inl (finSumFinEquiv (.inl (finSumFinEquiv (.inr o₂))))
            | .inr q₂ =>
              .inr (tensorInEquiv (tensor M₁ M₂) M₃ (.inl (tensorInEquiv M₁ M₂ (.inr q₂)))) := by
          erw [tensor_wire_inr_inl, tensor_wire_inr_inr]
          cases M₂.wire (.inr ⟨v₂, j₂⟩) <;> rfl
        have rhs2 : (tensor M₁ (tensor M₂ M₃)).wire
            (.inr (tensorOutEquiv M₁ (tensor M₂ M₃)
              (.inr (tensorOutEquiv M₂ M₃ (.inl ⟨v₂, j₂⟩))))) =
            match M₂.wire (.inr ⟨v₂, j₂⟩) with
            | .inl o₂ => .inl (finSumFinEquiv (.inr (finSumFinEquiv (.inl o₂))))
            | .inr q₂ =>
              .inr (tensorInEquiv M₁ (tensor M₂ M₃) (.inr (tensorInEquiv M₂ M₃ (.inl q₂)))) := by
          erw [tensor_wire_inr_inr, tensor_wire_inr_inl]
          cases M₂.wire (.inr ⟨v₂, j₂⟩) <;> rfl
        change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
            ((finAddAssocEquiv n₁ n₂ n₃).sumCongr (Equiv.refl _)
              ((tensor (tensor M₁ M₂) M₃).wire
                (.inr (tensorOutEquiv (tensor M₁ M₂) M₃
                  (.inl (tensorOutEquiv M₁ M₂ (.inr ⟨v₂, j₂⟩))))))) =
          (tensor M₁ (tensor M₂ M₃)).wire
            (.inr (nodeOutEquiv σ hnode
              (tensorOutEquiv (tensor M₁ M₂) M₃
                (.inl (tensorOutEquiv M₁ M₂ (.inr ⟨v₂, j₂⟩))))))
        rw [lhs2, hout2, rhs2]
        cases M₂.wire (.inr ⟨v₂, j₂⟩) with
        | inl o₂ =>
          exact congrArg Sum.inl (finAddAssocEquiv_inl_inr n₁ n₂ n₃ o₂)
        | inr q₂ =>
          rcases q₂ with ⟨w₂, k₂⟩
          exact congrArg Sum.inr (sigma_fin_ext (finAddAssocEquiv_inl_inr _ _ _ w₂) rfl)
    · have hout3 : nodeOutEquiv σ hnode
          (tensorOutEquiv (tensor M₁ M₂) M₃ (.inr ⟨v₃, j₃⟩)) =
          tensorOutEquiv M₁ (tensor M₂ M₃) (.inr (tensorOutEquiv M₂ M₃ (.inr ⟨v₃, j₃⟩))) :=
        sigma_fin_ext (finAddAssocEquiv_inr _ _ _ v₃) rfl
      have rhs3 : (tensor M₁ (tensor M₂ M₃)).wire
          (.inr (tensorOutEquiv M₁ (tensor M₂ M₃)
            (.inr (tensorOutEquiv M₂ M₃ (.inr ⟨v₃, j₃⟩))))) =
          match M₃.wire (.inr ⟨v₃, j₃⟩) with
          | .inl o₃ => .inl (finSumFinEquiv (.inr (finSumFinEquiv (.inr o₃))))
          | .inr q₃ =>
            .inr (tensorInEquiv M₁ (tensor M₂ M₃) (.inr (tensorInEquiv M₂ M₃ (.inr q₃)))) := by
        erw [tensor_wire_inr_inr, tensor_wire_inr_inr]
        cases M₃.wire (.inr ⟨v₃, j₃⟩) <;> rfl
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
          ((finAddAssocEquiv n₁ n₂ n₃).sumCongr (Equiv.refl _)
            ((tensor (tensor M₁ M₂) M₃).wire
              (.inr (tensorOutEquiv (tensor M₁ M₂) M₃ (.inr ⟨v₃, j₃⟩))))) =
        (tensor M₁ (tensor M₂ M₃)).wire
          (.inr (nodeOutEquiv σ hnode (tensorOutEquiv (tensor M₁ M₂) M₃ (.inr ⟨v₃, j₃⟩))))
      rw [tensor_wire_inr_inr, hout3, rhs3]
      cases M₃.wire (.inr ⟨v₃, j₃⟩) with
      | inl o₃ =>
        exact congrArg Sum.inl (finAddAssocEquiv_inr n₁ n₂ n₃ o₃)
      | inr q₃ =>
        rcases q₃ with ⟨w₃, k₃⟩
        exact congrArg Sum.inr (sigma_fin_ext (finAddAssocEquiv_inr _ _ _ w₃) rfl)

private lemma fin_add_zero_eq_inl {m : ℕ} (i : Fin m) :
    (finSumFinEquiv (.inl i : Fin m ⊕ Fin 0) : Fin (m + 0)) = i :=
  Fin.ext rfl

private lemma finAddAssocEquiv_zero_zero (m : ℕ) :
    finAddAssocEquiv m 0 0 = Equiv.refl (Fin m) := by
  ext i
  have hi : (i : Fin ((m + 0) + 0)) =
      finSumFinEquiv (.inl (finSumFinEquiv (.inl i : Fin m ⊕ Fin 0)) : Fin (m + 0) ⊕ Fin 0) :=
    (fin_add_zero_eq_inl i).symm.trans
      (congrArg (fun z ↦ finSumFinEquiv (.inl z)) (fin_add_zero_eq_inl i).symm)
  conv_lhs => rw [hi]
  rw [finAddAssocEquiv_inl_inl, fin_add_zero_eq_inl]
  rfl

/-- Right unit law for `emptyMol`: `MolIso (tensor M emptyMol) M` at exact type `Mol α m n`. -/
theorem tensor_emptyMol_right {α : Type u} {m n : ℕ} (M : Mol α m n) :
    MolIso (tensor M emptyMol) M := by
  let σ : Fin (M.numNodes + 0) ≃ Fin M.numNodes := Equiv.refl (Fin M.numNodes)
  have hnode : ∀ v : Fin (M.numNodes + 0), M.node (σ v) = (tensor M emptyMol).node v := by
    intro v
    change M.node v = tensorNode M emptyMol v
    conv_rhs => rw [← fin_add_zero_eq_inl v]
    exact (tensorNode_inl M emptyMol v).symm
  refine ⟨Nat.add_zero M.loops, σ, hnode, fun x ↦ ?_⟩
  have hin : ∀ q : NodeInPort M.node,
      nodeInEquiv σ hnode (tensorInEquiv M emptyMol (.inl q)) = q := by
    rintro ⟨v, j⟩
    exact sigma_fin_ext (fin_add_zero_eq_inl v) rfl
  rcases x with i | p
  · change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
        ((tensor M emptyMol).wire (.inl i)) = M.wire (.inl i)
    conv_lhs => rw [← fin_add_zero_eq_inl i]
    rw [tensor_wire_inl_inl]
    cases M.wire (.inl i) with
    | inl o => exact congrArg Sum.inl (fin_add_zero_eq_inl o)
    | inr q => exact congrArg Sum.inr (hin q)
  · obtain ⟨p₁ | p₂, rfl⟩ := (tensorOutEquiv M emptyMol).surjective p
    · have hout : nodeOutEquiv σ hnode (tensorOutEquiv M emptyMol (.inl p₁)) = p₁ := by
        rcases p₁ with ⟨v, j⟩
        exact sigma_fin_ext (fin_add_zero_eq_inl v) rfl
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
          ((tensor M emptyMol).wire (.inr (tensorOutEquiv M emptyMol (.inl p₁)))) =
        M.wire (.inr (nodeOutEquiv σ hnode (tensorOutEquiv M emptyMol (.inl p₁))))
      rw [hout, tensor_wire_inr_inl]
      cases M.wire (.inr p₁) with
      | inl o => exact congrArg Sum.inl (fin_add_zero_eq_inl o)
      | inr q => exact congrArg Sum.inr (hin q)
    · exact Fin.elim0 p₂.1

/-- Symmetry of `tensor` on closed `0 → 0` garbage molecules (`G₁, G₂ : Mol α 0 0`). -/
theorem tensor_garb_comm {α : Type u} (G₁ G₂ : Mol α 0 0) :
    MolIso (tensor G₁ G₂) (tensor G₂ G₁) := by
  let σ : Fin (G₁.numNodes + G₂.numNodes) ≃ Fin (G₂.numNodes + G₁.numNodes) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  have hσ_inl : ∀ v₁ : Fin G₁.numNodes,
      σ (finSumFinEquiv (.inl v₁)) = finSumFinEquiv (.inr v₁) := by
    intro v₁
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumComm_apply, Sum.swap_inl]
  have hσ_inr : ∀ v₂ : Fin G₂.numNodes,
      σ (finSumFinEquiv (.inr v₂)) = finSumFinEquiv (.inl v₂) := by
    intro v₂
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumComm_apply, Sum.swap_inr]
  have hnode : ∀ v, (tensor G₂ G₁).node (σ v) = (tensor G₁ G₂).node v := by
    intro v
    dsimp only [tensor]
    obtain ⟨v₁ | v₂, rfl⟩ := finSumFinEquiv.surjective v
    · rw [hσ_inl]
      simp
    · rw [hσ_inr]
      simp
  refine ⟨Nat.add_comm G₁.loops G₂.loops, σ, hnode, fun x ↦ ?_⟩
  rcases x with i | p
  · exact Fin.elim0 i
  · obtain ⟨⟨v₁, j₁⟩ | ⟨v₂, j₂⟩, rfl⟩ := (tensorOutEquiv G₁ G₂).surjective p
    · have hout1 : nodeOutEquiv σ hnode (tensorOutEquiv G₁ G₂ (.inl ⟨v₁, j₁⟩)) =
          tensorOutEquiv G₂ G₁ (.inr ⟨v₁, j₁⟩) :=
        sigma_fin_ext (hσ_inl v₁) rfl
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
          ((tensor G₁ G₂).wire (.inr (tensorOutEquiv G₁ G₂ (.inl ⟨v₁, j₁⟩)))) =
        (tensor G₂ G₁).wire (.inr (nodeOutEquiv σ hnode (tensorOutEquiv G₁ G₂ (.inl ⟨v₁, j₁⟩))))
      rw [hout1, tensor_wire_inr_inl, tensor_wire_inr_inr]
      cases G₁.wire (.inr ⟨v₁, j₁⟩) with
      | inl o => exact Fin.elim0 o
      | inr q₁ =>
        rcases q₁ with ⟨w₁, i₁⟩
        exact congrArg Sum.inr (sigma_fin_ext (hσ_inl w₁) rfl)
    · have hout2 : nodeOutEquiv σ hnode (tensorOutEquiv G₁ G₂ (.inr ⟨v₂, j₂⟩)) =
          tensorOutEquiv G₂ G₁ (.inl ⟨v₂, j₂⟩) :=
        sigma_fin_ext (hσ_inr v₂) rfl
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
          ((tensor G₁ G₂).wire (.inr (tensorOutEquiv G₁ G₂ (.inr ⟨v₂, j₂⟩)))) =
        (tensor G₂ G₁).wire (.inr (nodeOutEquiv σ hnode (tensorOutEquiv G₁ G₂ (.inr ⟨v₂, j₂⟩))))
      rw [hout2, tensor_wire_inr_inr, tensor_wire_inr_inl]
      cases G₂.wire (.inr ⟨v₂, j₂⟩) with
      | inl o => exact Fin.elim0 o
      | inr q₂ =>
        rcases q₂ with ⟨w₂, i₂⟩
        exact congrArg Sum.inr (sigma_fin_ext (hσ_inr w₂) rfl)

/-- Associativity of `tensor` with two closed `0 → 0` garbage molecules on the right. -/
theorem tensor_garb_assoc {α : Type u} {m n : ℕ} (M : Mol α m n) (G₁ G₂ : Mol α 0 0) :
    MolIso (tensor (tensor M G₁) G₂) (tensor M (tensor G₁ G₂)) := by
  have h1 := tensor_assoc M G₁ G₂
  rw [finAddAssocEquiv_zero_zero m, finAddAssocEquiv_zero_zero n] at h1
  exact (relabelMol_refl (tensor (tensor M G₁) G₂)).symm.trans h1

end SpatialOperations

end

end Papers.arxiv_1309_6914
