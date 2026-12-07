module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.PortNetTensor

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Feedback Trace and Sequential Composition of Port-Graph Molecules

This module constructs feedback wire tracing (`trace`) and sequential port composition (`comp`) on
Chemical Concrete Machine molecules (Definition 2.1, `arXiv:1309.6914v1`), proving `MolIso`
congruences, purity preservation, nested-trace additivity (`trace_add`), trace commutativity
(`trace_comm`), and monoidal tightening (`trace_tensor_left`, `trace_tensor_right`) under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-1309.6914».finAddCommEquiv`, `Papers.«arxiv-1309.6914».finSumCongr`,
  `Papers.«arxiv-1309.6914».relabelLeft`, `Papers.«arxiv-1309.6914».relabelRight`,
  `Papers.«arxiv-1309.6914».tensor_comm`, `Papers.«arxiv-1309.6914».tensor_relabelMol_eq`:
  boundary block equivalences and monoidal symmetry/naturality of `tensor`.
- `Papers.«arxiv-1309.6914».trace`, `Papers.«arxiv-1309.6914».trace_congr`,
  `Papers.«arxiv-1309.6914».trace_add`, `Papers.«arxiv-1309.6914».trace_comm`,
  `Papers.«arxiv-1309.6914».trace_tensor_left`, `Papers.«arxiv-1309.6914».trace_tensor_right`:
  feedback wire tracing and traced-monoidal coherence laws.
- `Papers.«arxiv-1309.6914».comp`, `Papers.«arxiv-1309.6914».comp_congr`,
  `Papers.«arxiv-1309.6914».comp_isPure`: sequential composition of `m → n` and `n → p` molecules.

## Source correspondence

- `concrete_machine.tex` (Definition 2.1, Definition 2.2):
  gluing boundary arrows of locally planar port graphs and tracking closed nodeless loops
  (`arXiv:1309.6914v1`).
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section BoundaryPermutations

/-- Equality of two `Mol` structures sharing identical `numNodes` and `node` families. -/
theorem mol_eq_of_parts {α : Type u} {m n k : ℕ} {nd : Fin k → NodeKind α}
    {w₁ w₂ : (Fin m ⊕ NodeOutPort nd) ≃ (Fin n ⊕ NodeInPort nd)} {l₁ l₂ : ℕ}
    (hl : l₁ = l₂) (hw : ∀ x, w₁ x = w₂ x) :
    (Mol.mk k nd w₁ l₁ : Mol α m n) = Mol.mk k nd w₂ l₂ := by
  have hw' : w₁ = w₂ := Equiv.ext hw
  rw [hl, hw']

/-- `MolIso` between two `Mol` structures sharing identical `numNodes` and `node` families. -/
theorem molIso_of_wire_eq {α : Type u} {m n k : ℕ} {nd : Fin k → NodeKind α}
    {w₁ w₂ : (Fin m ⊕ NodeOutPort nd) ≃ (Fin n ⊕ NodeInPort nd)} {l₁ l₂ : ℕ}
    (hl : l₁ = l₂) (hw : ∀ x, w₁ x = w₂ x) :
    MolIso (Mol.mk k nd w₁ l₁) (Mol.mk k nd w₂ l₂) := by
  rw [mol_eq_of_parts hl hw]
  exact MolIso.refl _

/-- Definitional composition of `relabelMol` as a strict `Mol` equality. -/
theorem relabelMol_relabelMol_eq {α : Type u} {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (eIn₁ : Fin m₁ ≃ Fin m₂) (eOut₁ : Fin n₁ ≃ Fin n₂)
    (eIn₂ : Fin m₂ ≃ Fin m₃) (eOut₂ : Fin n₂ ≃ Fin n₃) (M : Mol α m₁ n₁) :
    relabelMol eIn₂ eOut₂ (relabelMol eIn₁ eOut₁ M) =
      relabelMol (eIn₁.trans eIn₂) (eOut₁.trans eOut₂) M := by
  refine mol_eq_of_parts rfl (fun x ↦ ?_)
  rcases x with i | p
  · change (eOut₂.sumCongr (Equiv.refl _))
        ((eOut₁.sumCongr (Equiv.refl _)) (M.wire (.inl (eIn₁.symm (eIn₂.symm i))))) =
      ((eOut₁.trans eOut₂).sumCongr (Equiv.refl _)) (M.wire (.inl (eIn₁.symm (eIn₂.symm i))))
    cases M.wire (.inl (eIn₁.symm (eIn₂.symm i))) <;> rfl
  · change (eOut₂.sumCongr (Equiv.refl _)) ((eOut₁.sumCongr (Equiv.refl _)) (M.wire (.inr p))) =
      ((eOut₁.trans eOut₂).sumCongr (Equiv.refl _)) (M.wire (.inr p))
    cases M.wire (.inr p) <;> rfl

/-- Value preservation of `finAddAssocEquiv`. -/
@[simp]
lemma finAddAssocEquiv_val (a b c : ℕ) (x : Fin ((a + b) + c)) :
    (finAddAssocEquiv a b c x).val = x.val := by
  obtain ⟨ab | ic, rfl⟩ := finSumFinEquiv.surjective x
  · obtain ⟨ia | ib, rfl⟩ := finSumFinEquiv.surjective ab
    · rw [finAddAssocEquiv_inl_inl]
      simp
    · rw [finAddAssocEquiv_inl_inr]
      simp
  · rw [finAddAssocEquiv_inr]
    simp [Nat.add_assoc]

/-- Value preservation of `(finAddAssocEquiv a b c).symm`. -/
@[simp]
lemma finAddAssocEquiv_symm_val (a b c : ℕ) (y : Fin (a + (b + c))) :
    ((finAddAssocEquiv a b c).symm y).val = y.val := by
  have h := finAddAssocEquiv_val a b c ((finAddAssocEquiv a b c).symm y)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Canonical commutativity equivalence `Fin (a + b) ≃ Fin (b + a)` swapping summand blocks. -/
@[expose] def finAddCommEquiv (a b : ℕ) : Fin (a + b) ≃ Fin (b + a) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin a) (Fin b)).trans finSumFinEquiv)

lemma finAddCommEquiv_inl (a b : ℕ) (i : Fin a) :
    finAddCommEquiv a b (finSumFinEquiv (.inl i)) = finSumFinEquiv (.inr i) := by
  simp only [finAddCommEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumComm_apply,
    Sum.swap_inl]

lemma finAddCommEquiv_inr (a b : ℕ) (j : Fin b) :
    finAddCommEquiv a b (finSumFinEquiv (.inr j)) = finSumFinEquiv (.inl j) := by
  simp only [finAddCommEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumComm_apply,
    Sum.swap_inr]

@[simp]
lemma finAddCommEquiv_val (a b : ℕ) (x : Fin (a + b)) :
    (finAddCommEquiv a b x).val = if x.val < a then b + x.val else x.val - a := by
  obtain ⟨ia | ib, rfl⟩ := finSumFinEquiv.surjective x
  · rw [finAddCommEquiv_inl]
    simp [ia.is_lt]
  · rw [finAddCommEquiv_inr]
    have hnot : ¬ (a + ib.val < a) := by omega
    simp [hnot]

@[simp]
lemma finAddCommEquiv_symm (a b : ℕ) :
    (finAddCommEquiv a b).symm = finAddCommEquiv b a := by
  ext x
  have h : finAddCommEquiv a b (finAddCommEquiv b a x) = x := by
    ext
    simp only [finAddCommEquiv_val]
    split_ifs <;> omega
  exact congrArg Fin.val ((Equiv.symm_apply_eq _).mpr h.symm)

/-- Direct sum of two `Fin` equivalences `e₁ : Fin a₁ ≃ Fin a₂` and `e₂ : Fin b₁ ≃ Fin b₂`. -/
@[expose] def finSumCongr {a₁ a₂ b₁ b₂ : ℕ} (e₁ : Fin a₁ ≃ Fin a₂) (e₂ : Fin b₁ ≃ Fin b₂) :
    Fin (a₁ + b₁) ≃ Fin (a₂ + b₂) :=
  finSumFinEquiv.symm.trans ((e₁.sumCongr e₂).trans finSumFinEquiv)

lemma finSumCongr_inl {a₁ a₂ b₁ b₂ : ℕ} (e₁ : Fin a₁ ≃ Fin a₂) (e₂ : Fin b₁ ≃ Fin b₂)
    (i : Fin a₁) :
    finSumCongr e₁ e₂ (finSumFinEquiv (.inl i)) = finSumFinEquiv (.inl (e₁ i)) := by
  simp [finSumCongr]

lemma finSumCongr_inr {a₁ a₂ b₁ b₂ : ℕ} (e₁ : Fin a₁ ≃ Fin a₂) (e₂ : Fin b₁ ≃ Fin b₂)
    (j : Fin b₁) :
    finSumCongr e₁ e₂ (finSumFinEquiv (.inr j)) = finSumFinEquiv (.inr (e₂ j)) := by
  simp [finSumCongr]

@[simp]
lemma finSumCongr_val {a₁ a₂ b₁ b₂ : ℕ} (e₁ : Fin a₁ ≃ Fin a₂) (e₂ : Fin b₁ ≃ Fin b₂)
    (x : Fin (a₁ + b₁)) :
    (finSumCongr e₁ e₂ x).val =
      if h : x.val < a₁ then (e₁ ⟨x.val, h⟩).val
      else a₂ + (e₂ ⟨x.val - a₁, by omega⟩).val := by
  obtain ⟨ia | ib, rfl⟩ := finSumFinEquiv.surjective x
  · rw [finSumCongr_inl]
    simp [ia.is_lt]
  · rw [finSumCongr_inr]
    have hnot : ¬ (a₁ + ib.val < a₁) := by omega
    simp [hnot]

/-- Extends `e : Fin m₁ ≃ Fin m₂` on the left block of `Fin (m + k)`. -/
@[expose] def relabelLeft {m₁ m₂ : ℕ} (k : ℕ) (e : Fin m₁ ≃ Fin m₂) :
    Fin (m₁ + k) ≃ Fin (m₂ + k) :=
  finSumCongr e (Equiv.refl (Fin k))

lemma relabelLeft_inl {m₁ m₂ : ℕ} (k : ℕ) (e : Fin m₁ ≃ Fin m₂) (i : Fin m₁) :
    relabelLeft k e (finSumFinEquiv (.inl i)) = finSumFinEquiv (.inl (e i)) :=
  finSumCongr_inl e _ i

lemma relabelLeft_inr {m₁ m₂ : ℕ} (k : ℕ) (e : Fin m₁ ≃ Fin m₂) (l : Fin k) :
    relabelLeft k e (finSumFinEquiv (.inr l)) = finSumFinEquiv (.inr l) :=
  finSumCongr_inr e _ l

@[simp]
lemma relabelLeft_val {m₁ m₂ : ℕ} (k : ℕ) (e : Fin m₁ ≃ Fin m₂) (x : Fin (m₁ + k)) :
    (relabelLeft k e x).val =
      if h : x.val < m₁ then (e ⟨x.val, h⟩).val else m₂ + (x.val - m₁) := by
  simp [relabelLeft]

/-- Extends `e : Fin k₁ ≃ Fin k₂` on the right block of `Fin (m + k)`. -/
@[expose] def relabelRight (m : ℕ) {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) :
    Fin (m + k₁) ≃ Fin (m + k₂) :=
  finSumCongr (Equiv.refl (Fin m)) e

lemma relabelRight_inl (m : ℕ) {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (i : Fin m) :
    relabelRight m e (finSumFinEquiv (.inl i)) = finSumFinEquiv (.inl i) :=
  finSumCongr_inl _ e i

lemma relabelRight_inr (m : ℕ) {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (l : Fin k₁) :
    relabelRight m e (finSumFinEquiv (.inr l)) = finSumFinEquiv (.inr (e l)) :=
  finSumCongr_inr _ e l

@[simp]
lemma relabelRight_val (m : ℕ) {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (x : Fin (m + k₁)) :
    (relabelRight m e x).val =
      if h : x.val < m then x.val else m + (e ⟨x.val - m, by omega⟩).val := by
  simp [relabelRight]

/-- Strict compatibility of `tensor` with `relabelMol` on both factors. -/
theorem tensor_relabelMol_eq {α : Type u} {m₁ m₁' n₁ n₁' m₂ m₂' n₂ n₂' : ℕ}
    (eIn₁ : Fin m₁ ≃ Fin m₁') (eOut₁ : Fin n₁ ≃ Fin n₁')
    (eIn₂ : Fin m₂ ≃ Fin m₂') (eOut₂ : Fin n₂ ≃ Fin n₂')
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) :
    tensor (relabelMol eIn₁ eOut₁ M₁) (relabelMol eIn₂ eOut₂ M₂) =
      relabelMol (finSumCongr eIn₁ eIn₂) (finSumCongr eOut₁ eOut₂) (tensor M₁ M₂) := by
  rcases M₁ with ⟨k₁, nd₁, w₁, l₁⟩
  rcases M₂ with ⟨k₂, nd₂, w₂, l₂⟩
  refine mol_eq_of_parts rfl (fun x ↦ ?_)
  rcases x with idx | p
  · obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective idx
    · have hs : (finSumCongr eIn₁ eIn₂).symm (finSumFinEquiv (.inl i₁)) =
          finSumFinEquiv (.inl (eIn₁.symm i₁)) :=
        (Equiv.symm_apply_eq _).mpr (by rw [finSumCongr_inl, Equiv.apply_symm_apply])
      change (tensor (relabelMol eIn₁ eOut₁ ⟨k₁, nd₁, w₁, l₁⟩)
            (relabelMol eIn₂ eOut₂ ⟨k₂, nd₂, w₂, l₂⟩)).wire (.inl (finSumFinEquiv (.inl i₁))) =
        (relabelMol (finSumCongr eIn₁ eIn₂) (finSumCongr eOut₁ eOut₂)
            (tensor ⟨k₁, nd₁, w₁, l₁⟩ ⟨k₂, nd₂, w₂, l₂⟩)).wire (.inl (finSumFinEquiv (.inl i₁)))
      rw [tensor_wire_inl_inl, relabelMol_wire_inl, relabelMol_wire_inl, hs, tensor_wire_inl_inl]
      cases w₁ (.inl (eIn₁.symm i₁)) with
      | inl o₁ => exact congrArg Sum.inl (finSumCongr_inl eOut₁ eOut₂ o₁).symm
      | inr q₁ => rfl
    · have hs : (finSumCongr eIn₁ eIn₂).symm (finSumFinEquiv (.inr i₂)) =
          finSumFinEquiv (.inr (eIn₂.symm i₂)) :=
        (Equiv.symm_apply_eq _).mpr (by rw [finSumCongr_inr, Equiv.apply_symm_apply])
      change (tensor (relabelMol eIn₁ eOut₁ ⟨k₁, nd₁, w₁, l₁⟩)
            (relabelMol eIn₂ eOut₂ ⟨k₂, nd₂, w₂, l₂⟩)).wire (.inl (finSumFinEquiv (.inr i₂))) =
        (relabelMol (finSumCongr eIn₁ eIn₂) (finSumCongr eOut₁ eOut₂)
            (tensor ⟨k₁, nd₁, w₁, l₁⟩ ⟨k₂, nd₂, w₂, l₂⟩)).wire (.inl (finSumFinEquiv (.inr i₂)))
      rw [tensor_wire_inl_inr, relabelMol_wire_inl, relabelMol_wire_inl, hs, tensor_wire_inl_inr]
      cases w₂ (.inl (eIn₂.symm i₂)) with
      | inl o₂ => exact congrArg Sum.inl (finSumCongr_inr eOut₁ eOut₂ o₂).symm
      | inr q₂ => rfl
  · obtain ⟨p₁ | p₂, rfl⟩ := (tensorOutEquiv ⟨k₁, nd₁, w₁, l₁⟩ ⟨k₂, nd₂, w₂, l₂⟩).surjective p
    · change (tensor (relabelMol eIn₁ eOut₁ ⟨k₁, nd₁, w₁, l₁⟩)
            (relabelMol eIn₂ eOut₂ ⟨k₂, nd₂, w₂, l₂⟩)).wire
          (.inr (tensorOutEquiv (relabelMol eIn₁ eOut₁ ⟨k₁, nd₁, w₁, l₁⟩)
            (relabelMol eIn₂ eOut₂ ⟨k₂, nd₂, w₂, l₂⟩) (.inl p₁))) =
        (relabelMol (finSumCongr eIn₁ eIn₂) (finSumCongr eOut₁ eOut₂)
            (tensor ⟨k₁, nd₁, w₁, l₁⟩ ⟨k₂, nd₂, w₂, l₂⟩)).wire
          (.inr (tensorOutEquiv ⟨k₁, nd₁, w₁, l₁⟩ ⟨k₂, nd₂, w₂, l₂⟩ (.inl p₁)))
      conv_rhs => erw [relabelMol_wire_inr, tensor_wire_inr_inl]
      conv_lhs => erw [tensor_wire_inr_inl, relabelMol_wire_inr]
      cases w₁ (.inr p₁) with
      | inl o₁ => exact congrArg Sum.inl (finSumCongr_inl eOut₁ eOut₂ o₁).symm
      | inr q₁ => rfl
    · change (tensor (relabelMol eIn₁ eOut₁ ⟨k₁, nd₁, w₁, l₁⟩)
            (relabelMol eIn₂ eOut₂ ⟨k₂, nd₂, w₂, l₂⟩)).wire
          (.inr (tensorOutEquiv (relabelMol eIn₁ eOut₁ ⟨k₁, nd₁, w₁, l₁⟩)
            (relabelMol eIn₂ eOut₂ ⟨k₂, nd₂, w₂, l₂⟩) (.inr p₂))) =
        (relabelMol (finSumCongr eIn₁ eIn₂) (finSumCongr eOut₁ eOut₂)
            (tensor ⟨k₁, nd₁, w₁, l₁⟩ ⟨k₂, nd₂, w₂, l₂⟩)).wire
          (.inr (tensorOutEquiv ⟨k₁, nd₁, w₁, l₁⟩ ⟨k₂, nd₂, w₂, l₂⟩ (.inr p₂)))
      conv_rhs => erw [relabelMol_wire_inr, tensor_wire_inr_inr]
      conv_lhs => erw [tensor_wire_inr_inr, relabelMol_wire_inr]
      cases w₂ (.inr p₂) with
      | inl o₂ => exact congrArg Sum.inl (finSumCongr_inr eOut₁ eOut₂ o₂).symm
      | inr q₂ => rfl

/-- Symmetry of `tensor` for general molecules up to `finAddCommEquiv` boundary relabeling. -/
theorem tensor_comm {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) :
    MolIso
      (relabelMol (finAddCommEquiv m₁ m₂) (finAddCommEquiv n₁ n₂) (tensor M₁ M₂))
      (tensor M₂ M₁) := by
  let σ : Fin (M₁.numNodes + M₂.numNodes) ≃ Fin (M₂.numNodes + M₁.numNodes) :=
    finAddCommEquiv M₁.numNodes M₂.numNodes
  have hnode : ∀ v,
      (tensor M₂ M₁).node (σ v) =
        (relabelMol (finAddCommEquiv m₁ m₂) (finAddCommEquiv n₁ n₂) (tensor M₁ M₂)).node v := by
    intro v
    change tensorNode M₂ M₁ (σ v) = tensorNode M₁ M₂ v
    obtain ⟨v₁ | v₂, rfl⟩ := finSumFinEquiv.surjective v
    · change tensorNode M₂ M₁ (finAddCommEquiv _ _ (finSumFinEquiv (.inl v₁))) = _
      rw [finAddCommEquiv_inl, tensorNode_inr, tensorNode_inl]
    · change tensorNode M₂ M₁ (finAddCommEquiv _ _ (finSumFinEquiv (.inr v₂))) = _
      rw [finAddCommEquiv_inr, tensorNode_inl, tensorNode_inr]
  refine ⟨Nat.add_comm M₁.loops M₂.loops, σ, hnode, fun x ↦ ?_⟩
  have hin : ∀ q : NodeInPort M₁.node ⊕ NodeInPort M₂.node,
      nodeInEquiv σ hnode (tensorInEquiv M₁ M₂ q) = tensorInEquiv M₂ M₁ q.swap := by
    rintro (⟨v₁, j₁⟩ | ⟨v₂, j₂⟩)
    · exact sigma_fin_ext (finAddCommEquiv_inl _ _ v₁) rfl
    · exact sigma_fin_ext (finAddCommEquiv_inr _ _ v₂) rfl
  rcases x with ib | p
  · obtain ⟨i₂ | i₁, rfl⟩ := finSumFinEquiv.surjective ib
    · change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
          ((finAddCommEquiv n₁ n₂).sumCongr (Equiv.refl _)
            ((tensor M₁ M₂).wire
              (.inl ((finAddCommEquiv m₁ m₂).symm (finSumFinEquiv (.inl i₂)))))) =
        (tensor M₂ M₁).wire (.inl (finSumFinEquiv (.inl i₂)))
      rw [finAddCommEquiv_symm, finAddCommEquiv_inl, tensor_wire_inl_inr, tensor_wire_inl_inl]
      cases M₂.wire (.inl i₂) with
      | inl o₂ => exact congrArg Sum.inl (finAddCommEquiv_inr n₁ n₂ o₂)
      | inr q₂ => exact congrArg Sum.inr (hin (.inr q₂))
    · change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
          ((finAddCommEquiv n₁ n₂).sumCongr (Equiv.refl _)
            ((tensor M₁ M₂).wire
              (.inl ((finAddCommEquiv m₁ m₂).symm (finSumFinEquiv (.inr i₁)))))) =
        (tensor M₂ M₁).wire (.inl (finSumFinEquiv (.inr i₁)))
      rw [finAddCommEquiv_symm, finAddCommEquiv_inr, tensor_wire_inl_inl, tensor_wire_inl_inr]
      cases M₁.wire (.inl i₁) with
      | inl o₁ => exact congrArg Sum.inl (finAddCommEquiv_inl n₁ n₂ o₁)
      | inr q₁ => exact congrArg Sum.inr (hin (.inl q₁))
  · obtain ⟨⟨v₁, j₁⟩ | ⟨v₂, j₂⟩, rfl⟩ := (tensorOutEquiv M₁ M₂).surjective p
    · have hout1 : nodeOutEquiv σ hnode (tensorOutEquiv M₁ M₂ (.inl ⟨v₁, j₁⟩)) =
          tensorOutEquiv M₂ M₁ (.inr ⟨v₁, j₁⟩) :=
        sigma_fin_ext (finAddCommEquiv_inl _ _ v₁) rfl
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
          ((finAddCommEquiv n₁ n₂).sumCongr (Equiv.refl _)
            ((tensor M₁ M₂).wire (.inr (tensorOutEquiv M₁ M₂ (.inl ⟨v₁, j₁⟩))))) =
        (tensor M₂ M₁).wire (.inr (nodeOutEquiv σ hnode (tensorOutEquiv M₁ M₂ (.inl ⟨v₁, j₁⟩))))
      rw [hout1, tensor_wire_inr_inl, tensor_wire_inr_inr]
      cases M₁.wire (.inr ⟨v₁, j₁⟩) with
      | inl o₁ => exact congrArg Sum.inl (finAddCommEquiv_inl n₁ n₂ o₁)
      | inr q₁ => exact congrArg Sum.inr (hin (.inl q₁))
    · have hout2 : nodeOutEquiv σ hnode (tensorOutEquiv M₁ M₂ (.inr ⟨v₂, j₂⟩)) =
          tensorOutEquiv M₂ M₁ (.inl ⟨v₂, j₂⟩) :=
        sigma_fin_ext (finAddCommEquiv_inr _ _ v₂) rfl
      change ((Equiv.refl _).sumCongr (nodeInEquiv σ hnode))
          ((finAddCommEquiv n₁ n₂).sumCongr (Equiv.refl _)
            ((tensor M₁ M₂).wire (.inr (tensorOutEquiv M₁ M₂ (.inr ⟨v₂, j₂⟩))))) =
        (tensor M₂ M₁).wire (.inr (nodeOutEquiv σ hnode (tensorOutEquiv M₁ M₂ (.inr ⟨v₂, j₂⟩))))
      rw [hout2, tensor_wire_inr_inr, tensor_wire_inr_inl]
      cases M₂.wire (.inr ⟨v₂, j₂⟩) with
      | inl o₂ => exact congrArg Sum.inl (finAddCommEquiv_inr n₁ n₂ o₂)
      | inr q₂ => exact congrArg Sum.inr (hin (.inr q₂))

end BoundaryPermutations

section DecoupledTrace

/-- Direct sum of an untouched bijection `wA : SA ≃ TA` with a feedback-traced bijection
`wB : (SB ⊕ Fin k) ≃ (TB ⊕ Fin k)`. -/
@[expose] def sumLeftTraceMap {SA TA SB TB : Type*} {k : ℕ}
    (wA : SA ≃ TA) (wB : (SB ⊕ Fin k) ≃ (TB ⊕ Fin k)) :
    ((SA ⊕ SB) ⊕ Fin k) ≃ ((TA ⊕ TB) ⊕ Fin k) :=
  (Equiv.sumAssoc SA SB (Fin k)).trans
    ((wA.sumCongr wB).trans (Equiv.sumAssoc TA TB (Fin k)).symm)

private lemma traceIter_sumLeft_inr {SA TA SB TB : Type*} {k : ℕ}
    (wA : SA ≃ TA) (wB : (SB ⊕ Fin k) ≃ (TB ⊕ Fin k)) :
    ∀ (r : ℕ) (y : SB ⊕ Fin k),
      traceIter (sumLeftTraceMap wA wB) r
          (match y with | .inl sb => .inl (.inr sb) | .inr l => .inr l) =
        (traceIter wB r y).map Sum.inr
  | 0, _ => rfl
  | r + 1, y => by
    simp only [traceIter_succ]
    have hstep : sumLeftTraceMap wA wB
        (match y with | .inl sb => .inl (.inr sb) | .inr l => .inr l) =
        match wB y with | .inl tb => .inl (.inr tb) | .inr l' => .inr l' := by
      cases y <;> simp only [sumLeftTraceMap, Equiv.trans_apply, Equiv.sumAssoc_apply_inl_inr,
        Equiv.sumAssoc_apply_inr, Equiv.sumCongr_apply, Sum.map_inr] <;>
        cases wB _ <;> rfl
    rw [hstep]
    cases wB y with
    | inl tb => rfl
    | inr l' => exact traceIter_sumLeft_inr wA wB r (.inr l')

private lemma traceEquiv_sumLeft {SA TA SB TB : Type*} {k : ℕ}
    (wA : SA ≃ TA) (wB : (SB ⊕ Fin k) ≃ (TB ⊕ Fin k)) (s : SA ⊕ SB) :
    traceEquiv (sumLeftTraceMap wA wB) s = (wA.sumCongr (traceEquiv wB)) s := by
  rw [traceEquiv_apply_eq_iff]
  rcases s with sa | sb
  · exact TracePath.base rfl
  · have hp : TracePath wB (.inl sb) (traceEquiv wB sb) := tracePath_traceFun wB sb
    have hlift : ∀ {y : SB ⊕ Fin k} {tb : TB}, TracePath wB y tb →
        TracePath (sumLeftTraceMap wA wB)
          (match y with | .inl sb' => .inl (.inr sb') | .inr l => .inr l) (.inr tb) := by
      intro y tb hpy
      induction hpy with
      | @base y tb hw =>
        refine TracePath.base ?_
        cases y <;> simp [sumLeftTraceMap, hw]
      | @step y l tb hw _ ih =>
        refine TracePath.step ?_ ih
        cases y <;> simp [sumLeftTraceMap, hw]
    exact hlift hp

private lemma traceLoops_sumLeft {SA TA SB TB : Type*} {k : ℕ}
    (wA : SA ≃ TA) (wB : (SB ⊕ Fin k) ≃ (TB ⊕ Fin k)) :
    traceLoops (sumLeftTraceMap wA wB) = traceLoops wB := by
  have hpure : ∀ l : Fin k, inPureCycle (sumLeftTraceMap wA wB) l = inPureCycle wB l := by
    intro l
    change (traceIter (sumLeftTraceMap wA wB) (k + 1) (.inr l)).isNone =
      (traceIter wB (k + 1) (.inr l)).isNone
    rw [traceIter_sumLeft_inr wA wB (k + 1) (.inr l), Option.isNone_map]
  have hnext : ∀ {l : Fin k}, inPureCycle wB l = true →
      pureNext (sumLeftTraceMap wA wB) l = pureNext wB l := by
    intro l hl
    have hl' : inPureCycle (sumLeftTraceMap wA wB) l = true := (hpure l).trans hl
    have h1 := (inPureCycle_step (sumLeftTraceMap wA wB) hl').1
    have h2 := (inPureCycle_step wB hl).1
    have h3 : sumLeftTraceMap wA wB (.inr l) = .inr (pureNext wB l) := by
      simp [sumLeftTraceMap, h2]
    exact Sum.inr.inj (h1.symm.trans h3)
  have hiter : ∀ {l : Fin k}, inPureCycle wB l = true →
      ∀ r : ℕ, (pureNext (sumLeftTraceMap wA wB))^[r] l = (pureNext wB)^[r] l := by
    intro l hl r
    induction r with
    | zero => rfl
    | succ r' ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hnext (inPureCycle_iterate wB hl r')
  rw [traceLoops_def, traceLoops_def]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpure l]
  cases hl : inPureCycle wB l with
  | false => simp
  | true =>
    have hmin : cycleMin (sumLeftTraceMap wA wB) l = cycleMin wB l := by
      change (List.range k).foldl
          (fun acc r ↦ min acc ((pureNext (sumLeftTraceMap wA wB))^[r] l)) l =
        (List.range k).foldl (fun acc r ↦ min acc ((pureNext wB)^[r] l)) l
      simp only [hiter hl]
    simp [hmin]

end DecoupledTrace

section TraceAndComp

/-- Rearranges `(Fin (m + k) ⊕ A)` into `((Fin m ⊕ A) ⊕ Fin k)` for feedback tracing. -/
@[expose] def tracePortEquiv {A : Type*} (m k : ℕ) :
    (Fin (m + k) ⊕ A) ≃ ((Fin m ⊕ A) ⊕ Fin k) where
  toFun
    | .inl idx =>
      match finSumFinEquiv.symm idx with
      | .inl i => .inl (.inl i)
      | .inr l => .inr l
    | .inr p => .inl (.inr p)
  invFun
    | .inl (.inl i) => .inl (finSumFinEquiv (.inl i))
    | .inl (.inr p) => .inr p
    | .inr l => .inl (finSumFinEquiv (.inr l))
  left_inv
    | .inl idx => by
      obtain ⟨i | l, rfl⟩ := finSumFinEquiv.surjective idx <;> simp
    | .inr _ => rfl
  right_inv
    | .inl (.inl i) => by simp
    | .inl (.inr _) => rfl
    | .inr l => by simp

lemma tracePortEquiv_inl_inl {A : Type*} (m k : ℕ) (i : Fin m) :
    tracePortEquiv (A := A) m k (.inl (finSumFinEquiv (.inl i))) = .inl (.inl i) := by
  simp [tracePortEquiv]

lemma tracePortEquiv_inl_inr {A : Type*} (m k : ℕ) (l : Fin k) :
    tracePortEquiv (A := A) m k (.inl (finSumFinEquiv (.inr l))) = .inr l := by
  simp [tracePortEquiv]

@[simp]
lemma tracePortEquiv_inr {A : Type*} (m k : ℕ) (p : A) :
    tracePortEquiv (A := A) m k (.inr p) = .inl (.inr p) := rfl

/-- Raw port-plus-feedback bijection of `M : Mol α (m + k) (n + k)` over `Fin k`. -/
@[expose] def traceRawWire {α : Type u} {m n : ℕ} (k : ℕ) (M : Mol α (m + k) (n + k)) :
    ((Fin m ⊕ NodeOutPort M.node) ⊕ Fin k) ≃ ((Fin n ⊕ NodeInPort M.node) ⊕ Fin k) :=
  (tracePortEquiv m k).symm.trans (M.wire.trans (tracePortEquiv n k))

/-- Feedback trace of `M : Mol α (m + k) (n + k)` closing the last `k` outgoing arrows onto the
last `k` incoming arrows while accumulating any pure `0`-node cycles into `.loops`. -/
@[expose] def trace {α : Type u} {m n : ℕ} (k : ℕ) (M : Mol α (m + k) (n + k)) : Mol α m n where
  numNodes := M.numNodes
  node := M.node
  wire := traceEquiv (traceRawWire k M)
  loops := M.loops + traceLoops (traceRawWire k M)

@[simp]
lemma trace_numNodes {α : Type u} {m n : ℕ} (k : ℕ) (M : Mol α (m + k) (n + k)) :
    (trace k M).numNodes = M.numNodes := rfl

lemma trace_node {α : Type u} {m n : ℕ} (k : ℕ) (M : Mol α (m + k) (n + k)) :
    (trace k M).node = M.node := rfl

@[simp]
lemma trace_loops {α : Type u} {m n : ℕ} (k : ℕ) (M : Mol α (m + k) (n + k)) :
    (trace k M).loops = M.loops + traceLoops (traceRawWire k M) := rfl

/-- `trace` preserves `Mol.IsPure`. -/
@[simp]
theorem trace_isPure {α : Type u} {m n : ℕ} (k : ℕ) (M : Mol α (m + k) (n + k)) :
    (trace k M).IsPure ↔ M.IsPure :=
  (Iff.rfl : (trace k M).IsPure ↔ M.IsPure)

/-- Congruence of `trace` under `MolIso`. -/
theorem trace_congr {α : Type u} {m n : ℕ} (k : ℕ)
    {M₁ M₂ : Mol α (m + k) (n + k)} (h : MolIso M₁ M₂) :
    MolIso (trace k M₁) (trace k M₂) := by
  rcases h with ⟨hl, σ, hnode, hwire⟩
  let eS := (Equiv.refl (Fin m)).sumCongr (nodeOutEquiv σ hnode)
  let eT := (Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hnode)
  let eL := Equiv.refl (Fin k)
  have hcomm : ∀ x,
      eT.sumCongr eL (traceRawWire k M₁ x) = traceRawWire k M₂ (eS.sumCongr eL x) := by
    intro x
    let src : Fin (m + k) ⊕ NodeOutPort M₁.node := (tracePortEquiv m k).symm x
    have hsrc : (tracePortEquiv m k).symm (eS.sumCongr eL x) =
        ((Equiv.refl (Fin (m + k))).sumCongr (nodeOutEquiv σ hnode)) src := by
      rcases x with (i | p) | l <;> rfl
    have htgt : ∀ y : Fin (n + k) ⊕ NodeInPort M₁.node,
        eT.sumCongr eL (tracePortEquiv n k y) =
          tracePortEquiv n k (((Equiv.refl (Fin (n + k))).sumCongr (nodeInEquiv σ hnode)) y) := by
      rintro (idx | q)
      · obtain ⟨o | l, rfl⟩ := finSumFinEquiv.surjective idx <;> simp [tracePortEquiv, eT, eL]
      · rfl
    change eT.sumCongr eL (tracePortEquiv n k (M₁.wire src)) =
      tracePortEquiv n k (M₂.wire ((tracePortEquiv m k).symm (eS.sumCongr eL x)))
    rw [htgt, hsrc, hwire src]
  refine ⟨?_, σ, hnode, fun s ↦ traceEquiv_congr eS eT eL _ _ hcomm s⟩
  dsimp only [trace]
  rw [hl, traceLoops_congr eS eT eL _ _ hcomm]

/-- Tracing `0` wires is isomorphic to the original molecule. -/
theorem trace_zero {α : Type u} {m n : ℕ} (M : Mol α m n) :
    MolIso (trace 0 M) M := by
  have hinl : ∀ {a : ℕ} (i : Fin a),
      (finSumFinEquiv (.inl i : Fin a ⊕ Fin 0) : Fin (a + 0)) = i := fun _ ↦ Fin.ext rfl
  have hz : traceLoops (traceRawWire 0 M) = 0 := by
    rw [traceLoops_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l
    exact Fin.elim0 l
  refine molIso_of_wire_eq (by omega) (fun x ↦ ?_)
  rw [traceEquiv_apply_eq_iff]
  refine TracePath.base ?_
  have hsrc : (tracePortEquiv m 0).symm (.inl x) = x := by
    rcases x with i | p
    · exact congrArg Sum.inl (hinl i)
    · rfl
  change tracePortEquiv n 0 (M.wire ((tracePortEquiv m 0).symm (.inl x))) = .inl (M.wire x)
  rw [hsrc]
  rcases h : M.wire x with o | q
  · have hsymm : (finSumFinEquiv : Fin n ⊕ Fin 0 ≃ Fin (n + 0)).symm o = .inl o :=
      finSumFinEquiv.symm_apply_eq.mpr (hinl o).symm
    simp [tracePortEquiv, hsymm]
  · rfl

/-- Commutes external port relabeling `relabelLeft` past `trace k`. -/
theorem trace_relabel_ext {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂) (k : ℕ)
    (M : Mol α (m₁ + k) (n₁ + k)) :
    MolIso (trace k (relabelMol (relabelLeft k eIn) (relabelLeft k eOut) M))
      (relabelMol eIn eOut (trace k M)) := by
  let N := relabelMol (relabelLeft k eIn) (relabelLeft k eOut) M
  let eS : (Fin m₁ ⊕ NodeOutPort M.node) ≃ (Fin m₂ ⊕ NodeOutPort M.node) :=
    eIn.sumCongr (Equiv.refl _)
  let eT : (Fin n₁ ⊕ NodeInPort M.node) ≃ (Fin n₂ ⊕ NodeInPort M.node) :=
    eOut.sumCongr (Equiv.refl _)
  let eL := Equiv.refl (Fin k)
  have hcomm : ∀ x,
      eT.sumCongr eL (traceRawWire k M x) = traceRawWire k N (eS.sumCongr eL x) := by
    intro x
    have hsrc : ((relabelLeft k eIn).symm.sumCongr (Equiv.refl _))
        ((tracePortEquiv m₂ k).symm (eS.sumCongr eL x)) =
        (tracePortEquiv m₁ k).symm x := by
      rcases x with (i | p) | l
      · change Sum.inl ((relabelLeft k eIn).symm (finSumFinEquiv (.inl (eIn i)))) =
          Sum.inl (finSumFinEquiv (.inl i))
        exact congrArg Sum.inl ((Equiv.symm_apply_eq _).mpr (relabelLeft_inl k eIn i).symm)
      · rfl
      · change Sum.inl ((relabelLeft k eIn).symm (finSumFinEquiv (.inr l))) =
          Sum.inl (finSumFinEquiv (.inr l))
        exact congrArg Sum.inl ((Equiv.symm_apply_eq _).mpr (relabelLeft_inr k eIn l).symm)
    have htgt : ∀ y : Fin (n₁ + k) ⊕ NodeInPort M.node,
        eT.sumCongr eL (tracePortEquiv n₁ k y) =
          tracePortEquiv n₂ k (((relabelLeft k eOut).sumCongr (Equiv.refl _)) y) := by
      rintro (idx | q)
      · obtain ⟨o | l, rfl⟩ := finSumFinEquiv.surjective idx
        · change eT.sumCongr eL (tracePortEquiv n₁ k (.inl (finSumFinEquiv (.inl o)))) =
            tracePortEquiv n₂ k (.inl (relabelLeft k eOut (finSumFinEquiv (.inl o))))
          rw [relabelLeft_inl]
          simp [tracePortEquiv, eT, eL]
        · change eT.sumCongr eL (tracePortEquiv n₁ k (.inl (finSumFinEquiv (.inr l)))) =
            tracePortEquiv n₂ k (.inl (relabelLeft k eOut (finSumFinEquiv (.inr l))))
          rw [relabelLeft_inr]
          simp [tracePortEquiv, eT, eL]
      · rfl
    change eT.sumCongr eL (tracePortEquiv n₁ k (M.wire ((tracePortEquiv m₁ k).symm x))) =
      tracePortEquiv n₂ k (((relabelLeft k eOut).sumCongr (Equiv.refl _))
        (M.wire (((relabelLeft k eIn).symm.sumCongr (Equiv.refl _))
          ((tracePortEquiv m₂ k).symm (eS.sumCongr eL x)))))
    rw [hsrc, htgt]
  refine molIso_of_wire_eq ?_ (fun (x : Fin m₂ ⊕ NodeOutPort M.node) ↦ ?_)
  · exact congrArg (M.loops + ·) (traceLoops_congr eS eT eL _ (traceRawWire k N) hcomm).symm
  · have hc := traceEquiv_congr eS eT eL (traceRawWire k M) (traceRawWire k N) hcomm (eS.symm x)
    rw [eS.apply_symm_apply] at hc
    exact hc.symm

/-- Feedback-wire permutation invariance of `trace` along `e : Fin k₁ ≃ Fin k₂`. -/
theorem trace_relabel_feedback {α : Type u} {m n k₁ k₂ : ℕ}
    (e : Fin k₁ ≃ Fin k₂) (M : Mol α (m + k₁) (n + k₁)) :
    MolIso (trace k₂ (relabelMol (relabelRight m e) (relabelRight n e) M)) (trace k₁ M) := by
  let N := relabelMol (relabelRight m e) (relabelRight n e) M
  let eS := Equiv.refl (Fin m ⊕ NodeOutPort M.node)
  let eT := Equiv.refl (Fin n ⊕ NodeInPort M.node)
  have hcomm : ∀ x,
      eT.sumCongr e (traceRawWire k₁ M x) = traceRawWire k₂ N (eS.sumCongr e x) := by
    intro x
    have hsrc : ((relabelRight m e).symm.sumCongr (Equiv.refl _))
        ((tracePortEquiv m k₂).symm (eS.sumCongr e x)) =
        (tracePortEquiv m k₁).symm x := by
      rcases x with (i | p) | l
      · change Sum.inl ((relabelRight m e).symm (finSumFinEquiv (.inl i))) =
          Sum.inl (finSumFinEquiv (.inl i))
        exact congrArg Sum.inl ((Equiv.symm_apply_eq _).mpr (relabelRight_inl m e i).symm)
      · rfl
      · change Sum.inl ((relabelRight m e).symm (finSumFinEquiv (.inr (e l)))) =
          Sum.inl (finSumFinEquiv (.inr l))
        exact congrArg Sum.inl ((Equiv.symm_apply_eq _).mpr (relabelRight_inr m e l).symm)
    have htgt : ∀ y : Fin (n + k₁) ⊕ NodeInPort M.node,
        eT.sumCongr e (tracePortEquiv n k₁ y) =
          tracePortEquiv n k₂ (((relabelRight n e).sumCongr (Equiv.refl _)) y) := by
      rintro (idx | q)
      · obtain ⟨o | l, rfl⟩ := finSumFinEquiv.surjective idx
        · change eT.sumCongr e (tracePortEquiv n k₁ (.inl (finSumFinEquiv (.inl o)))) =
            tracePortEquiv n k₂ (.inl (relabelRight n e (finSumFinEquiv (.inl o))))
          rw [relabelRight_inl]
          simp [tracePortEquiv, eT]
        · change eT.sumCongr e (tracePortEquiv n k₁ (.inl (finSumFinEquiv (.inr l)))) =
            tracePortEquiv n k₂ (.inl (relabelRight n e (finSumFinEquiv (.inr l))))
          rw [relabelRight_inr]
          simp [tracePortEquiv, eT]
      · rfl
    change eT.sumCongr e (tracePortEquiv n k₁ (M.wire ((tracePortEquiv m k₁).symm x))) =
      tracePortEquiv n k₂ (((relabelRight n e).sumCongr (Equiv.refl _))
        (M.wire (((relabelRight m e).symm.sumCongr (Equiv.refl _))
          ((tracePortEquiv m k₂).symm (eS.sumCongr e x)))))
    rw [hsrc, htgt]
  refine molIso_of_wire_eq ?_ (fun (x : Fin m ⊕ NodeOutPort M.node) ↦ ?_)
  · exact congrArg (M.loops + ·) (traceLoops_congr eS eT e _ (traceRawWire k₂ N) hcomm).symm
  · exact (traceEquiv_congr eS eT e (traceRawWire k₁ M) (traceRawWire k₂ N) hcomm x).symm

/-- Sequential feedback tracing `trace k₁ (trace k₂ M)` is isomorphic to combined feedback tracing
`trace (k₁ + k₂)` up to `finAddAssocEquiv`. -/
theorem trace_add {α : Type u} {m n k₁ k₂ : ℕ}
    (M : Mol α ((m + k₁) + k₂) ((n + k₁) + k₂)) :
    MolIso (trace k₁ (trace k₂ M))
      (trace (k₁ + k₂) (relabelMol (finAddAssocEquiv m k₁ k₂) (finAddAssocEquiv n k₁ k₂) M)) := by
  let N := relabelMol (finAddAssocEquiv m k₁ k₂) (finAddAssocEquiv n k₁ k₂) M
  let w₀ : (((Fin m ⊕ NodeOutPort M.node) ⊕ Fin k₁) ⊕ Fin k₂) ≃
      (((Fin n ⊕ NodeInPort M.node) ⊕ Fin k₁) ⊕ Fin k₂) :=
    ((tracePortEquiv m k₁).sumCongr (Equiv.refl (Fin k₂))).symm.trans
      ((traceRawWire k₂ M).trans ((tracePortEquiv n k₁).sumCongr (Equiv.refl (Fin k₂))))
  have hw₀_comm : ∀ x,
      (tracePortEquiv n k₁).sumCongr (Equiv.refl (Fin k₂)) (traceRawWire k₂ M x) =
        w₀ ((tracePortEquiv m k₁).sumCongr (Equiv.refl (Fin k₂)) x) := by
    intro x
    simp [w₀]
  have houter : traceRawWire k₁ (trace k₂ M) = traceEquiv w₀ := by
    ext (x : (Fin m ⊕ NodeOutPort M.node) ⊕ Fin k₁)
    have hc := traceEquiv_congr (tracePortEquiv m k₁) (tracePortEquiv n k₁)
      (Equiv.refl (Fin k₂)) (traceRawWire k₂ M) w₀ hw₀_comm ((tracePortEquiv m k₁).symm x)
    rw [Equiv.apply_symm_apply] at hc
    exact hc
  have hcomb : combineTraceMap w₀ = traceRawWire (k₁ + k₂) N := by
    ext x
    have hsrc : ((finAddAssocEquiv m k₁ k₂).symm.sumCongr (Equiv.refl _))
        ((tracePortEquiv m (k₁ + k₂)).symm x) =
        (tracePortEquiv (m + k₁) k₂).symm
          (((tracePortEquiv m k₁).symm.sumCongr (Equiv.refl (Fin k₂)))
            ((assocTraceEquiv k₁ k₂).symm x)) := by
      rcases x with (i | p) | l
      · exact congrArg Sum.inl
          ((Equiv.symm_apply_eq _).mpr (finAddAssocEquiv_inl_inl m k₁ k₂ i).symm)
      · rfl
      · obtain ⟨l₁ | l₂, rfl⟩ := finSumFinEquiv.surjective l
        · have h1 : (assocTraceEquiv k₁ k₂).symm
              (.inr (finSumFinEquiv (.inl l₁)) : (Fin m ⊕ NodeOutPort M.node) ⊕ Fin (k₁ + k₂)) =
              .inl (.inr l₁) :=
            (Equiv.symm_apply_eq _).mpr rfl
          rw [h1]
          exact congrArg Sum.inl
            ((Equiv.symm_apply_eq _).mpr (finAddAssocEquiv_inl_inr m k₁ k₂ l₁).symm)
        · have h2 : (assocTraceEquiv k₁ k₂).symm
              (.inr (finSumFinEquiv (.inr l₂)) : (Fin m ⊕ NodeOutPort M.node) ⊕ Fin (k₁ + k₂)) =
              .inr l₂ :=
            (Equiv.symm_apply_eq _).mpr rfl
          rw [h2]
          exact congrArg Sum.inl
            ((Equiv.symm_apply_eq _).mpr (finAddAssocEquiv_inr m k₁ k₂ l₂).symm)
    have htgt : ∀ y : Fin ((n + k₁) + k₂) ⊕ NodeInPort M.node,
        assocTraceEquiv k₁ k₂
          (((tracePortEquiv n k₁).sumCongr (Equiv.refl (Fin k₂)))
            (tracePortEquiv (n + k₁) k₂ y)) =
        tracePortEquiv n (k₁ + k₂) (((finAddAssocEquiv n k₁ k₂).sumCongr (Equiv.refl _)) y) := by
      rintro (idx | q)
      · obtain ⟨idx₁ | l₂, rfl⟩ := finSumFinEquiv.surjective idx
        · obtain ⟨o | l₁, rfl⟩ := finSumFinEquiv.surjective idx₁
          · change assocTraceEquiv k₁ k₂
                (((tracePortEquiv n k₁).sumCongr (Equiv.refl (Fin k₂)))
                  (tracePortEquiv (n + k₁) k₂
                    (.inl (finSumFinEquiv (.inl (finSumFinEquiv (.inl o))))))) =
              tracePortEquiv n (k₁ + k₂) (.inl (finAddAssocEquiv n k₁ k₂
                (finSumFinEquiv (.inl (finSumFinEquiv (.inl o))))))
            rw [finAddAssocEquiv_inl_inl, tracePortEquiv_inl_inl, Equiv.sumCongr_apply,
              Sum.map_inl, tracePortEquiv_inl_inl, tracePortEquiv_inl_inl]
            rfl
          · change assocTraceEquiv k₁ k₂
                (((tracePortEquiv n k₁).sumCongr (Equiv.refl (Fin k₂)))
                  (tracePortEquiv (n + k₁) k₂
                    (.inl (finSumFinEquiv (.inl (finSumFinEquiv (.inr l₁))))))) =
              tracePortEquiv n (k₁ + k₂) (.inl (finAddAssocEquiv n k₁ k₂
                (finSumFinEquiv (.inl (finSumFinEquiv (.inr l₁))))))
            rw [finAddAssocEquiv_inl_inr, tracePortEquiv_inl_inl, Equiv.sumCongr_apply,
              Sum.map_inl, tracePortEquiv_inl_inr, tracePortEquiv_inl_inr]
            rfl
        · change assocTraceEquiv k₁ k₂
              (((tracePortEquiv n k₁).sumCongr (Equiv.refl (Fin k₂)))
                (tracePortEquiv (n + k₁) k₂ (.inl (finSumFinEquiv (.inr l₂))))) =
            tracePortEquiv n (k₁ + k₂) (.inl (finAddAssocEquiv n k₁ k₂ (finSumFinEquiv (.inr l₂))))
          rw [finAddAssocEquiv_inr, tracePortEquiv_inl_inr, Equiv.sumCongr_apply, Sum.map_inr,
            Equiv.refl_apply, tracePortEquiv_inl_inr]
          rfl
      · rfl
    change assocTraceEquiv k₁ k₂
        (((tracePortEquiv n k₁).sumCongr (Equiv.refl (Fin k₂)))
          (tracePortEquiv (n + k₁) k₂
            (M.wire ((tracePortEquiv (m + k₁) k₂).symm
              (((tracePortEquiv m k₁).symm.sumCongr (Equiv.refl (Fin k₂)))
                ((assocTraceEquiv k₁ k₂).symm x)))))) =
      tracePortEquiv n (k₁ + k₂)
        (((finAddAssocEquiv n k₁ k₂).sumCongr (Equiv.refl _))
          (M.wire (((finAddAssocEquiv m k₁ k₂).symm.sumCongr (Equiv.refl _))
            ((tracePortEquiv m (k₁ + k₂)).symm x))))
    rw [hsrc, htgt]
  refine molIso_of_wire_eq ?_ (fun (x : Fin m ⊕ NodeOutPort M.node) ↦ ?_)
  · have hl₂ : traceLoops (traceRawWire k₂ M) = traceLoops w₀ :=
      traceLoops_congr _ _ _ _ _ hw₀_comm
    have hl₁ : traceLoops (traceRawWire k₁ (trace k₂ M)) = traceLoops (traceEquiv w₀) :=
      congrArg traceLoops houter
    have hlN : traceLoops (traceRawWire (k₁ + k₂) N) = traceLoops (combineTraceMap w₀) :=
      congrArg traceLoops hcomb.symm
    change M.loops + traceLoops (traceRawWire k₂ M) + traceLoops (traceRawWire k₁ (trace k₂ M)) =
      M.loops + traceLoops (traceRawWire (k₁ + k₂) N)
    rw [hl₂, hl₁, hlN, traceLoops_add w₀]
    omega
  · change traceEquiv (traceRawWire k₁ (trace k₂ M)) x = traceEquiv (traceRawWire (k₁ + k₂) N) x
    rw [houter, ← hcomb]
    exact traceEquiv_add w₀ x

/-- Equivalence swapping the two outer feedback blocks in `Fin ((m + k₁) + k₂)`. -/
@[expose] def swapFeedbackEquiv (m k₁ k₂ : ℕ) :
    Fin ((m + k₁) + k₂) ≃ Fin ((m + k₂) + k₁) :=
  (finAddAssocEquiv m k₁ k₂).trans
    ((relabelRight m (finAddCommEquiv k₁ k₂)).trans (finAddAssocEquiv m k₂ k₁).symm)

@[simp]
lemma swapFeedbackEquiv_val (m k₁ k₂ : ℕ) (x : Fin ((m + k₁) + k₂)) :
    (swapFeedbackEquiv m k₁ k₂ x).val =
      if x.val < m then x.val
      else if x.val < m + k₁ then m + k₂ + (x.val - m)
      else m + (x.val - m - k₁) := by
  simp only [swapFeedbackEquiv, Equiv.trans_apply, finAddAssocEquiv_symm_val, relabelRight_val,
    finAddAssocEquiv_val, finAddCommEquiv_val]
  split_ifs <;> omega

/-- Commutativity of sequential traces `trace k₁ (trace k₂ M)` and `trace k₂ (trace k₁ ...)`. -/
theorem trace_comm {α : Type u} {m n k₁ k₂ : ℕ}
    (M : Mol α ((m + k₁) + k₂) ((n + k₁) + k₂)) :
    MolIso (trace k₁ (trace k₂ M))
      (trace k₂ (trace k₁
        (relabelMol (swapFeedbackEquiv m k₁ k₂) (swapFeedbackEquiv n k₁ k₂) M))) := by
  have h1 := trace_add M
  have h2 := (trace_relabel_feedback (finAddCommEquiv k₁ k₂)
    (relabelMol (finAddAssocEquiv m k₁ k₂) (finAddAssocEquiv n k₁ k₂) M)).symm
  let M' := relabelMol (swapFeedbackEquiv m k₁ k₂) (swapFeedbackEquiv n k₁ k₂) M
  have h3 := (trace_add M').symm
  have heq : relabelMol (relabelRight m (finAddCommEquiv k₁ k₂))
        (relabelRight n (finAddCommEquiv k₁ k₂))
        (relabelMol (finAddAssocEquiv m k₁ k₂) (finAddAssocEquiv n k₁ k₂) M) =
      relabelMol (finAddAssocEquiv m k₂ k₁) (finAddAssocEquiv n k₂ k₁) M' := by
    dsimp only [M']
    rw [relabelMol_relabelMol_eq, relabelMol_relabelMol_eq]
    congr 1
    · ext x; simp [swapFeedbackEquiv]
    · ext x; simp [swapFeedbackEquiv]
  rw [heq] at h2
  exact h1.trans (h2.trans h3)

/-- Superposing / left-tightening law: `trace k` on the right factor of `tensor A B` commutes past
`A`. -/
theorem trace_tensor_left {α : Type u} {m₁ n₁ m₂ n₂ k : ℕ}
    (A : Mol α m₁ n₁) (B : Mol α (m₂ + k) (n₂ + k)) :
    MolIso
      (trace k (relabelMol (finAddAssocEquiv m₁ m₂ k).symm (finAddAssocEquiv n₁ n₂ k).symm
        (tensor A B)))
      (tensor A (trace k B)) := by
  let M := relabelMol (finAddAssocEquiv m₁ m₂ k).symm (finAddAssocEquiv n₁ n₂ k).symm (tensor A B)
  let eS : ((Fin m₁ ⊕ NodeOutPort A.node) ⊕ (Fin m₂ ⊕ NodeOutPort B.node)) ≃
      (Fin (m₁ + m₂) ⊕ NodeOutPort (tensorNode A B)) :=
    (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr (tensorOutEquiv A B))
  let eT : ((Fin n₁ ⊕ NodeInPort A.node) ⊕ (Fin n₂ ⊕ NodeInPort B.node)) ≃
      (Fin (n₁ + n₂) ⊕ NodeInPort (tensorNode A B)) :=
    (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr (tensorInEquiv A B))
  let wSum := sumLeftTraceMap A.wire (traceRawWire k B)
  have htgt_inl : ∀ ya : Fin n₁ ⊕ NodeInPort A.node,
      eT.sumCongr (Equiv.refl (Fin k)) ((Equiv.sumAssoc _ _ _).symm (.inl ya)) =
        tracePortEquiv (n₁ + n₂) k
          (((finAddAssocEquiv n₁ n₂ k).symm.sumCongr (Equiv.refl _))
            (((Equiv.sumSumSumComm _ _ _ _).trans
              (finSumFinEquiv.sumCongr (tensorInEquiv A B))) (.inl ya))) := by
    rintro (o₁ | q₁)
    · have h1 : (finAddAssocEquiv n₁ n₂ k).symm (finSumFinEquiv (.inl o₁)) =
          finSumFinEquiv (.inl (finSumFinEquiv (.inl o₁))) :=
        (Equiv.symm_apply_eq _).mpr (finAddAssocEquiv_inl_inl n₁ n₂ k o₁).symm
      change Sum.inl (eT (.inl (.inl o₁))) =
        tracePortEquiv (n₁ + n₂) k (.inl ((finAddAssocEquiv n₁ n₂ k).symm
          (finSumFinEquiv (.inl o₁))))
      rw [h1]
      simp [tracePortEquiv, eT]
    · rfl
  have htgt_inr : ∀ zb : Fin (n₂ + k) ⊕ NodeInPort B.node,
      eT.sumCongr (Equiv.refl (Fin k))
          ((Equiv.sumAssoc _ _ _).symm (.inr (tracePortEquiv n₂ k zb))) =
        tracePortEquiv (n₁ + n₂) k
          (((finAddAssocEquiv n₁ n₂ k).symm.sumCongr (Equiv.refl _))
            (((Equiv.sumSumSumComm _ _ _ _).trans
              (finSumFinEquiv.sumCongr (tensorInEquiv A B))) (.inr zb))) := by
    rintro (idx₂ | q₂)
    · obtain ⟨o₂ | l, rfl⟩ := finSumFinEquiv.surjective idx₂
      · have h2 : (finAddAssocEquiv n₁ n₂ k).symm
            (finSumFinEquiv (.inr (finSumFinEquiv (.inl o₂)))) =
            finSumFinEquiv (.inl (finSumFinEquiv (.inr o₂))) :=
          (Equiv.symm_apply_eq _).mpr (finAddAssocEquiv_inl_inr n₁ n₂ k o₂).symm
        have hlhs : eT.sumCongr (Equiv.refl (Fin k))
            ((Equiv.sumAssoc _ _ _).symm
              (.inr (tracePortEquiv n₂ k (.inl (finSumFinEquiv (.inl o₂)))))) =
            .inl (.inl (finSumFinEquiv (.inr o₂))) := by
          simp [tracePortEquiv, eT]
        have hrhs : tracePortEquiv (n₁ + n₂) k
            (((finAddAssocEquiv n₁ n₂ k).symm.sumCongr (Equiv.refl _))
              (((Equiv.sumSumSumComm _ _ _ _).trans
                (finSumFinEquiv.sumCongr (tensorInEquiv A B)))
                (.inr (.inl (finSumFinEquiv (.inl o₂)))))) =
            tracePortEquiv (n₁ + n₂) k (.inl ((finAddAssocEquiv n₁ n₂ k).symm
              (finSumFinEquiv (.inr (finSumFinEquiv (.inl o₂)))))) := rfl
        rw [hlhs, hrhs, h2]
        simp [tracePortEquiv]
      · have h3 : (finAddAssocEquiv n₁ n₂ k).symm
            (finSumFinEquiv (.inr (finSumFinEquiv (.inr l)))) =
            finSumFinEquiv (.inr l) :=
          (Equiv.symm_apply_eq _).mpr (finAddAssocEquiv_inr n₁ n₂ k l).symm
        have hlhs : eT.sumCongr (Equiv.refl (Fin k))
            ((Equiv.sumAssoc _ _ _).symm
              (.inr (tracePortEquiv n₂ k (.inl (finSumFinEquiv (.inr l)))))) =
            .inr l := by
          simp [tracePortEquiv]
        have hrhs : tracePortEquiv (n₁ + n₂) k
            (((finAddAssocEquiv n₁ n₂ k).symm.sumCongr (Equiv.refl _))
              (((Equiv.sumSumSumComm _ _ _ _).trans
                (finSumFinEquiv.sumCongr (tensorInEquiv A B)))
                (.inr (.inl (finSumFinEquiv (.inr l)))))) =
            tracePortEquiv (n₁ + n₂) k (.inl ((finAddAssocEquiv n₁ n₂ k).symm
              (finSumFinEquiv (.inr (finSumFinEquiv (.inr l)))))) := rfl
        rw [hlhs, hrhs, h3]
        simp [tracePortEquiv]
    · rfl
  have hcomm : ∀ x,
      eT.sumCongr (Equiv.refl (Fin k)) (wSum x) =
        traceRawWire k M (eS.sumCongr (Equiv.refl (Fin k)) x) := by
    rintro (((i₁ | p₁) | (i₂ | p₂)) | l)
    · have h1 := htgt_inl (A.wire (.inl i₁))
      change eT.sumCongr (Equiv.refl _) ((Equiv.sumAssoc _ _ _).symm (.inl (A.wire (.inl i₁)))) =
        tracePortEquiv (n₁ + n₂) k (((finAddAssocEquiv n₁ n₂ k).symm.sumCongr (Equiv.refl _))
          ((tensor A B).wire (.inl (finAddAssocEquiv m₁ m₂ k
            (finSumFinEquiv (.inl (finSumFinEquiv (.inl i₁))))))))
      rw [finAddAssocEquiv_inl_inl, tensor_wire_inl_inl]
      convert h1 using 3
      cases A.wire (.inl i₁) <;> rfl
    · have h1 := htgt_inl (A.wire (.inr p₁))
      change eT.sumCongr (Equiv.refl _) ((Equiv.sumAssoc _ _ _).symm (.inl (A.wire (.inr p₁)))) =
        tracePortEquiv (n₁ + n₂) k (((finAddAssocEquiv n₁ n₂ k).symm.sumCongr (Equiv.refl _))
          ((tensor A B).wire (.inr (tensorOutEquiv A B (.inl p₁)))))
      rw [tensor_wire_inr_inl]
      convert h1 using 3
      cases A.wire (.inr p₁) <;> rfl
    · have h2 := htgt_inr (B.wire (.inl (finSumFinEquiv (.inl i₂))))
      change eT.sumCongr (Equiv.refl _)
          ((Equiv.sumAssoc _ _ _).symm
            (.inr (tracePortEquiv n₂ k (B.wire (.inl (finSumFinEquiv (.inl i₂))))))) =
        tracePortEquiv (n₁ + n₂) k (((finAddAssocEquiv n₁ n₂ k).symm.sumCongr (Equiv.refl _))
          ((tensor A B).wire (.inl (finAddAssocEquiv m₁ m₂ k
            (finSumFinEquiv (.inl (finSumFinEquiv (.inr i₂))))))))
      rw [finAddAssocEquiv_inl_inr, tensor_wire_inl_inr]
      convert h2 using 3
      cases B.wire (.inl (finSumFinEquiv (.inl i₂))) <;> rfl
    · have h2 := htgt_inr (B.wire (.inr p₂))
      change eT.sumCongr (Equiv.refl _)
          ((Equiv.sumAssoc _ _ _).symm (.inr (tracePortEquiv n₂ k (B.wire (.inr p₂))))) =
        tracePortEquiv (n₁ + n₂) k (((finAddAssocEquiv n₁ n₂ k).symm.sumCongr (Equiv.refl _))
          ((tensor A B).wire (.inr (tensorOutEquiv A B (.inr p₂)))))
      rw [tensor_wire_inr_inr]
      convert h2 using 3
      cases B.wire (.inr p₂) <;> rfl
    · have h3 := htgt_inr (B.wire (.inl (finSumFinEquiv (.inr l))))
      change eT.sumCongr (Equiv.refl _)
          ((Equiv.sumAssoc _ _ _).symm
            (.inr (tracePortEquiv n₂ k (B.wire (.inl (finSumFinEquiv (.inr l))))))) =
        tracePortEquiv (n₁ + n₂) k (((finAddAssocEquiv n₁ n₂ k).symm.sumCongr (Equiv.refl _))
          ((tensor A B).wire (.inl (finAddAssocEquiv m₁ m₂ k (finSumFinEquiv (.inr l))))))
      rw [finAddAssocEquiv_inr, tensor_wire_inl_inr]
      convert h3 using 3
      cases B.wire (.inl (finSumFinEquiv (.inr l))) <;> rfl
  refine molIso_of_wire_eq ?_ (fun (x : Fin (m₁ + m₂) ⊕ NodeOutPort (tensorNode A B)) ↦ ?_)
  · have hl := (traceLoops_congr eS eT (Equiv.refl (Fin k)) wSum (traceRawWire k M) hcomm).symm
    simp only [relabelMol_loops, tensor_loops, trace_loops]
    erw [hl, traceLoops_sumLeft]
    omega
  · obtain ⟨s, rfl⟩ := eS.surjective x
    have hc := traceEquiv_congr eS eT (Equiv.refl (Fin k)) wSum (traceRawWire k M) hcomm s
    rw [traceEquiv_sumLeft] at hc
    dsimp only [M] at hc
    refine hc.symm.trans ?_
    rcases s with (i₁ | p₁) | (i₂ | p₂)
    · change eT (.inl (A.wire (.inl i₁))) =
        (tensor A (trace k B)).wire (.inl (finSumFinEquiv (.inl i₁)))
      rw [tensor_wire_inl_inl]
      cases A.wire (.inl i₁) <;> rfl
    · change eT (.inl (A.wire (.inr p₁))) =
        (tensor A (trace k B)).wire (.inr (tensorOutEquiv A (trace k B) (.inl p₁)))
      rw [tensor_wire_inr_inl]
      cases A.wire (.inr p₁) <;> rfl
    · change eT (.inr ((trace k B).wire (.inl i₂))) =
        (tensor A (trace k B)).wire (.inl (finSumFinEquiv (.inr i₂)))
      rw [tensor_wire_inl_inr]
      cases (trace k B).wire (.inl i₂) <;> rfl
    · change eT (.inr ((trace k B).wire (.inr p₂))) =
        (tensor A (trace k B)).wire (.inr (tensorOutEquiv A (trace k B) (.inr p₂)))
      erw [tensor_wire_inr_inr]
      cases (trace k B).wire (.inr p₂) <;> rfl

/-- Equivalence moving `k` from `Fin ((m₁ + k) + m₂)` to the outer right block
`Fin ((m₁ + m₂) + k)`. -/
@[expose] def pullRightFeedbackEquiv (m₁ m₂ k : ℕ) :
    Fin ((m₁ + k) + m₂) ≃ Fin ((m₁ + m₂) + k) :=
  (finAddAssocEquiv m₁ k m₂).trans
    ((relabelRight m₁ (finAddCommEquiv k m₂)).trans (finAddAssocEquiv m₁ m₂ k).symm)

@[simp]
lemma pullRightFeedbackEquiv_val (m₁ m₂ k : ℕ) (x : Fin ((m₁ + k) + m₂)) :
    (pullRightFeedbackEquiv m₁ m₂ k x).val =
      if x.val < m₁ then x.val
      else if x.val < m₁ + k then m₁ + m₂ + (x.val - m₁)
      else m₁ + (x.val - m₁ - k) := by
  simp only [pullRightFeedbackEquiv, Equiv.trans_apply, finAddAssocEquiv_symm_val, relabelRight_val,
    finAddAssocEquiv_val, finAddCommEquiv_val]
  split_ifs <;> omega

/-- Right-tightening law: `trace k` on the left factor of `tensor A B` commutes past `B`. -/
theorem trace_tensor_right {α : Type u} {m₁ n₁ m₂ n₂ k : ℕ}
    (A : Mol α (m₁ + k) (n₁ + k)) (B : Mol α m₂ n₂) :
    MolIso
      (trace k (relabelMol (pullRightFeedbackEquiv m₁ m₂ k) (pullRightFeedbackEquiv n₁ n₂ k)
        (tensor A B)))
      (tensor (trace k A) B) := by
  have hcomm1 := tensor_comm A B
  have hstep1 : MolIso
      (relabelMol (pullRightFeedbackEquiv m₁ m₂ k) (pullRightFeedbackEquiv n₁ n₂ k) (tensor A B))
      (relabelMol (relabelLeft k (finAddCommEquiv m₂ m₁)) (relabelLeft k (finAddCommEquiv n₂ n₁))
        (relabelMol (finAddAssocEquiv m₂ m₁ k).symm (finAddAssocEquiv n₂ n₁ k).symm
          (tensor B A))) := by
    have hrel := relabelMol_congr
      ((finAddAssocEquiv m₂ m₁ k).symm.trans (relabelLeft k (finAddCommEquiv m₂ m₁)))
      ((finAddAssocEquiv n₂ n₁ k).symm.trans (relabelLeft k (finAddCommEquiv n₂ n₁)))
      hcomm1
    rw [relabelMol_relabelMol_eq] at hrel ⊢
    have he : ∀ a b : ℕ, pullRightFeedbackEquiv a b k =
        (finAddCommEquiv (a + k) b).trans
          ((finAddAssocEquiv b a k).symm.trans (relabelLeft k (finAddCommEquiv b a))) := by
      intro a b
      ext x
      simp only [Equiv.trans_apply, pullRightFeedbackEquiv_val, relabelLeft_val,
        finAddAssocEquiv_symm_val, finAddCommEquiv_val]
      split_ifs <;> omega
    rw [he m₁ m₂, he n₁ n₂]
    exact hrel
  exact (trace_congr k hstep1).trans
    ((trace_relabel_ext _ _ k _).trans
      ((relabelMol_congr _ _ (trace_tensor_left B A)).trans (tensor_comm B (trace k A))))

/-- Sequential composition `comp M₁ M₂ : Mol α m p` wiring the `n` outgoing arrows of
`M₁ : Mol α m n` to the `n` incoming arrows of `M₂ : Mol α n p`. -/
@[expose] def comp {α : Type u} {m n p : ℕ} (M₁ : Mol α m n) (M₂ : Mol α n p) : Mol α m p :=
  trace n (relabelMol (Equiv.refl (Fin (m + n))) (finAddCommEquiv n p) (tensor M₁ M₂))

/-- Congruence of `comp` with respect to `MolIso`. -/
theorem comp_congr {α : Type u} {m n p : ℕ}
    {M₁ M₁' : Mol α m n} {M₂ M₂' : Mol α n p}
    (h₁ : MolIso M₁ M₁') (h₂ : MolIso M₂ M₂') :
    MolIso (comp M₁ M₂) (comp M₁' M₂') :=
  trace_congr n (relabelMol_congr _ _ (tensor_congr h₁ h₂))

/-- `comp M₁ M₂` is pure when `M₁` and `M₂` are pure. -/
theorem comp_isPure {α : Type u} {m n p : ℕ}
    {M₁ : Mol α m n} {M₂ : Mol α n p} (h₁ : M₁.IsPure) (h₂ : M₂.IsPure) :
    (comp M₁ M₂).IsPure :=
  (trace_isPure n _).mpr ((relabelMol_isPure _ _ _).mpr (tensor_isPure h₁ h₂))

end TraceAndComp

end

end Papers.arxiv_1309_6914
