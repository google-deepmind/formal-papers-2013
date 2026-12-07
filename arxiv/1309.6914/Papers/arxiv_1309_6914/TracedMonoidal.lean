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
# Traced Monoidal Rewriting Algebra for Port-Graph Molecules

This module develops the traced symmetric monoidal calculus for `Mol α m n` needed to reason about
abstracted combinator graphs and distributivity propagators in Marius Buliga, *Chemical concrete
machine* (`arXiv:1309.6914v1`), under standard Lean axioms:

1. **Boundary equivalence and unit laws**: `finCastEquiv`, `tensor_idMol`, `tensor_emptyMol_left`,
   `tensor_id_comm`, `comp_relabel_swap_mid`, `molIso_empty_of_zero`.
2. **Trace-wire and loop characterization**: `traceLoops_eq_zero_of_exit`,
   `trace_loops_zero_of_no_exit`, `comp_loops_eq`, `comp_wire_left`, `comp_wire_inl`,
   `comp_wire_right`.
3. **Traced monoidal dinaturality and feedback sliding**: `comp_tensor_id_left`,
   `tensor_id_comp_left`, `trace_dinatural`, `trace_plug_zero`, `trace_comp_left`,
   `trace_comp_right`.

## Main declarations

- `Papers.«arxiv-1309.6914».finCastEquiv`, `Papers.«arxiv-1309.6914».tensor_idMol`,
  `Papers.«arxiv-1309.6914».tensor_emptyMol_left`: cast equivalences and identity/unit laws.
- `Papers.«arxiv-1309.6914».comp_loops_eq`, `Papers.«arxiv-1309.6914».comp_wire_left`,
  `Papers.«arxiv-1309.6914».trace_loops_zero_of_no_exit`: loop and wire computation rules.
- `Papers.«arxiv-1309.6914».trace_dinatural`, `Papers.«arxiv-1309.6914».trace_plug_zero`,
  `Papers.«arxiv-1309.6914».trace_comp_left`, `Papers.«arxiv-1309.6914».trace_comp_right`:
  traced monoidal dinaturality and composition-trace sliding laws.

## Source correspondence

- `concrete_machine.tex` (Definition 2.1, Definition 4.1,
  Theorem 4.2): feedback-wire manipulations on port-graph molecules (`arXiv:1309.6914v1`).
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section BoundaryEquivsAndUnits

/-- Cast equivalence `Fin a ≃ Fin b` induced by an equality `h : a = b`. -/
@[expose] def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h; invFun := Fin.cast h.symm; left_inv _ := rfl; right_inv _ := rfl

@[simp] lemma finCastEquiv_val {a b : ℕ} (h : a = b) (x : Fin a) :
    (finCastEquiv h x).val = x.val := rfl

@[simp] lemma finCastEquiv_symm {a b : ℕ} (h : a = b) :
    (finCastEquiv h).symm = finCastEquiv h.symm := rfl

private lemma equiv_eq_refl {n : ℕ} (e : Fin n ≃ Fin n) (h : ∀ x, (e x).val = x.val) :
    e = Equiv.refl (Fin n) := Equiv.ext fun x ↦ Fin.ext (h x)

/-- `finSumCongr` of two identities is the identity equivalence. -/
theorem finSumCongr_refl (a b : ℕ) :
    finSumCongr (Equiv.refl (Fin a)) (Equiv.refl (Fin b)) = Equiv.refl (Fin (a + b)) :=
  equiv_eq_refl _ fun x ↦ by simp only [finSumCongr_val, Equiv.refl_apply]; split_ifs <;> omega

/-- `relabelLeft` of the identity equivalence is the identity equivalence. -/
theorem relabelLeft_refl (k n : ℕ) :
    relabelLeft n (Equiv.refl (Fin k)) = Equiv.refl (Fin (k + n)) :=
  equiv_eq_refl _ fun x ↦ by simp only [relabelLeft_val, Equiv.refl_apply]; split_ifs <;> omega

/-- `relabelRight` of the identity equivalence is the identity equivalence. -/
theorem relabelRight_refl (m k : ℕ) :
    relabelRight m (Equiv.refl (Fin k)) = Equiv.refl (Fin (m + k)) :=
  equiv_eq_refl _ fun x ↦ by simp only [relabelRight_val, Equiv.refl_apply]; split_ifs <;> omega

/-- Inverse of `relabelRight m e` equals `relabelRight m e.symm`. -/
theorem relabelRight_symm (m : ℕ) {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) :
    (relabelRight m e).symm = relabelRight m e.symm :=
  Equiv.ext fun x ↦ (Equiv.symm_apply_eq _).mpr <| by
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective x
    · rw [relabelRight_inl, relabelRight_inl]
    · rw [relabelRight_inr, relabelRight_inr, Equiv.apply_symm_apply]

/-- Relabeling `idMol m` on both sides by `e` yields `idMol n`. -/
theorem relabelMol_idMol {α : Type u} {m n : ℕ} (e : Fin m ≃ Fin n) :
    relabelMol (α := α) e e (idMol m) = idMol n :=
  mol_eq_of_parts rfl fun x ↦ by
    rcases x with i | p
    · change Sum.inl (e (e.symm i)) = Sum.inl i; rw [e.apply_symm_apply]
    · exact Fin.elim0 p.1

/-- Boundary relabeling on the left tensor factor factors outside `tensor`. -/
theorem tensor_relabel_left {α : Type u} {m₁ m₁' n₁ n₁' m₂ n₂ : ℕ}
    (eIn : Fin m₁ ≃ Fin m₁') (eOut : Fin n₁ ≃ Fin n₁') (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) :
    tensor (relabelMol eIn eOut M₁) M₂ =
      relabelMol (relabelLeft m₂ eIn) (relabelLeft n₂ eOut) (tensor M₁ M₂) := by
  conv_lhs => rw [← relabelMol_refl_eq M₂]
  exact tensor_relabelMol_eq eIn eOut (Equiv.refl _) (Equiv.refl _) M₁ M₂

/-- Boundary relabeling on the right tensor factor factors outside `tensor`. -/
theorem tensor_relabel_right {α : Type u} {m₁ n₁ m₂ m₂' n₂ n₂' : ℕ}
    (M₁ : Mol α m₁ n₁) (eIn : Fin m₂ ≃ Fin m₂') (eOut : Fin n₂ ≃ Fin n₂') (M₂ : Mol α m₂ n₂) :
    tensor M₁ (relabelMol eIn eOut M₂) =
      relabelMol (relabelRight m₁ eIn) (relabelRight n₁ eOut) (tensor M₁ M₂) := by
  conv_lhs => rw [← relabelMol_refl_eq M₁]
  exact tensor_relabelMol_eq (Equiv.refl _) (Equiv.refl _) eIn eOut M₁ M₂

/-- Tensor of two identity molecules is isomorphic to `idMol (m + n)`. -/
theorem tensor_idMol {α : Type u} (m n : ℕ) :
    MolIso (tensor (idMol (α := α) m) (idMol n)) (idMol (m + n)) := by
  refine ⟨rfl, Equiv.refl (Fin 0), fun v ↦ Fin.elim0 v, fun x ↦ ?_⟩
  rcases x with idx | p
  · obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective idx <;>
      [rw [tensor_wire_inl_inl]; rw [tensor_wire_inl_inr]] <;> rfl
  · exact Fin.elim0 p.1

/-- Left unit law for `emptyMol` up to `finCastEquiv`. -/
theorem tensor_emptyMol_left {α : Type u} {m n : ℕ} (M : Mol α m n) :
    MolIso (tensor emptyMol M)
      (relabelMol (finCastEquiv (Nat.zero_add m).symm)
        (finCastEquiv (Nat.zero_add n).symm) M) := by
  have he (k : ℕ) : finAddCommEquiv k 0 = finCastEquiv (Nat.zero_add k).symm :=
    Equiv.ext fun x ↦ Fin.ext <| by
      rw [finAddCommEquiv_val, finCastEquiv_val]; split_ifs <;> omega
  have h := (molIso_relabel_symm (tensor_comm (emptyMol (α := α)) M).symm).symm
  rw [finAddCommEquiv_symm, finAddCommEquiv_symm, he m, he n] at h
  exact h.trans (relabelMol_congr _ _ (tensor_emptyMol_right M))

/-- Commuting `idMol m` past an arbitrary molecule `A` via `finAddCommEquiv`. -/
theorem tensor_id_comm {α : Type u} {a b : ℕ} (m : ℕ) (A : Mol α a b) :
    MolIso (tensor (idMol m) A)
      (relabelMol (finAddCommEquiv a m) (finAddCommEquiv b m) (tensor A (idMol m))) := by
  have h := relabelMol_congr (finAddCommEquiv a m) (finAddCommEquiv b m)
    (tensor_comm (idMol (α := α) m) A).symm
  rw [relabelMol_relabelMol_eq, ← finAddCommEquiv_symm m a, ← finAddCommEquiv_symm m b,
    Equiv.self_trans_symm, Equiv.self_trans_symm, relabelMol_refl_eq] at h
  exact h.symm

/-- Cancellation of a middle relabeling between `comp (relabelMol eIn eMid A) B`. -/
theorem comp_relabel_swap_mid {α : Type u} {m₁ m₂ n₁ n₂ p : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eMid : Fin n₁ ≃ Fin n₂) (A : Mol α m₁ n₁) (B : Mol α n₂ p) :
    MolIso (comp (relabelMol eIn eMid A) B)
      (relabelMol eIn (Equiv.refl (Fin p))
        (comp A (relabelMol eMid.symm (Equiv.refl (Fin p)) B))) := by
  have hA : relabelMol eIn eMid A =
      relabelMol eIn (Equiv.refl (Fin n₂)) (relabelMol (Equiv.refl (Fin m₁)) eMid A) := by
    rw [relabelMol_relabelMol_eq, Equiv.refl_trans, Equiv.trans_refl]
  have hB : relabelMol eMid (Equiv.refl (Fin p))
      (relabelMol eMid.symm (Equiv.refl (Fin p)) B) = B := by
    rw [relabelMol_relabelMol_eq, Equiv.symm_trans_self, Equiv.refl_trans, relabelMol_refl_eq]
  rw [hA]; refine (comp_relabel_left eIn _ B).trans (relabelMol_congr eIn (Equiv.refl _) ?_)
  conv_lhs => rw [← hB]
  exact comp_relabel_mid eMid A _

/-- Any `0 → 0` molecule with zero nodes and zero loops is isomorphic to `emptyMol`. -/
theorem molIso_empty_of_zero {α : Type u} {G : Mol α 0 0} (hn : G.numNodes = 0)
    (hl : G.loops = 0) : MolIso G emptyMol := by
  refine ⟨hl, finCastEquiv hn, fun v ↦ Fin.elim0 (finCastEquiv hn v), fun x ↦ ?_⟩
  rcases x with i | p <;> [exact Fin.elim0 i; exact Fin.elim0 (finCastEquiv hn p.1)]

end BoundaryEquivsAndUnits

section TraceAndCompWires

/-- If every feedback input exits immediately to `T`, `traceLoops w = 0`. -/
theorem traceLoops_eq_zero_of_exit {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) (h : ∀ l : Fin k, ∃ t : T, w (.inr l) = .inl t) :
    traceLoops w = 0 := by
  rw [traceLoops_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro l _; simp only [Bool.and_eq_true, not_and]; intro hp _
  rcases h l with ⟨t, ht⟩; exact (inPureCycle_iff_not_tracePath w l).mp hp t (.base ht)

/-- Direct single-step exit criterion for `(trace k M).wire x = y`. -/
theorem trace_eq_inl {α : Type u} {m n k : ℕ} (M : Mol α (m + k) (n + k))
    {x : Fin m ⊕ NodeOutPort M.node} {y : Fin n ⊕ NodeInPort M.node}
    (h : traceRawWire k M (.inl x) = .inl y) : (trace k M).wire x = y :=
  (traceEquiv_apply_eq_iff (traceRawWire k M) x y).mpr (.base h)

/-- Two-step feedback path criterion for `(trace k M).wire x = y`. -/
theorem trace_eq_step {α : Type u} {m n k : ℕ} (M : Mol α (m + k) (n + k))
    {x : Fin m ⊕ NodeOutPort M.node} {l : Fin k} {y : Fin n ⊕ NodeInPort M.node}
    (h₁ : traceRawWire k M (.inl x) = .inr l) (h₂ : traceRawWire k M (.inr l) = .inl y) :
    (trace k M).wire x = y :=
  (traceEquiv_apply_eq_iff (traceRawWire k M) x y).mpr (.step h₁ (.base h₂))

/-- If `M.loops = 0` and every feedback input enters an internal node, `(trace k M).loops = 0`. -/
theorem trace_loops_zero_of_no_exit {α : Type u} {m n k : ℕ}
    (M : Mol α (m + k) (n + k)) (hm : M.loops = 0)
    (hw : ∀ l : Fin k, ∃ q, M.wire (.inl (finSumFinEquiv (.inr l))) = .inr q) :
    (trace k M).loops = 0 := by
  have hz := traceLoops_eq_zero_of_exit (traceRawWire k M) fun l ↦ by
    rcases hw l with ⟨q, hq⟩; refine ⟨.inr q, ?_⟩
    change tracePortEquiv n k (M.wire (.inl (finSumFinEquiv (.inr l)))) = _; rw [hq]; rfl
  change M.loops + traceLoops (traceRawWire k M) = 0; rw [hm, hz]

private lemma tracePort_finAddComm_inl {A : Type*} (n p : ℕ) (l : Fin n) :
    tracePortEquiv (A := A) p n (.inl (finAddCommEquiv n p (finSumFinEquiv (.inl l)))) =
      .inr l := by
  rw [finAddCommEquiv_inl, tracePortEquiv_inl_inr]

private lemma tracePort_finAddComm_inr {A : Type*} (n p : ℕ) (o : Fin p) :
    tracePortEquiv (A := A) p n (.inl (finAddCommEquiv n p (finSumFinEquiv (.inr o)))) =
      .inl (.inl o) := by
  rw [finAddCommEquiv_inr, tracePortEquiv_inl_inl]

/-- Sequential composition introduces no new pure loops: `(comp A B).loops = A.loops + B.loops`. -/
theorem comp_loops_eq {α : Type u} {m n p : ℕ} (A : Mol α m n) (B : Mol α n p) :
    (comp A B).loops = A.loops + B.loops := by
  have hz := traceLoops_eq_zero_of_exit (traceRawWire n (relabelMol (Equiv.refl _)
      (finAddCommEquiv n p) (tensor A B))) fun l ↦ by
    change ∃ t, tracePortEquiv p n (((finAddCommEquiv n p).sumCongr (Equiv.refl _))
      ((tensor A B).wire (.inl (finSumFinEquiv (.inr l))))) = .inl t
    rw [tensor_wire_inl_inr]; cases B.wire (.inl l) with
    | inl o => exact ⟨.inl o, tracePort_finAddComm_inr n p o⟩
    | inr q => exact ⟨.inr (tensorInEquiv A B (.inr q)), rfl⟩
  change A.loops + B.loops + traceLoops _ = A.loops + B.loops; rw [hz, Nat.add_zero]

/-- Wire equation for external inputs and left-node outputs of `comp A B`. -/
theorem comp_wire_left {α : Type u} {m n p : ℕ} (A : Mol α m n) (B : Mol α n p)
    (x : Fin m ⊕ NodeOutPort A.node) :
    (comp A B).wire (x.map id (fun pA ↦ tensorOutEquiv A B (.inl pA))) = match A.wire x with
      | .inl l => match B.wire (.inl l) with
        | .inl o => .inl o | .inr qB => .inr (tensorInEquiv A B (.inr qB))
      | .inr qA => .inr (tensorInEquiv A B (.inl qA)) := by
  let N := relabelMol (Equiv.refl (Fin (m + n))) (finAddCommEquiv n p) (tensor A B)
  have hs1 : traceRawWire n N (.inl (x.map id (fun pA ↦ tensorOutEquiv A B (.inl pA)))) =
      match A.wire x with
      | .inl l => .inr l | .inr qA => .inl (.inr (tensorInEquiv A B (.inl qA))) := by
    rcases x with i | pA
    · change tracePortEquiv p n (((finAddCommEquiv n p).sumCongr (Equiv.refl _))
        ((tensor A B).wire (.inl (finSumFinEquiv (.inl i))))) = _
      rw [tensor_wire_inl_inl]
      cases A.wire (.inl i) with
      | inl l => exact tracePort_finAddComm_inl n p l | inr _ => rfl
    · change tracePortEquiv p n (((finAddCommEquiv n p).sumCongr (Equiv.refl _))
        ((tensor A B).wire (.inr (tensorOutEquiv A B (.inl pA))))) = _
      rw [tensor_wire_inr_inl]
      cases A.wire (.inr pA) with
      | inl l => exact tracePort_finAddComm_inl n p l | inr _ => rfl
  rcases hA : A.wire x with l | qA <;> rw [hA] at hs1
  · refine trace_eq_step N hs1 ?_
    change tracePortEquiv p n (((finAddCommEquiv n p).sumCongr (Equiv.refl _))
      ((tensor A B).wire (.inl (finSumFinEquiv (.inr l))))) = _
    rw [tensor_wire_inl_inr]; dsimp only
    cases B.wire (.inl l) with | inl o => exact tracePort_finAddComm_inr n p o | inr _ => rfl
  · exact trace_eq_inl N hs1

/-- Specialization of `comp_wire_left` to external inputs `.inl i`. -/
theorem comp_wire_inl {α : Type u} {m n p : ℕ} (A : Mol α m n) (B : Mol α n p) (i : Fin m) :
    (comp A B).wire (.inl i) = match A.wire (.inl i) with
      | .inl l => match B.wire (.inl l) with
        | .inl o => .inl o | .inr qB => .inr (tensorInEquiv A B (.inr qB))
      | .inr qA => .inr (tensorInEquiv A B (.inl qA)) := comp_wire_left A B (.inl i)

/-- Wire equation for right-node outputs of `comp A B`. -/
theorem comp_wire_right {α : Type u} {m n p : ℕ} (A : Mol α m n) (B : Mol α n p)
    (pB : NodeOutPort B.node) :
    (comp A B).wire (.inr (tensorOutEquiv A B (.inr pB))) = match B.wire (.inr pB) with
      | .inl o => .inl o | .inr qB => .inr (tensorInEquiv A B (.inr qB)) := by
  refine trace_eq_inl _ ?_
  change tracePortEquiv p n (((finAddCommEquiv n p).sumCongr (Equiv.refl _))
    ((tensor A B).wire (.inr (tensorOutEquiv A B (.inr pB))))) = _
  rw [tensor_wire_inr_inr]
  cases B.wire (.inr pB) with | inl o => exact tracePort_finAddComm_inr n p o | inr _ => rfl

end TraceAndCompWires

section TracedMonoidalLaws

private lemma comp_tensor_id_right {α : Type u} {a n k₁ k₂ : ℕ}
    (M : Mol α a (k₁ + n)) (P : Mol α k₁ k₂) :
    MolIso (comp M (tensor P (idMol n)))
      (trace k₁ (relabelMol (Equiv.refl (Fin (a + k₁)))
        ((finAddAssocEquiv k₁ n k₂).trans
          ((relabelRight k₁ (finAddCommEquiv n k₂)).trans (finAddCommEquiv k₁ (k₂ + n))))
        (tensor M P))) := by
  let B := tensor P (idMol (α := α) n)
  let eOut : Fin ((k₁ + n) + k₂) ≃ Fin ((k₂ + n) + k₁) := (finAddAssocEquiv k₁ n k₂).trans
    ((relabelRight k₁ (finAddCommEquiv n k₂)).trans (finAddCommEquiv k₁ (k₂ + n)))
  let R := relabelMol (Equiv.refl (Fin (a + k₁))) eOut (tensor M P)
  have heInl (l) : eOut (finSumFinEquiv (.inl (finSumFinEquiv (.inl l)))) =
      finSumFinEquiv (.inr l) := by
    simp only [eOut, Equiv.trans_apply]
    rw [finAddAssocEquiv_inl_inl, relabelRight_inl, finAddCommEquiv_inl]
  have heMid (o) : eOut (finSumFinEquiv (.inl (finSumFinEquiv (.inr o)))) =
      finSumFinEquiv (.inl (finSumFinEquiv (.inr o))) := by
    simp only [eOut, Equiv.trans_apply]
    rw [finAddAssocEquiv_inl_inr, relabelRight_inr, finAddCommEquiv_inl, finAddCommEquiv_inr]
  have heInr (oP) : eOut (finSumFinEquiv (.inr oP)) =
      finSumFinEquiv (.inl (finSumFinEquiv (.inl oP))) := by
    simp only [eOut, Equiv.trans_apply]
    rw [finAddAssocEquiv_inr, relabelRight_inr, finAddCommEquiv_inr, finAddCommEquiv_inr]
  let σ : Fin (comp M B).numNodes ≃ Fin (trace k₁ R).numNodes := finCastEquiv rfl
  have hnode v : (trace k₁ R).node (σ v) = (comp M B).node v := by
    obtain ⟨v₁ | v₂₀, rfl⟩ := finSumFinEquiv.surjective v
    · exact (tensorNode_inl M P v₁).trans (tensorNode_inl M _ v₁).symm
    · obtain ⟨v₂ | v₀, rfl⟩ := finSumFinEquiv.surjective v₂₀
      · exact (tensorNode_inr M P v₂).trans
          ((tensorNode_inr M _ _).trans (tensorNode_inl P _ v₂)).symm
      · exact Fin.elim0 v₀
  have hwP_in (l : Fin k₁) : traceRawWire k₁ R (.inr l) = match P.wire (.inl l) with
      | .inl oP => .inl (.inl (finSumFinEquiv (.inl oP)))
      | .inr qP => .inl (.inr (tensorInEquiv M P (.inr qP))) := by
    change tracePortEquiv (k₂ + n) k₁ ((eOut.sumCongr (Equiv.refl _))
      ((tensor M P).wire (.inl (finSumFinEquiv (.inr l))))) = _
    rw [tensor_wire_inl_inr]; cases P.wire (.inl l) with
    | inl oP =>
      change tracePortEquiv (k₂ + n) k₁ (.inl (eOut (finSumFinEquiv (.inr oP)))) = _
      rw [heInr, tracePortEquiv_inl_inl]; rfl
    | inr _ => rfl
  have hloops : (comp M B).loops = (trace k₁ R).loops := by
    rw [comp_loops_eq]; have hz := traceLoops_eq_zero_of_exit (traceRawWire k₁ R) fun l ↦ by
      have h := hwP_in l; cases hp : P.wire (.inl l) <;> rw [hp] at h <;> exact ⟨_, h⟩
    change M.loops + (P.loops + 0) = M.loops + P.loops + traceLoops _; rw [hz]; omega
  refine ⟨hloops, σ, hnode, fun x ↦ ?_⟩
  have hleft (xM : Fin a ⊕ NodeOutPort M.node) :
      ((Equiv.refl (Fin (k₂ + n))).sumCongr (nodeInEquiv σ hnode))
        ((comp M B).wire (xM.map id (fun pM ↦ tensorOutEquiv M B (.inl pM)))) =
        (trace k₁ R).wire (xM.map id (fun pM ↦ tensorOutEquiv M P (.inl pM))) := by
    have hraw : traceRawWire k₁ R (.inl (xM.map id (fun pM ↦ tensorOutEquiv M P (.inl pM)))) =
        match M.wire xM with
        | .inl o => tracePortEquiv (k₂ + n) k₁ (.inl (eOut (finSumFinEquiv (.inl o))))
        | .inr qM => .inl (.inr (tensorInEquiv M P (.inl qM))) := by
      rcases xM with i | pM
      · change tracePortEquiv (k₂ + n) k₁ ((eOut.sumCongr (Equiv.refl _))
          ((tensor M P).wire (.inl (finSumFinEquiv (.inl i))))) = _
        rw [tensor_wire_inl_inl]; cases M.wire (.inl i) <;> rfl
      · change tracePortEquiv (k₂ + n) k₁ ((eOut.sumCongr (Equiv.refl _))
          ((tensor M P).wire (.inr (tensorOutEquiv M P (.inl pM))))) = _
        rw [tensor_wire_inr_inl]; cases M.wire (.inr pM) <;> rfl
    rw [comp_wire_left M B xM]; rcases hMw : M.wire xM with idx | qM <;> rw [hMw] at hraw <;>
      dsimp only at hraw
    · obtain ⟨l | o, rfl⟩ := finSumFinEquiv.surjective idx
      · rw [heInl, tracePortEquiv_inl_inr] at hraw; have hs2 := hwP_in l
        rcases hPw : P.wire (.inl l) with oP | qP <;> rw [hPw] at hs2 <;>
          dsimp only [B] <;> rw [tensor_wire_inl_inl, hPw]
        · exact (trace_eq_step R hraw hs2).symm
        · exact (congrArg Sum.inr (sigma_fin_ext rfl rfl)).trans (trace_eq_step R hraw hs2).symm
      · rw [heMid, tracePortEquiv_inl_inl] at hraw; dsimp only [B]; rw [tensor_wire_inl_inr]
        exact (trace_eq_inl R hraw).symm
    · exact (congrArg Sum.inr (sigma_fin_ext rfl rfl)).trans (trace_eq_inl R hraw).symm
  rcases x with i | p₀
  · exact hleft (.inl i)
  · obtain ⟨pM | pP₀, rfl⟩ := (tensorOutEquiv M B).surjective p₀
    · change _ = (trace k₁ R).wire (.inr (nodeOutEquiv σ hnode _))
      rw [show nodeOutEquiv σ hnode (tensorOutEquiv M B (.inl pM)) =
        (tensorOutEquiv M P (.inl pM) : NodeOutPort R.node) from sigma_fin_ext rfl rfl]
      exact hleft (.inr pM)
    · obtain ⟨pP | p0, rfl⟩ := (tensorOutEquiv P (idMol n)).surjective pP₀
      · have hcw := comp_wire_right M (tensor P (idMol (α := α) n))
          (tensorOutEquiv P (idMol n) (.inl pP))
        let pR : NodeOutPort R.node := tensorOutEquiv M P (.inr pP)
        have hraw_out (oP : Fin k₂) (hoP : P.wire (.inr pP) = .inl oP) :
            traceRawWire k₁ R (.inl (.inr pR)) = .inl (.inl (finSumFinEquiv (.inl oP))) := by
          change tracePortEquiv (k₂ + n) k₁ ((eOut.sumCongr (Equiv.refl _))
            ((tensor M P).wire (.inr (tensorOutEquiv M P (.inr pP))))) = _
          rw [tensor_wire_inr_inr, hoP]
          change tracePortEquiv (k₂ + n) k₁ (.inl (eOut (finSumFinEquiv (.inr oP)))) = _
          rw [heInr, tracePortEquiv_inl_inl]; rfl
        have hraw_in (qP : NodeInPort P.node) (hqP : P.wire (.inr pP) = .inr qP) :
            traceRawWire k₁ R (.inl (.inr pR)) = .inl (.inr (tensorInEquiv M P (.inr qP))) := by
          change tracePortEquiv (k₂ + n) k₁ ((eOut.sumCongr (Equiv.refl _))
            ((tensor M P).wire (.inr (tensorOutEquiv M P (.inr pP))))) = _
          rw [tensor_wire_inr_inr, hqP]; rfl
        change _ = (trace k₁ R).wire (.inr (nodeOutEquiv σ hnode _))
        rw [show nodeOutEquiv σ hnode (tensorOutEquiv M B (.inr (tensorOutEquiv P (idMol n)
          (.inl pP)))) = pR from sigma_fin_ext rfl rfl]
        refine Eq.trans (congrArg ((Equiv.refl (Fin (k₂ + n))).sumCongr (nodeInEquiv σ hnode))
          hcw) ?_
        rw [tensor_wire_inr_inl]
        rcases hPw : P.wire (.inr pP) with oP | qP
        · exact (trace_eq_inl R (hraw_out oP hPw)).symm
        · exact (congrArg Sum.inr (sigma_fin_ext rfl rfl)).trans
            (trace_eq_inl R (hraw_in qP hPw)).symm
      · exact Fin.elim0 p0.1

/-- Composing `M : Mol α a (n + k₁)` with `tensor (idMol n) P` equals tracing `k₁` wires directly
between `M` and `P` (eliminating `idMol n`). -/
theorem comp_tensor_id_left {α : Type u} {a n k₁ k₂ : ℕ}
    (M : Mol α a (n + k₁)) (P : Mol α k₁ k₂) :
    MolIso (comp M (tensor (idMol n) P))
      (trace k₁ (relabelMol (Equiv.refl (Fin (a + k₁))) (pullRightFeedbackEquiv n k₂ k₁)
        (tensor M P))) := by
  let M' := relabelMol (Equiv.refl (Fin a)) (finAddCommEquiv n k₁) M
  have h1 : MolIso (comp M (tensor (idMol n) P))
      (relabelMol (Equiv.refl (Fin a)) (finAddCommEquiv k₂ n) (comp M' (tensor P (idMol n)))) := by
    refine (comp_congr (MolIso.refl M) (tensor_id_comm n P)).trans ?_
    have hm := comp_relabel_mid (finAddCommEquiv k₁ n) M'
      (relabelMol (Equiv.refl (Fin (k₁ + n))) (finAddCommEquiv k₂ n) (tensor P (idMol n)))
    rw [show relabelMol (Equiv.refl (Fin a)) (finAddCommEquiv k₁ n) M' = M by
      dsimp only [M']; rw [relabelMol_relabelMol_eq, ← finAddCommEquiv_symm n k₁,
        Equiv.self_trans_symm, Equiv.refl_trans, relabelMol_refl_eq],
      relabelMol_relabelMol_eq, Equiv.refl_trans, Equiv.trans_refl] at hm
    exact hm.trans (comp_relabel_right M' (finAddCommEquiv k₂ n) (tensor P (idMol n)))
  have h2 := (relabelMol_congr (Equiv.refl (Fin a)) (finAddCommEquiv k₂ n)
    (comp_tensor_id_right M' P)).trans (trace_relabel_ext (Equiv.refl _)
      (finAddCommEquiv k₂ n) k₁ _).symm
  have heOut : (relabelLeft k₂ (finAddCommEquiv n k₁)).trans (((finAddAssocEquiv k₁ n k₂).trans
      ((relabelRight k₁ (finAddCommEquiv n k₂)).trans (finAddCommEquiv k₁ (k₂ + n)))).trans
      (relabelLeft k₁ (finAddCommEquiv k₂ n))) = pullRightFeedbackEquiv n k₂ k₁ := by
    ext x; simp only [Equiv.trans_apply, relabelLeft_val, finAddAssocEquiv_val, relabelRight_val,
      finAddCommEquiv_val, pullRightFeedbackEquiv_val]; split_ifs <;> omega
  refine h1.trans (h2.trans ?_)
  dsimp only [M']; rw [tensor_relabel_left, relabelMol_relabelMol_eq, relabelMol_relabelMol_eq,
    relabelLeft_refl, Equiv.refl_trans, Equiv.trans_refl, heOut]; exact MolIso.refl _

private lemma tensor_id_comp_right {α : Type u} {m k₁ k₂ b : ℕ}
    (P : Mol α k₁ k₂) (M : Mol α (k₂ + m) b) :
    MolIso (comp (tensor P (idMol m)) M)
      (trace k₂ (relabelMol
        ((relabelRight k₁ (finAddCommEquiv k₂ m)).trans (finAddAssocEquiv k₁ m k₂).symm)
        (finAddCommEquiv k₂ b) (tensor P M))) := by
  let T := tensor P (idMol (α := α) m)
  let eInR : Fin (k₁ + (k₂ + m)) ≃ Fin ((k₁ + m) + k₂) :=
    (relabelRight k₁ (finAddCommEquiv k₂ m)).trans (finAddAssocEquiv k₁ m k₂).symm
  let R := relabelMol eInR (finAddCommEquiv k₂ b) (tensor P M)
  have heInl (j) : eInR.symm (finSumFinEquiv (.inl (finSumFinEquiv (.inl j)))) =
      finSumFinEquiv (.inl j) := (Equiv.symm_apply_eq eInR).mpr <| by
    simp only [eInR, Equiv.trans_apply]
    rw [relabelRight_inl, ← finAddAssocEquiv_inl_inl k₁ m k₂ j, Equiv.symm_apply_apply]
  have heMid (i) : eInR.symm (finSumFinEquiv (.inl (finSumFinEquiv (.inr i)))) =
      finSumFinEquiv (.inr (finSumFinEquiv (.inr i))) := (Equiv.symm_apply_eq eInR).mpr <| by
    simp only [eInR, Equiv.trans_apply]
    rw [relabelRight_inr, finAddCommEquiv_inr, ← finAddAssocEquiv_inl_inr k₁ m k₂ i,
      Equiv.symm_apply_apply]
  have heInr (l) : eInR.symm (finSumFinEquiv (.inr l)) =
      finSumFinEquiv (.inr (finSumFinEquiv (.inl l))) := (Equiv.symm_apply_eq eInR).mpr <| by
    simp only [eInR, Equiv.trans_apply]
    rw [relabelRight_inr, finAddCommEquiv_inl, ← finAddAssocEquiv_inr k₁ m k₂ l,
      Equiv.symm_apply_apply]
  let σ : Fin (comp T M).numNodes ≃ Fin (trace k₂ R).numNodes := finCastEquiv rfl
  have hnode v : (trace k₂ R).node (σ v) = (comp T M).node v := by
    obtain ⟨v₁₀ | v₂, rfl⟩ := finSumFinEquiv.surjective v
    · obtain ⟨v₁ | v₀, rfl⟩ := finSumFinEquiv.surjective v₁₀
      · exact (tensorNode_inl P M v₁).trans
          ((tensorNode_inl _ M _).trans (tensorNode_inl P _ v₁)).symm
      · exact Fin.elim0 v₀
    · exact (tensorNode_inr P M v₂).trans (tensorNode_inr _ M v₂).symm
  have hwM_in (l : Fin k₂) : traceRawWire k₂ R (.inr l) =
      match M.wire (.inl (finSumFinEquiv (.inl l))) with
      | .inl oM => .inl (.inl oM) | .inr qM => .inl (.inr (tensorInEquiv P M (.inr qM))) := by
    change tracePortEquiv b k₂ (((finAddCommEquiv k₂ b).sumCongr (Equiv.refl _))
      ((tensor P M).wire (.inl (eInR.symm (finSumFinEquiv (.inr l)))))) = _
    rw [heInr l, tensor_wire_inl_inr]; cases M.wire (.inl (finSumFinEquiv (.inl l))) with
    | inl oM => exact tracePort_finAddComm_inr k₂ b oM | inr _ => rfl
  have hloops : (comp T M).loops = (trace k₂ R).loops := by
    rw [comp_loops_eq]; have hz := traceLoops_eq_zero_of_exit (traceRawWire k₂ R) fun l ↦ by
      have h := hwM_in l; cases hm : M.wire (.inl (finSumFinEquiv (.inl l))) <;>
        rw [hm] at h <;> exact ⟨_, h⟩
    change (P.loops + 0) + M.loops = P.loops + M.loops + traceLoops _; rw [hz]; omega
  refine ⟨hloops, σ, hnode, fun x ↦ ?_⟩
  have hP (srcT : Fin (k₁ + m) ⊕ NodeOutPort T.node) (srcR : Fin (k₁ + m) ⊕ NodeOutPort R.node)
      (t : Fin k₂ ⊕ NodeInPort P.node)
      (hT : T.wire srcT = Sum.elim (fun l ↦ .inl (finSumFinEquiv (.inl l)))
        (fun qP ↦ .inr (tensorInEquiv P (idMol m) (.inl qP))) t)
      (hR : traceRawWire k₂ R (.inl srcR) = Sum.elim (fun l ↦ .inr l)
        (fun qP ↦ .inl (.inr (tensorInEquiv P M (.inl qP)))) t) :
      ((Equiv.refl (Fin b)).sumCongr (nodeInEquiv σ hnode)) ((comp T M).wire
        (srcT.map id (fun pT ↦ tensorOutEquiv T M (.inl pT)))) = (trace k₂ R).wire srcR := by
    rw [comp_wire_left T M srcT, hT]; rcases t with l | qP <;> dsimp only [Sum.elim]
    · have hs2 := hwM_in l; rcases hMw : M.wire (.inl (finSumFinEquiv (.inl l))) with oM | qM <;>
        rw [hMw] at hs2
      · exact (trace_eq_step R hR hs2).symm
      · exact (congrArg Sum.inr (sigma_fin_ext rfl rfl)).trans (trace_eq_step R hR hs2).symm
    · exact (congrArg Sum.inr (sigma_fin_ext rfl rfl)).trans (trace_eq_inl R hR).symm
  have hM (srcC : Fin (k₁ + m) ⊕ NodeOutPort (comp T M).node)
      (srcR : Fin (k₁ + m) ⊕ NodeOutPort R.node) (t : Fin b ⊕ NodeInPort M.node)
      (hC : (comp T M).wire srcC = Sum.elim Sum.inl
        (fun qM ↦ .inr (tensorInEquiv T M (.inr qM))) t)
      (hR : traceRawWire k₂ R (.inl srcR) = Sum.elim (fun oM ↦ .inl (.inl oM))
        (fun qM ↦ .inl (.inr (tensorInEquiv P M (.inr qM)))) t) :
      ((Equiv.refl (Fin b)).sumCongr (nodeInEquiv σ hnode)) ((comp T M).wire srcC) =
        (trace k₂ R).wire srcR := by
    rw [hC]; rcases t with oM | qM <;> dsimp only [Sum.elim]
    · exact (trace_eq_inl R hR).symm
    · exact (congrArg Sum.inr (sigma_fin_ext rfl rfl)).trans (trace_eq_inl R hR).symm
  rcases x with idx | p₀
  · obtain ⟨j | i, rfl⟩ := finSumFinEquiv.surjective idx
    · refine hP (.inl (finSumFinEquiv (.inl j))) (.inl (finSumFinEquiv (.inl j))) (P.wire (.inl j))
        (by dsimp only [T]; rw [tensor_wire_inl_inl]; cases P.wire (.inl j) <;> rfl) ?_
      change tracePortEquiv b k₂ (((finAddCommEquiv k₂ b).sumCongr (Equiv.refl _))
        ((tensor P M).wire (.inl (eInR.symm (finSumFinEquiv (.inl (finSumFinEquiv (.inl j)))))))) =
        _
      rw [heInl j, tensor_wire_inl_inl]
      cases P.wire (.inl j) with | inl l => exact tracePort_finAddComm_inl k₂ b l | inr _ => rfl
    · refine hM _ (.inl (finSumFinEquiv (.inr i))) (M.wire (.inl (finSumFinEquiv (.inr i))))
        (by rw [comp_wire_inl T M (finSumFinEquiv (.inr i))]; dsimp only [T]
            rw [tensor_wire_inl_inr, show (idMol (α := α) m).wire (.inl i) = .inl i from rfl]
            dsimp only
            cases M.wire (.inl (finSumFinEquiv (.inr i))) <;> rfl) ?_
      change tracePortEquiv b k₂ (((finAddCommEquiv k₂ b).sumCongr (Equiv.refl _))
        ((tensor P M).wire (.inl (eInR.symm (finSumFinEquiv (.inl (finSumFinEquiv (.inr i)))))))) =
        _
      rw [heMid i, tensor_wire_inl_inr]
      cases M.wire (.inl (finSumFinEquiv (.inr i))) with
      | inl o => exact tracePort_finAddComm_inr k₂ b o | inr _ => rfl
  · obtain ⟨pP₀ | pM, rfl⟩ := (tensorOutEquiv T M).surjective p₀
    · obtain ⟨pP | p0, rfl⟩ := (tensorOutEquiv P (idMol m)).surjective pP₀
      · change _ = (trace k₂ R).wire (.inr (nodeOutEquiv σ hnode _))
        rw [show nodeOutEquiv σ hnode (tensorOutEquiv T M (.inl (tensorOutEquiv P (idMol m)
          (.inl pP)))) = (tensorOutEquiv P M (.inl pP) : NodeOutPort R.node) from
          sigma_fin_ext rfl rfl]
        refine hP (.inr (tensorOutEquiv P (idMol m) (.inl pP)))
          (.inr (tensorOutEquiv P M (.inl pP))) (P.wire (.inr pP))
          (by dsimp only [T]; rw [tensor_wire_inr_inl]; cases P.wire (.inr pP) <;> rfl) ?_
        change tracePortEquiv b k₂ (((finAddCommEquiv k₂ b).sumCongr (Equiv.refl _))
          ((tensor P M).wire (.inr (tensorOutEquiv P M (.inl pP))))) = _
        rw [tensor_wire_inr_inl]
        cases P.wire (.inr pP) with | inl l => exact tracePort_finAddComm_inl k₂ b l | inr _ => rfl
      · exact Fin.elim0 p0.1
    · change _ = (trace k₂ R).wire (.inr (nodeOutEquiv σ hnode _))
      rw [show nodeOutEquiv σ hnode (tensorOutEquiv T M (.inr pM)) =
        (tensorOutEquiv P M (.inr pM) : NodeOutPort R.node) from sigma_fin_ext rfl rfl]
      refine hM _ (.inr (tensorOutEquiv P M (.inr pM))) (M.wire (.inr pM))
        (by rw [comp_wire_right T M pM]; cases M.wire (.inr pM) <;> rfl) ?_
      change tracePortEquiv b k₂ (((finAddCommEquiv k₂ b).sumCongr (Equiv.refl _))
        ((tensor P M).wire (.inr (tensorOutEquiv P M (.inr pM))))) = _
      rw [tensor_wire_inr_inr]
      cases M.wire (.inr pM) with | inl o => exact tracePort_finAddComm_inr k₂ b o | inr _ => rfl

/-- Composing `tensor (idMol m) P` with `M : Mol α (m + k₂) b` equals tracing `k₂` wires directly
from `P` into `M` (eliminating `idMol m`). -/
theorem tensor_id_comp_left {α : Type u} {m k₁ k₂ b : ℕ}
    (P : Mol α k₁ k₂) (M : Mol α (m + k₂) b) :
    MolIso (comp (tensor (idMol m) P) M)
      (trace k₂ (relabelMol
        ((finAddAssocEquiv k₁ m k₂).symm.trans (relabelLeft k₂ (finAddCommEquiv k₁ m)))
        (finAddCommEquiv k₂ b) (tensor P M))) := by
  let M' := relabelMol (finAddCommEquiv m k₂) (Equiv.refl (Fin b)) M
  have h1 : MolIso (comp (tensor (idMol m) P) M)
      (relabelMol (finAddCommEquiv k₁ m) (Equiv.refl (Fin b)) (comp (tensor P (idMol m)) M')) := by
    refine (comp_congr (tensor_id_comm m P) (MolIso.refl M)).trans ?_
    have hm := comp_relabel_mid (finAddCommEquiv k₂ m)
      (relabelMol (finAddCommEquiv k₁ m) (Equiv.refl (Fin (k₂ + m))) (tensor P (idMol m))) M'
    rw [show relabelMol (finAddCommEquiv k₂ m) (Equiv.refl (Fin b)) M' = M by
      dsimp only [M']; rw [relabelMol_relabelMol_eq, ← finAddCommEquiv_symm m k₂,
        Equiv.self_trans_symm, Equiv.refl_trans, relabelMol_refl_eq],
      relabelMol_relabelMol_eq, Equiv.trans_refl, Equiv.refl_trans] at hm
    exact hm.trans (comp_relabel_left (finAddCommEquiv k₁ m) (tensor P (idMol m)) M')
  have h2 := (relabelMol_congr (finAddCommEquiv k₁ m) (Equiv.refl (Fin b))
    (tensor_id_comp_right P M')).trans (trace_relabel_ext (finAddCommEquiv k₁ m)
      (Equiv.refl (Fin b)) k₂ _).symm
  have heIn : (relabelRight k₁ (finAddCommEquiv m k₂)).trans (((relabelRight k₁
      (finAddCommEquiv k₂ m)).trans (finAddAssocEquiv k₁ m k₂).symm).trans
      (relabelLeft k₂ (finAddCommEquiv k₁ m))) =
      (finAddAssocEquiv k₁ m k₂).symm.trans (relabelLeft k₂ (finAddCommEquiv k₁ m)) := by
    ext x; simp only [Equiv.trans_apply, relabelRight_val, finAddCommEquiv_val,
      finAddAssocEquiv_symm_val, relabelLeft_val]; split_ifs <;> omega
  refine h1.trans (h2.trans ?_)
  dsimp only [M']; rw [tensor_relabel_right, relabelMol_relabelMol_eq, relabelMol_relabelMol_eq,
    relabelRight_refl, relabelLeft_refl, Equiv.refl_trans, Equiv.trans_refl, heIn]
  exact MolIso.refl _

/-- Dinaturality of feedback wire tracing across `tensor (idMol _) P`. -/
theorem trace_dinatural {α : Type u} {m n k₁ k₂ : ℕ}
    (M : Mol α (m + k₂) (n + k₁)) (P : Mol α k₁ k₂) :
    MolIso (trace k₂ (comp M (tensor (idMol n) P)))
      (trace k₁ (comp (tensor (idMol m) P) M)) := by
  have hlhs := (trace_congr k₂ (comp_tensor_id_left M P)).trans (trace_add _)
  have hrhs0 := (trace_congr k₁ (tensor_id_comp_left P M)).trans
    ((trace_comm _).trans (trace_add _))
  rw [relabelMol_relabelMol_eq, relabelMol_relabelMol_eq] at hrhs0
  have hrhs := hrhs0.trans (trace_congr (k₂ + k₁) (relabelMol_congr _ _ (tensor_comm M P).symm))
  rw [relabelMol_relabelMol_eq] at hlhs hrhs
  have heIn : (Equiv.refl (Fin ((m + k₂) + k₁))).trans (finAddAssocEquiv m k₂ k₁) =
      (finAddCommEquiv (m + k₂) k₁).trans ((((finAddAssocEquiv k₁ m k₂).symm.trans
        (relabelLeft k₂ (finAddCommEquiv k₁ m))).trans (swapFeedbackEquiv m k₁ k₂)).trans
        (finAddAssocEquiv m k₂ k₁)) := by
    ext x; simp only [Equiv.trans_apply, Equiv.refl_apply, finAddAssocEquiv_val,
      finAddAssocEquiv_symm_val, finAddCommEquiv_val, relabelLeft_val, swapFeedbackEquiv_val]
    split_ifs <;> omega
  have heOut : (pullRightFeedbackEquiv n k₂ k₁).trans (finAddAssocEquiv n k₂ k₁) =
      (finAddCommEquiv (n + k₁) k₂).trans (((finAddCommEquiv k₂ (n + k₁)).trans
        (swapFeedbackEquiv n k₁ k₂)).trans (finAddAssocEquiv n k₂ k₁)) := by
    ext x; simp only [Equiv.trans_apply]
    rw [show finAddCommEquiv k₂ (n + k₁) (finAddCommEquiv (n + k₁) k₂ x) = x by
      rw [← finAddCommEquiv_symm (n + k₁) k₂, Equiv.symm_apply_apply]]; rfl
  rw [heIn, heOut] at hlhs; exact hlhs.trans hrhs.symm

/-- Specialization of `trace_dinatural` at `k₁ = 0, k₂ = 1`: tracing `A : Mol α 0 1` fed back into
an input wire of `M : Mol α (m + 1) n` equals plugging `A` directly into `M`. -/
theorem trace_plug_zero {α : Type u} {m n : ℕ} (M : Mol α (m + 1) n) (A : Mol α 0 1) :
    MolIso (trace 1 (comp M (tensor (idMol n) A))) (comp (tensor (idMol m) A) M) :=
  (trace_dinatural M A).trans (trace_zero _)

/-- Left composition with `trace k M` slides `B` inside the trace via `tensor B (idMol k)`. -/
theorem trace_comp_left {α : Type u} {m n p k : ℕ}
    (M : Mol α (m + k) (n + k)) (B : Mol α n p) :
    MolIso (comp (trace k M) B) (trace k (comp M (tensor B (idMol k)))) := by
  have hlhs := ((trace_congr n (relabelMol_congr _ _ (trace_tensor_right M B).symm)).trans
    (trace_congr n (trace_relabel_ext (Equiv.refl (Fin (m + n)))
      (finAddCommEquiv n p) k _).symm)).trans (trace_comm _)
  have heIn : (pullRightFeedbackEquiv m n k).trans
        ((relabelLeft k (Equiv.refl (Fin (m + n)))).trans (swapFeedbackEquiv m n k)) =
      Equiv.refl (Fin ((m + k) + n)) := by
    rw [relabelLeft_refl]; ext y; simp only [Equiv.trans_apply, Equiv.refl_apply,
      pullRightFeedbackEquiv_val, swapFeedbackEquiv_val]; split_ifs <;> omega
  have heOut : (pullRightFeedbackEquiv n p k).trans
        ((relabelLeft k (finAddCommEquiv n p)).trans (swapFeedbackEquiv p n k)) =
      (finAddAssocEquiv n k p).trans ((relabelRight n (finAddCommEquiv k p)).trans
        (finAddCommEquiv n (p + k))) := by
    ext y; simp only [Equiv.trans_apply, pullRightFeedbackEquiv_val, relabelLeft_val,
      swapFeedbackEquiv_val, finAddAssocEquiv_val, relabelRight_val, finAddCommEquiv_val]
    split_ifs <;> omega
  refine hlhs.trans (MolIso.trans ?_ (trace_congr k (comp_tensor_id_right M B)).symm)
  rw [relabelMol_relabelMol_eq, relabelMol_relabelMol_eq, heIn, heOut]; exact MolIso.refl _

/-- Right composition with `trace k M` slides `A` inside the trace via `tensor A (idMol k)`. -/
theorem trace_comp_right {α : Type u} {m n p k : ℕ}
    (A : Mol α m n) (M : Mol α (n + k) (p + k)) :
    MolIso (comp A (trace k M)) (trace k (comp (tensor A (idMol k)) M)) := by
  have hlhs := ((trace_congr n (relabelMol_congr _ _ (trace_tensor_left A M).symm)).trans
    (trace_congr n (trace_relabel_ext (Equiv.refl (Fin (m + n)))
      (finAddCommEquiv n p) k _).symm)).trans (trace_comm _)
  have heIn : (finAddAssocEquiv m n k).symm.trans
        ((relabelLeft k (Equiv.refl (Fin (m + n)))).trans (swapFeedbackEquiv m n k)) =
      (relabelRight m (finAddCommEquiv n k)).trans (finAddAssocEquiv m k n).symm := by
    rw [relabelLeft_refl]; ext y; simp only [Equiv.trans_apply, Equiv.refl_apply,
      finAddAssocEquiv_symm_val, swapFeedbackEquiv_val, relabelRight_val, finAddCommEquiv_val]
    split_ifs <;> omega
  have heOut : (finAddAssocEquiv n p k).symm.trans
        ((relabelLeft k (finAddCommEquiv n p)).trans (swapFeedbackEquiv p n k)) =
      finAddCommEquiv n (p + k) := by
    ext y; simp only [Equiv.trans_apply, finAddAssocEquiv_symm_val, relabelLeft_val,
      swapFeedbackEquiv_val, finAddCommEquiv_val]; split_ifs <;> omega
  refine hlhs.trans (MolIso.trans ?_ (trace_congr k (tensor_id_comp_right A M)).symm)
  rw [relabelMol_relabelMol_eq, relabelMol_relabelMol_eq, heIn, heOut]; exact MolIso.refl _

end TracedMonoidalLaws

end

end Papers.arxiv_1309_6914
