module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.PortNetComp

/-!
# Context Plugging and Root-Anchored Core Embeddings for Port-Graph Rewriting

This module constructs submolecule context splicing (`plug`) on Chemical Concrete Machine molecules
(Definition 2.2, `arXiv:1309.6914v1`), proving full structural closure under `MolIso`,
`relabelMol`, `tensor`, `trace`, `comp`, and nested `plug` (`plug_plug`), together with the
port-closed root-anchored core embedding predicate (`EmbedsCore`) and backward root-spine invariant
(`backRootPort`) used to prove non-collapse of directed CCM rewriting under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1309.6914».plug`, `Papers.«arxiv-1309.6914».plug_congr`,
  `Papers.«arxiv-1309.6914».plug_isPure`, `Papers.«arxiv-1309.6914».idCtx`,
  `Papers.«arxiv-1309.6914».plug_id`: context plugging and root-context identity law.
- `Papers.«arxiv-1309.6914».relabelMol_plug`, `Papers.«arxiv-1309.6914».tensor_plug_left`,
  `Papers.«arxiv-1309.6914».tensor_plug_right`, `Papers.«arxiv-1309.6914».trace_plug`,
  `Papers.«arxiv-1309.6914».comp_plug_left`, `Papers.«arxiv-1309.6914».comp_plug_right`,
  `Papers.«arxiv-1309.6914».plug_plug`: closure of context plugging under all spatial and wiring
  combinators.
- `Papers.«arxiv-1309.6914».EmbedsCore`, `Papers.«arxiv-1309.6914».embedsCore_refl`,
  `Papers.«arxiv-1309.6914».embedsCore_of_molIso`,
  `Papers.«arxiv-1309.6914».embedsCore_tensor_garb`, `Papers.«arxiv-1309.6914».backRootPort`,
  `Papers.«arxiv-1309.6914».embedsCore_backRootPort_eq`: port-closed `0 → 1` core embeddings and
  backward spine invariance.

## Source correspondence

- `concrete_machine.tex` (Definition 2.2, Theorem 4.2):
  local graph rewrites inside arbitrary molecular contexts modulo disconnected `0 → 0` `GARB`
  components (`arXiv:1309.6914v1`).
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section ContextPlugging

/-- Strict identity law for `relabelMol` by identity equivalences. -/
theorem relabelMol_refl_eq {α : Type u} {m n : ℕ} (M : Mol α m n) :
    relabelMol (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) M = M := by
  refine mol_eq_of_parts rfl (fun x ↦ ?_)
  rcases x with i | p
  · change ((Equiv.refl (Fin n)).sumCongr (Equiv.refl _)) (M.wire (.inl i)) = M.wire (.inl i)
    cases M.wire (.inl i) <;> rfl
  · change ((Equiv.refl (Fin n)).sumCongr (Equiv.refl _)) (M.wire (.inr p)) = M.wire (.inr p)
    cases M.wire (.inr p) <;> rfl

/-- Input boundary re-indexing for `plug`: sends `((m + b) + a)` to `(m + (a + b))` so the `a`
inputs of `X` align with the `a` cut outputs of `C` and the `b` cut inputs of `C` align with the
`b` outputs of `X`. -/
@[expose] def plugInEquiv (m a b : ℕ) : Fin ((m + b) + a) ≃ Fin (m + (a + b)) :=
  (finAddAssocEquiv m b a).trans (relabelRight m (finAddCommEquiv b a))

@[simp]
lemma plugInEquiv_val (m a b : ℕ) (x : Fin ((m + b) + a)) :
    (plugInEquiv m a b x).val =
      if x.val < m then x.val
      else if x.val < m + b then m + a + (x.val - m)
      else m + (x.val - m - b) := by
  simp only [plugInEquiv, Equiv.trans_apply, relabelRight_val, finAddAssocEquiv_val,
    finAddCommEquiv_val]
  split_ifs <;> omega

lemma plugInEquiv_inl_inl (m a b : ℕ) (i : Fin m) :
    plugInEquiv m a b (finSumFinEquiv (.inl (finSumFinEquiv (.inl i)))) =
      finSumFinEquiv (.inl i) := by
  simp only [plugInEquiv, Equiv.trans_apply, finAddAssocEquiv_inl_inl, relabelRight_inl]

lemma plugInEquiv_inl_inr (m a b : ℕ) (j : Fin b) :
    plugInEquiv m a b (finSumFinEquiv (.inl (finSumFinEquiv (.inr j)))) =
      finSumFinEquiv (.inr (finSumFinEquiv (.inr j))) := by
  simp only [plugInEquiv, Equiv.trans_apply, finAddAssocEquiv_inl_inr, relabelRight_inr,
    finAddCommEquiv_inl]

lemma plugInEquiv_inr (m a b : ℕ) (l : Fin a) :
    plugInEquiv m a b (finSumFinEquiv (.inr l)) =
      finSumFinEquiv (.inr (finSumFinEquiv (.inl l))) := by
  simp only [plugInEquiv, Equiv.trans_apply, finAddAssocEquiv_inr, relabelRight_inr,
    finAddCommEquiv_inr]

/-- Plugs a submolecule `X : Mol α a b` into an ambient context `C : Mol α (m + b) (n + a)`,
splicing `C`'s `a` cut outputs to `X`'s `a` inputs and `X`'s `b` outputs to `C`'s `b` cut inputs
(Definition 2.2). -/
@[expose] def plug {α : Type u} {m n a b : ℕ}
    (C : Mol α (m + b) (n + a)) (X : Mol α a b) : Mol α m n :=
  trace (a + b) (relabelMol (plugInEquiv m a b) (finAddAssocEquiv n a b) (tensor C X))

/-- Congruence of `plug` with respect to `MolIso` in both context and submolecule arguments. -/
theorem plug_congr {α : Type u} {m n a b : ℕ}
    {C C' : Mol α (m + b) (n + a)} {X X' : Mol α a b}
    (hC : MolIso C C') (hX : MolIso X X') :
    MolIso (plug C X) (plug C' X') :=
  trace_congr (a + b) (relabelMol_congr _ _ (tensor_congr hC hX))

/-- `plug C X` is pure when both `C` and `X` are pure. -/
theorem plug_isPure {α : Type u} {m n a b : ℕ}
    {C : Mol α (m + b) (n + a)} {X : Mol α a b} (hC : C.IsPure) (hX : X.IsPure) :
    (plug C X).IsPure :=
  (trace_isPure (a + b) _).mpr ((relabelMol_isPure _ _ _).mpr (tensor_isPure hC hX))

/-- Identity context `idCtx a b : Mol α (a + b) (b + a)` with `0` nodes and `0` loops. -/
@[expose] def idCtx {α : Type u} (a b : ℕ) : Mol α (a + b) (b + a) :=
  permMol (finAddCommEquiv a b)

@[simp]
lemma idCtx_isPure {α : Type u} (a b : ℕ) : (idCtx (α := α) a b).IsPure :=
  permMol_isPure _

/-- Root-context law: plugging `X : Mol α a b` into `idCtx a b` recovers `X` up to `MolIso`. -/
theorem plug_id {α : Type u} {a b : ℕ} (X : Mol α a b) :
    MolIso (plug (idCtx a b) X) X := by
  let M := relabelMol (plugInEquiv a a b) (finAddAssocEquiv b a b) (tensor (idCtx a b) X)
  let σ : Fin (0 + X.numNodes) ≃ Fin X.numNodes := finAddCommEquiv 0 X.numNodes
  have hσ : ∀ v : Fin X.numNodes, σ (finSumFinEquiv (.inr v)) = v := fun v ↦
    Fin.ext (by rw [finAddCommEquiv_inr]; rfl)
  have hnode : ∀ w : Fin (0 + X.numNodes), X.node (σ w) = (plug (idCtx a b) X).node w := by
    intro w
    obtain ⟨v₀ | v, rfl⟩ := finSumFinEquiv.surjective w
    · exact Fin.elim0 v₀
    · change X.node (σ (finSumFinEquiv (.inr v))) =
        tensorNode (idCtx a b) X (finSumFinEquiv (.inr v))
      rw [hσ v, tensorNode_inr]
  have hw_id_in : ∀ i : Fin a,
      traceRawWire (a + b) M (.inl (.inl i)) = .inr (finSumFinEquiv (.inl i)) := by
    intro i
    have hsrc : (plugInEquiv a a b).symm (finSumFinEquiv (.inl i)) =
        finSumFinEquiv (.inl (finSumFinEquiv (.inl i))) :=
      (Equiv.symm_apply_eq _).mpr (plugInEquiv_inl_inl a a b i).symm
    change tracePortEquiv b (a + b)
        (((finAddAssocEquiv b a b).sumCongr (Equiv.refl _))
          ((tensor (idCtx a b) X).wire
            (.inl ((plugInEquiv a a b).symm (finSumFinEquiv (.inl i)))))) = _
    rw [hsrc, tensor_wire_inl_inl]
    change tracePortEquiv b (a + b)
        (.inl (finAddAssocEquiv b a b
          (finSumFinEquiv (.inl (finAddCommEquiv a b (finSumFinEquiv (.inl i))))))) = _
    rw [finAddCommEquiv_inl, finAddAssocEquiv_inl_inr]
    erw [tracePortEquiv_inl_inr]
    rfl
  have hw_fb_out : ∀ j : Fin b,
      traceRawWire (a + b) M (.inr (finSumFinEquiv (.inr j))) = .inl (.inl j) := by
    intro j
    have hsrc : (plugInEquiv a a b).symm (finSumFinEquiv (.inr (finSumFinEquiv (.inr j)))) =
        finSumFinEquiv (.inl (finSumFinEquiv (.inr j))) :=
      (Equiv.symm_apply_eq _).mpr (plugInEquiv_inl_inr a a b j).symm
    change tracePortEquiv b (a + b)
        (((finAddAssocEquiv b a b).sumCongr (Equiv.refl _))
          ((tensor (idCtx a b) X).wire
            (.inl ((plugInEquiv a a b).symm
              (finSumFinEquiv (.inr (finSumFinEquiv (.inr j)))))))) = _
    rw [hsrc, tensor_wire_inl_inl]
    change tracePortEquiv b (a + b)
        (.inl (finAddAssocEquiv b a b
          (finSumFinEquiv (.inl (finAddCommEquiv a b (finSumFinEquiv (.inr j))))))) = _
    rw [finAddCommEquiv_inr, finAddAssocEquiv_inl_inl]
    erw [tracePortEquiv_inl_inl]
    rfl
  have hw_x_in : ∀ i : Fin a,
      traceRawWire (a + b) M (.inr (finSumFinEquiv (.inl i))) =
        match X.wire (.inl i) with
        | .inl j => .inr (finSumFinEquiv (.inr j))
        | .inr q => .inl (.inr (tensorInEquiv (idCtx a b) X (.inr q))) := by
    intro i
    have hsrc : (plugInEquiv a a b).symm (finSumFinEquiv (.inr (finSumFinEquiv (.inl i)))) =
        finSumFinEquiv (.inr i) :=
      (Equiv.symm_apply_eq _).mpr (plugInEquiv_inr a a b i).symm
    change tracePortEquiv b (a + b)
        (((finAddAssocEquiv b a b).sumCongr (Equiv.refl _))
          ((tensor (idCtx a b) X).wire
            (.inl ((plugInEquiv a a b).symm
              (finSumFinEquiv (.inr (finSumFinEquiv (.inl i)))))))) = _
    rw [hsrc, tensor_wire_inl_inr]
    cases X.wire (.inl i) with
    | inl j =>
      change tracePortEquiv b (a + b) (.inl (finAddAssocEquiv b a b (finSumFinEquiv (.inr j)))) = _
      rw [finAddAssocEquiv_inr]
      erw [tracePortEquiv_inl_inr]
      rfl
    | inr q => rfl
  have hw_x_out : ∀ p : NodeOutPort X.node,
      traceRawWire (a + b) M (.inl (.inr (tensorOutEquiv (idCtx a b) X (.inr p)))) =
        match X.wire (.inr p) with
        | .inl j => .inr (finSumFinEquiv (.inr j))
        | .inr q => .inl (.inr (tensorInEquiv (idCtx a b) X (.inr q))) := by
    intro p
    change tracePortEquiv b (a + b)
        (((finAddAssocEquiv b a b).sumCongr (Equiv.refl _))
          ((tensor (idCtx a b) X).wire (.inr (tensorOutEquiv (idCtx a b) X (.inr p))))) = _
    rw [tensor_wire_inr_inr]
    cases X.wire (.inr p) with
    | inl j =>
      change tracePortEquiv b (a + b) (.inl (finAddAssocEquiv b a b (finSumFinEquiv (.inr j)))) = _
      rw [finAddAssocEquiv_inr]
      erw [tracePortEquiv_inl_inr]
      rfl
    | inr q => rfl
  have hloops : (plug (idCtx a b) X).loops = X.loops := by
    have hz : traceLoops (traceRawWire (a + b) M) = 0 := by
      rw [traceLoops_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l _
      simp only [Bool.and_eq_true, not_and]
      intro hpure
      exfalso
      obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective l
      · have h1 := hw_x_in i
        cases hxi : X.wire (.inl i) with
        | inl j =>
          rw [hxi] at h1
          exact (inPureCycle_iff_not_tracePath (traceRawWire (a + b) M) _).mp hpure (.inl j)
            (TracePath.step h1 (TracePath.base (hw_fb_out j)))
        | inr q =>
          rw [hxi] at h1
          exact (inPureCycle_iff_not_tracePath (traceRawWire (a + b) M) _).mp hpure
            (.inr (tensorInEquiv (idCtx a b) X (.inr q))) (TracePath.base h1)
      · exact (inPureCycle_iff_not_tracePath (traceRawWire (a + b) M) _).mp hpure (.inl j)
          (TracePath.base (hw_fb_out j))
    change 0 + X.loops + traceLoops (traceRawWire (a + b) M) = X.loops
    omega
  refine ⟨hloops, σ, hnode, fun x ↦ ?_⟩
  have hin : ∀ q : NodeInPort X.node,
      nodeInEquiv σ hnode (tensorInEquiv (idCtx a b) X (.inr q)) = q := by
    rintro ⟨v, k⟩
    exact sigma_fin_ext (hσ v) rfl
  rcases x with i | p₀
  · symm
    change X.wire (.inl i) = ((Equiv.refl (Fin b)).sumCongr (nodeInEquiv σ hnode))
      (traceEquiv (traceRawWire (a + b) M) (.inl i))
    have hp : TracePath (traceRawWire (a + b) M) (.inl (.inl i))
        (match X.wire (.inl i) with
        | .inl j => .inl j
        | .inr q => .inr (tensorInEquiv (idCtx a b) X (.inr q))) := by
      refine TracePath.step (hw_id_in i) ?_
      have h1 := hw_x_in i
      cases hxi : X.wire (.inl i) with
      | inl j =>
        rw [hxi] at h1
        exact TracePath.step h1 (TracePath.base (hw_fb_out j))
      | inr q =>
        rw [hxi] at h1
        exact TracePath.base h1
    have heq := (traceEquiv_apply_eq_iff (traceRawWire (a + b) M) (.inl i) _).mpr hp
    rw [heq]
    cases X.wire (.inl i) with
    | inl j => rfl
    | inr q => exact congrArg Sum.inr (hin q).symm
  · obtain ⟨p_empty | p, rfl⟩ := (tensorOutEquiv (idCtx a b) X).surjective p₀
    · exact Fin.elim0 p_empty.1
    · have hout : nodeOutEquiv σ hnode (tensorOutEquiv (idCtx a b) X (.inr p)) = p := by
        rcases p with ⟨v, k⟩
        exact sigma_fin_ext (hσ v) rfl
      symm
      change X.wire (.inr (nodeOutEquiv σ hnode (tensorOutEquiv (idCtx a b) X (.inr p)))) =
        ((Equiv.refl (Fin b)).sumCongr (nodeInEquiv σ hnode))
          (traceEquiv (traceRawWire (a + b) M) (.inr (tensorOutEquiv (idCtx a b) X (.inr p))))
      rw [hout]
      have hp : TracePath (traceRawWire (a + b) M)
          (.inl (.inr (tensorOutEquiv (idCtx a b) X (.inr p))))
          (match X.wire (.inr p) with
          | .inl j => .inl j
          | .inr q => .inr (tensorInEquiv (idCtx a b) X (.inr q))) := by
        have h1 := hw_x_out p
        cases hxp : X.wire (.inr p) with
        | inl j =>
          rw [hxp] at h1
          exact TracePath.step h1 (TracePath.base (hw_fb_out j))
        | inr q =>
          rw [hxp] at h1
          exact TracePath.base h1
      have heq := (traceEquiv_apply_eq_iff (traceRawWire (a + b) M) _ _).mpr hp
      rw [heq]
      cases X.wire (.inr p) with
      | inl j => rfl
      | inr q => exact congrArg Sum.inr (hin q).symm

/-- Context relabeled along external ports `(eIn, eOut)`. -/
@[expose] def relabelCtxExt {α : Type u} {m₁ m₂ n₁ n₂ a b : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂)
    (C : Mol α (m₁ + b) (n₁ + a)) : Mol α (m₂ + b) (n₂ + a) :=
  relabelMol (relabelLeft b eIn) (relabelLeft a eOut) C

lemma relabelCtxExt_isPure {α : Type u} {m₁ m₂ n₁ n₂ a b : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂)
    {C : Mol α (m₁ + b) (n₁ + a)} (hC : C.IsPure) :
    (relabelCtxExt eIn eOut C).IsPure :=
  (relabelMol_isPure _ _ C).mpr hC

/-- External boundary relabeling pushes directly into the context of `plug`. -/
theorem relabelMol_plug {α : Type u} {m₁ m₂ n₁ n₂ a b : ℕ}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂)
    (C : Mol α (m₁ + b) (n₁ + a)) (X : Mol α a b) :
    MolIso (relabelMol eIn eOut (plug C X)) (plug (relabelCtxExt eIn eOut C) X) := by
  refine (trace_relabel_ext eIn eOut (a + b) _).symm.trans ?_
  have hten : tensor (relabelCtxExt eIn eOut C) X =
      relabelMol (relabelLeft a (relabelLeft b eIn)) (relabelLeft b (relabelLeft a eOut))
        (tensor C X) := by
    conv_lhs => rw [← relabelMol_refl_eq X]
    exact tensor_relabelMol_eq (relabelLeft b eIn) (relabelLeft a eOut)
      (Equiv.refl (Fin a)) (Equiv.refl (Fin b)) C X
  have heq : relabelMol (relabelLeft (a + b) eIn) (relabelLeft (a + b) eOut)
        (relabelMol (plugInEquiv m₁ a b) (finAddAssocEquiv n₁ a b) (tensor C X)) =
      relabelMol (plugInEquiv m₂ a b) (finAddAssocEquiv n₂ a b)
        (tensor (relabelCtxExt eIn eOut C) X) := by
    rw [hten, relabelMol_relabelMol_eq, relabelMol_relabelMol_eq]
    congr 1
    · apply Equiv.ext
      intro x
      obtain ⟨mb | ia, rfl⟩ := finSumFinEquiv.surjective x
      · obtain ⟨im | ib, rfl⟩ := finSumFinEquiv.surjective mb
        · simp only [Equiv.trans_apply, plugInEquiv_inl_inl, relabelLeft_inl]
        · simp only [Equiv.trans_apply, plugInEquiv_inl_inr, relabelLeft_inr, relabelLeft_inl]
      · simp only [Equiv.trans_apply, plugInEquiv_inr, relabelLeft_inr]
    · apply Equiv.ext
      intro x
      obtain ⟨na | ib, rfl⟩ := finSumFinEquiv.surjective x
      · obtain ⟨in_ | ia, rfl⟩ := finSumFinEquiv.surjective na
        · simp only [Equiv.trans_apply, finAddAssocEquiv_inl_inl, relabelLeft_inl]
        · simp only [Equiv.trans_apply, finAddAssocEquiv_inl_inr, relabelLeft_inr,
            relabelLeft_inl]
      · simp only [Equiv.trans_apply, finAddAssocEquiv_inr, relabelLeft_inr]
  dsimp only [plug]
  rw [← heq]
  exact MolIso.refl _

/-- Extended context placing `A : Mol α m₁ n₁` in parallel on the left of
`C : Mol α (m₂ + b) (n₂ + a)`. -/
@[expose] def tensorCtxLeft {α : Type u} {m₁ n₁ m₂ n₂ a b : ℕ}
    (A : Mol α m₁ n₁) (C : Mol α (m₂ + b) (n₂ + a)) :
    Mol α ((m₁ + m₂) + b) ((n₁ + n₂) + a) :=
  relabelMol (finAddAssocEquiv m₁ m₂ b).symm (finAddAssocEquiv n₁ n₂ a).symm (tensor A C)

lemma tensorCtxLeft_isPure {α : Type u} {m₁ n₁ m₂ n₂ a b : ℕ}
    {A : Mol α m₁ n₁} {C : Mol α (m₂ + b) (n₂ + a)} (hA : A.IsPure) (hC : C.IsPure) :
    (tensorCtxLeft A C).IsPure :=
  (relabelMol_isPure _ _ _).mpr (tensor_isPure hA hC)

/-- Left juxtaposition `tensor A (plug C X)` absorbs `A` into the context `tensorCtxLeft A C`. -/
theorem tensor_plug_right {α : Type u} {m₁ n₁ m₂ n₂ a b : ℕ}
    (A : Mol α m₁ n₁) (C : Mol α (m₂ + b) (n₂ + a)) (X : Mol α a b) :
    MolIso (tensor A (plug C X)) (plug (tensorCtxLeft A C) X) := by
  have heIn : (finAddAssocEquiv m₁ (m₂ + b) a).trans
      ((relabelRight m₁ (plugInEquiv m₂ a b)).trans (finAddAssocEquiv m₁ m₂ (a + b)).symm) =
      (relabelLeft a (finAddAssocEquiv m₁ m₂ b).symm).trans (plugInEquiv (m₁ + m₂) a b) := by
    ext x
    simp only [Equiv.trans_apply, finAddAssocEquiv_symm_val, relabelRight_val, plugInEquiv_val,
      relabelLeft_val, finAddAssocEquiv_val]
    split_ifs <;> omega
  have heOut : (finAddAssocEquiv n₁ (n₂ + a) b).trans
      ((relabelRight n₁ (finAddAssocEquiv n₂ a b)).trans (finAddAssocEquiv n₁ n₂ (a + b)).symm) =
      (relabelLeft b (finAddAssocEquiv n₁ n₂ a).symm).trans (finAddAssocEquiv (n₁ + n₂) a b) := by
    ext x
    simp only [Equiv.trans_apply, finAddAssocEquiv_symm_val, relabelRight_val, relabelLeft_val,
      finAddAssocEquiv_val]
    split_ifs <;> omega
  refine (trace_tensor_left A _).symm.trans (trace_congr (a + b) ?_)
  have hten1 : tensor A (relabelMol (plugInEquiv m₂ a b) (finAddAssocEquiv n₂ a b) (tensor C X)) =
      relabelMol (relabelRight m₁ (plugInEquiv m₂ a b))
        (relabelRight n₁ (finAddAssocEquiv n₂ a b)) (tensor A (tensor C X)) := by
    conv_lhs => rw [← relabelMol_refl_eq A]
    exact tensor_relabelMol_eq (Equiv.refl _) (Equiv.refl _) _ _ A (tensor C X)
  have hten2 : tensor (tensorCtxLeft A C) X =
      relabelMol (relabelLeft a (finAddAssocEquiv m₁ m₂ b).symm)
        (relabelLeft b (finAddAssocEquiv n₁ n₂ a).symm) (tensor (tensor A C) X) := by
    conv_lhs => rw [← relabelMol_refl_eq X]
    exact tensor_relabelMol_eq _ _ (Equiv.refl _) (Equiv.refl _) (tensor A C) X
  rw [hten1, hten2, relabelMol_relabelMol_eq, relabelMol_relabelMol_eq]
  have hassoc := relabelMol_congr
    ((relabelRight m₁ (plugInEquiv m₂ a b)).trans (finAddAssocEquiv m₁ m₂ (a + b)).symm)
    ((relabelRight n₁ (finAddAssocEquiv n₂ a b)).trans (finAddAssocEquiv n₁ n₂ (a + b)).symm)
    (tensor_assoc A C X).symm
  rw [relabelMol_relabelMol_eq] at hassoc
  rw [← heIn, ← heOut]
  exact hassoc

/-- Extended context placing `B : Mol α m₂ n₂` in parallel on the right of
`C : Mol α (m₁ + b) (n₁ + a)`. -/
@[expose] def tensorCtxRight {α : Type u} {m₁ n₁ m₂ n₂ a b : ℕ}
    (C : Mol α (m₁ + b) (n₁ + a)) (B : Mol α m₂ n₂) :
    Mol α ((m₁ + m₂) + b) ((n₁ + n₂) + a) :=
  relabelCtxExt (finAddCommEquiv m₂ m₁) (finAddCommEquiv n₂ n₁) (tensorCtxLeft B C)

lemma tensorCtxRight_isPure {α : Type u} {m₁ n₁ m₂ n₂ a b : ℕ}
    {C : Mol α (m₁ + b) (n₁ + a)} {B : Mol α m₂ n₂} (hC : C.IsPure) (hB : B.IsPure) :
    (tensorCtxRight C B).IsPure :=
  relabelCtxExt_isPure _ _ (tensorCtxLeft_isPure hB hC)

/-- Right juxtaposition `tensor (plug C X) B` absorbs `B` into `tensorCtxRight C B`. -/
theorem tensor_plug_left {α : Type u} {m₁ n₁ m₂ n₂ a b : ℕ}
    (C : Mol α (m₁ + b) (n₁ + a)) (X : Mol α a b) (B : Mol α m₂ n₂) :
    MolIso (tensor (plug C X) B) (plug (tensorCtxRight C B) X) :=
  (tensor_comm B (plug C X)).symm.trans
    ((relabelMol_congr _ _ (tensor_plug_right B C X)).trans
      (relabelMol_plug _ _ (tensorCtxLeft B C) X))

/-- Context obtained by tracing `k` external feedback wires on
`C : Mol α ((m + k) + b) ((n + k) + a)`. -/
@[expose] def traceCtx {α : Type u} {m n a b : ℕ} (k : ℕ)
    (C : Mol α ((m + k) + b) ((n + k) + a)) : Mol α (m + b) (n + a) :=
  trace k (relabelMol (swapFeedbackEquiv m k b) (swapFeedbackEquiv n k a) C)

lemma traceCtx_isPure {α : Type u} {m n a b : ℕ} (k : ℕ)
    {C : Mol α ((m + k) + b) ((n + k) + a)} (hC : C.IsPure) :
    (traceCtx k C).IsPure :=
  (trace_isPure k _).mpr ((relabelMol_isPure _ _ C).mpr hC)

/-- Tracing `k` external wires of `plug C X` pushes directly into `traceCtx k C`. -/
theorem trace_plug {α : Type u} {m n a b : ℕ} (k : ℕ)
    (C : Mol α ((m + k) + b) ((n + k) + a)) (X : Mol α a b) :
    MolIso (trace k (plug C X)) (plug (traceCtx k C) X) := by
  have heIn : (plugInEquiv (m + k) a b).trans (swapFeedbackEquiv m k (a + b)) =
      (relabelLeft a (swapFeedbackEquiv m k b)).trans
        ((pullRightFeedbackEquiv (m + b) a k).trans
          (relabelLeft k (plugInEquiv m a b))) := by
    ext x
    simp only [Equiv.trans_apply]
    set l₁ := plugInEquiv (m + k) a b x
    set l₂ := swapFeedbackEquiv m k (a + b) l₁
    set r₁ := relabelLeft a (swapFeedbackEquiv m k b) x
    set r₂ := pullRightFeedbackEquiv (m + b) a k r₁
    set r₃ := relabelLeft k (plugInEquiv m a b) r₂
    have hl₁ : l₁.val = _ := plugInEquiv_val (m + k) a b x
    have hl₂ : l₂.val = _ := swapFeedbackEquiv_val m k (a + b) l₁
    have hr₁ : r₁.val = if x.val < (m + k) + b then
        (if x.val < m then x.val else if x.val < m + k then m + b + (x.val - m)
          else m + (x.val - m - k))
        else x.val := by
      rw [relabelLeft_val]
      split_ifs with hx
      · have h := swapFeedbackEquiv_val m k b ⟨x.val, hx⟩; dsimp only at h; split_ifs at h; omega
      · have h := swapFeedbackEquiv_val m k b ⟨x.val, hx⟩; dsimp only at h; split_ifs at h; omega
      · have h := swapFeedbackEquiv_val m k b ⟨x.val, hx⟩; dsimp only at h; split_ifs at h; omega
      · omega
    have hr₂ : r₂.val = _ := pullRightFeedbackEquiv_val (m + b) a k r₁
    have hr₃ : r₃.val = if r₂.val < (m + b) + a then
        (if r₂.val < m then r₂.val else if r₂.val < m + b then m + a + (r₂.val - m)
          else m + (r₂.val - m - b))
        else r₂.val := by
      rw [relabelLeft_val]
      split_ifs with hr
      · have h := plugInEquiv_val m a b ⟨r₂.val, hr⟩; dsimp only at h; split_ifs at h; omega
      · have h := plugInEquiv_val m a b ⟨r₂.val, hr⟩; dsimp only at h; split_ifs at h; omega
      · have h := plugInEquiv_val m a b ⟨r₂.val, hr⟩; dsimp only at h; split_ifs at h; omega
      · omega
    change l₂.val = r₃.val
    split_ifs at hl₁ hl₂ hr₁ hr₂ hr₃ <;> omega
  have heOut : (finAddAssocEquiv (n + k) a b).trans (swapFeedbackEquiv n k (a + b)) =
      (relabelLeft b (swapFeedbackEquiv n k a)).trans
        ((pullRightFeedbackEquiv (n + a) b k).trans
          (relabelLeft k (finAddAssocEquiv n a b))) := by
    ext x
    simp only [Equiv.trans_apply]
    set l₁ := finAddAssocEquiv (n + k) a b x
    set l₂ := swapFeedbackEquiv n k (a + b) l₁
    set r₁ := relabelLeft b (swapFeedbackEquiv n k a) x
    set r₂ := pullRightFeedbackEquiv (n + a) b k r₁
    set r₃ := relabelLeft k (finAddAssocEquiv n a b) r₂
    have hl₁ : l₁.val = _ := finAddAssocEquiv_val (n + k) a b x
    have hl₂ : l₂.val = _ := swapFeedbackEquiv_val n k (a + b) l₁
    have hr₁ : r₁.val = if x.val < (n + k) + a then
        (if x.val < n then x.val else if x.val < n + k then n + a + (x.val - n)
          else n + (x.val - n - k))
        else x.val := by
      rw [relabelLeft_val]
      split_ifs with hx
      · have h := swapFeedbackEquiv_val n k a ⟨x.val, hx⟩; dsimp only at h; split_ifs at h; omega
      · have h := swapFeedbackEquiv_val n k a ⟨x.val, hx⟩; dsimp only at h; split_ifs at h; omega
      · have h := swapFeedbackEquiv_val n k a ⟨x.val, hx⟩; dsimp only at h; split_ifs at h; omega
      · omega
    have hr₂ : r₂.val = _ := pullRightFeedbackEquiv_val (n + a) b k r₁
    have hr₃ : r₃.val = r₂.val := by
      rw [relabelLeft_val]
      split_ifs with hr
      · exact finAddAssocEquiv_val n a b ⟨r₂.val, hr⟩
      · omega
    change l₂.val = r₃.val
    split_ifs at hl₂ hr₁ hr₂ <;> omega
  let C' := relabelMol (swapFeedbackEquiv m k b) (swapFeedbackEquiv n k a) C
  let M_inner := relabelMol (pullRightFeedbackEquiv (m + b) a k)
    (pullRightFeedbackEquiv (n + a) b k) (tensor C' X)
  have hten : tensor C' X =
      relabelMol (relabelLeft a (swapFeedbackEquiv m k b))
        (relabelLeft b (swapFeedbackEquiv n k a)) (tensor C X) := by
    dsimp only [C']
    conv_lhs => rw [← relabelMol_refl_eq X]
    exact tensor_relabelMol_eq _ _ (Equiv.refl _) (Equiv.refl _) C X
  have hinner : relabelMol (swapFeedbackEquiv m k (a + b)) (swapFeedbackEquiv n k (a + b))
        (relabelMol (plugInEquiv (m + k) a b) (finAddAssocEquiv (n + k) a b) (tensor C X)) =
      relabelMol (relabelLeft k (plugInEquiv m a b)) (relabelLeft k (finAddAssocEquiv n a b))
        M_inner := by
    dsimp only [M_inner]
    rw [hten, relabelMol_relabelMol_eq, relabelMol_relabelMol_eq, relabelMol_relabelMol_eq,
      heIn, heOut]
  refine (trace_comm _).trans (trace_congr (a + b) ?_)
  rw [hinner]
  exact (trace_relabel_ext (plugInEquiv m a b) (finAddAssocEquiv n a b) k M_inner).trans
    (relabelMol_congr (plugInEquiv m a b) (finAddAssocEquiv n a b) (trace_tensor_right C' X))

/-- Extended context for sequential composition `comp (plug C X) M₂`. -/
@[expose] def compCtxLeft {α : Type u} {m n p a b : ℕ}
    (C : Mol α (m + b) (n + a)) (M₂ : Mol α n p) : Mol α (m + b) (p + a) :=
  traceCtx n (relabelCtxExt (Equiv.refl (Fin (m + n))) (finAddCommEquiv n p)
    (tensorCtxRight C M₂))

lemma compCtxLeft_isPure {α : Type u} {m n p a b : ℕ}
    {C : Mol α (m + b) (n + a)} {M₂ : Mol α n p} (hC : C.IsPure) (hM₂ : M₂.IsPure) :
    (compCtxLeft C M₂).IsPure :=
  traceCtx_isPure n (relabelCtxExt_isPure _ _ (tensorCtxRight_isPure hC hM₂))

/-- Left sequential composition `comp (plug C X) M₂` absorbs `M₂` into `compCtxLeft C M₂`. -/
theorem comp_plug_left {α : Type u} {m n p a b : ℕ}
    (C : Mol α (m + b) (n + a)) (X : Mol α a b) (M₂ : Mol α n p) :
    MolIso (comp (plug C X) M₂) (plug (compCtxLeft C M₂) X) :=
  (trace_congr n (relabelMol_congr _ _ (tensor_plug_left C X M₂))).trans
    ((trace_congr n (relabelMol_plug _ _ (tensorCtxRight C M₂) X)).trans (trace_plug n _ X))

/-- Extended context for sequential composition `comp M₁ (plug C X)`. -/
@[expose] def compCtxRight {α : Type u} {m n p a b : ℕ}
    (M₁ : Mol α m n) (C : Mol α (n + b) (p + a)) : Mol α (m + b) (p + a) :=
  traceCtx n (relabelCtxExt (Equiv.refl (Fin (m + n))) (finAddCommEquiv n p)
    (tensorCtxLeft M₁ C))

lemma compCtxRight_isPure {α : Type u} {m n p a b : ℕ}
    {M₁ : Mol α m n} {C : Mol α (n + b) (p + a)} (hM₁ : M₁.IsPure) (hC : C.IsPure) :
    (compCtxRight M₁ C).IsPure :=
  traceCtx_isPure n (relabelCtxExt_isPure _ _ (tensorCtxLeft_isPure hM₁ hC))

/-- Right sequential composition `comp M₁ (plug C X)` absorbs `M₁` into `compCtxRight M₁ C`. -/
theorem comp_plug_right {α : Type u} {m n p a b : ℕ}
    (M₁ : Mol α m n) (C : Mol α (n + b) (p + a)) (X : Mol α a b) :
    MolIso (comp M₁ (plug C X)) (plug (compCtxRight M₁ C) X) :=
  (trace_congr n (relabelMol_congr _ _ (tensor_plug_right M₁ C X))).trans
    ((trace_congr n (relabelMol_plug _ _ (tensorCtxLeft M₁ C) X)).trans (trace_plug n _ X))

/-- Composed context splicing an inner context `C₂ : Mol α (c + b) (d + a)` into an outer context
`C₁ : Mol α (m + d) (n + c)`. -/
@[expose] def compCtx {α : Type u} {m n c d a b : ℕ}
    (C₁ : Mol α (m + d) (n + c)) (C₂ : Mol α (c + b) (d + a)) : Mol α (m + b) (n + a) :=
  traceCtx (c + d) (relabelCtxExt (plugInEquiv m c d) (finAddAssocEquiv n c d)
    (tensorCtxLeft C₁ C₂))

lemma compCtx_isPure {α : Type u} {m n c d a b : ℕ}
    {C₁ : Mol α (m + d) (n + c)} {C₂ : Mol α (c + b) (d + a)}
    (hC₁ : C₁.IsPure) (hC₂ : C₂.IsPure) :
    (compCtx C₁ C₂).IsPure :=
  traceCtx_isPure (c + d) (relabelCtxExt_isPure _ _ (tensorCtxLeft_isPure hC₁ hC₂))

/-- Associativity of nested context plugging: `plug C₁ (plug C₂ X)` is isomorphic to
`plug (compCtx C₁ C₂) X`. -/
theorem plug_plug {α : Type u} {m n c d a b : ℕ}
    (C₁ : Mol α (m + d) (n + c)) (C₂ : Mol α (c + b) (d + a)) (X : Mol α a b) :
    MolIso (plug C₁ (plug C₂ X)) (plug (compCtx C₁ C₂) X) :=
  (trace_congr (c + d) (relabelMol_congr _ _ (tensor_plug_right C₁ C₂ X))).trans
    ((trace_congr (c + d) (relabelMol_plug _ _ (tensorCtxLeft C₁ C₂) X)).trans
      (trace_plug (c + d) _ X))

end ContextPlugging

section CoreEmbeddings

/-- Maps an outgoing port along a `NodeKind`-preserving node map `f`. -/
@[expose] def mapOutPort {α : Type u} {k₁ k₂ : ℕ}
    {n₁ : Fin k₁ → NodeKind α} {n₂ : Fin k₂ → NodeKind α}
    (f : Fin k₁ → Fin k₂) (hnode : ∀ v, n₂ (f v) = n₁ v) (p : NodeOutPort n₁) :
    NodeOutPort n₂ :=
  ⟨f p.1, Fin.cast (congrArg NodeKind.outArity (hnode p.1).symm) p.2⟩

/-- Maps an incoming port along a `NodeKind`-preserving node map `f`. -/
@[expose] def mapInPort {α : Type u} {k₁ k₂ : ℕ}
    {n₁ : Fin k₁ → NodeKind α} {n₂ : Fin k₂ → NodeKind α}
    (f : Fin k₁ → Fin k₂) (hnode : ∀ v, n₂ (f v) = n₁ v) (q : NodeInPort n₁) :
    NodeInPort n₂ :=
  ⟨f q.1, Fin.cast (congrArg NodeKind.inArity (hnode q.1).symm) q.2⟩

/-- Port-closed root-anchored embedding of a `0 → 1` molecule `P` into `M : Mol α 0 1`:
an injective node map `f : Fin P.numNodes → Fin M.numNodes` preserving `NodeKind` and intertwining
every outgoing port of `P` with `M.wire` (mapping boundary output `0` of `P` to boundary output `0`
of `M`, and every internal edge of `P` to the corresponding internal edge of `M`). -/
@[expose] def EmbedsCore {α : Type u} (P M : Mol α 0 1) : Prop :=
  ∃ (f : Fin P.numNodes → Fin M.numNodes) (_hf : Function.Injective f)
    (hnode : ∀ v, M.node (f v) = P.node v),
    ∀ p : NodeOutPort P.node,
      M.wire (.inr (mapOutPort f hnode p)) =
        match P.wire (.inr p) with
        | .inl o => .inl o
        | .inr q => .inr (mapInPort f hnode q)

/-- Characterization of `EmbedsCore`. -/
lemma embedsCore_iff {α : Type u} {P M : Mol α 0 1} :
    EmbedsCore P M ↔
      ∃ (f : Fin P.numNodes → Fin M.numNodes) (_hf : Function.Injective f)
        (hnode : ∀ v, M.node (f v) = P.node v),
        ∀ p : NodeOutPort P.node,
          M.wire (.inr (mapOutPort f hnode p)) =
            match P.wire (.inr p) with
            | .inl o => .inl o
            | .inr q => .inr (mapInPort f hnode q) := Iff.rfl

/-- Reflexivity of `EmbedsCore`. -/
theorem embedsCore_refl {α : Type u} (P : Mol α 0 1) : EmbedsCore P P := by
  refine ⟨id, Function.injective_id, fun _ ↦ rfl, fun p ↦ ?_⟩
  have hp : mapOutPort id (fun _ ↦ rfl) p = p := sigma_fin_ext rfl rfl
  rw [hp]
  cases h : P.wire (.inr p) with
  | inl o => rfl
  | inr q => exact congrArg Sum.inr (sigma_fin_ext rfl rfl)

/-- Right transport of `EmbedsCore` across `MolIso`. -/
theorem embedsCore_of_molIso {α : Type u} {P M₁ M₂ : Mol α 0 1}
    (hemb : EmbedsCore P M₁) (hiso : MolIso M₁ M₂) : EmbedsCore P M₂ := by
  rcases hemb with ⟨f, hf, hn₁, hw₁⟩
  rcases hiso with ⟨_, σ, hn₂, hw₂⟩
  let g : Fin P.numNodes → Fin M₂.numNodes := fun v ↦ σ (f v)
  have hng : ∀ v, M₂.node (g v) = P.node v := fun v ↦ (hn₂ (f v)).trans (hn₁ v)
  refine ⟨g, σ.injective.comp hf, hng, fun p ↦ ?_⟩
  have hout : mapOutPort g hng p = nodeOutEquiv σ hn₂ (mapOutPort f hn₁ p) :=
    sigma_fin_ext rfl rfl
  have hw2' : ((Equiv.refl (Fin 1)).sumCongr (nodeInEquiv σ hn₂))
      (M₁.wire (.inr (mapOutPort f hn₁ p))) =
      M₂.wire (.inr (nodeOutEquiv σ hn₂ (mapOutPort f hn₁ p))) :=
    hw₂ (.inr (mapOutPort f hn₁ p))
  rw [hout, ← hw2', hw₁ p]
  cases P.wire (.inr p) with
  | inl o => rfl
  | inr q => exact congrArg Sum.inr (sigma_fin_ext rfl rfl)

/-- Every incoming port of `Im(f)` in `M : Mol α 0 1` receives its wire from the corresponding
outgoing port inside `Im(f)`. -/
theorem embedsCore_inPort_closed {α : Type u} {P M : Mol α 0 1}
    {f : Fin P.numNodes → Fin M.numNodes} {hnode : ∀ v, M.node (f v) = P.node v}
    (hwire : ∀ p : NodeOutPort P.node,
      M.wire (.inr (mapOutPort f hnode p)) =
        match P.wire (.inr p) with
        | .inl o => .inl o
        | .inr q => .inr (mapInPort f hnode q))
    (q : NodeInPort P.node) :
    ∃ p : NodeOutPort P.node, P.wire (.inr p) = .inr q ∧
      M.wire.symm (.inr (mapInPort f hnode q)) = .inr (mapOutPort f hnode p) := by
  rcases hsrc : P.wire.symm (.inr q) with i | p
  · exact Fin.elim0 i
  · have hpq : P.wire (.inr p) = .inr q := P.wire.eq_symm_apply.mp hsrc.symm
    refine ⟨p, hpq, M.wire.symm_apply_eq.mpr ?_⟩
    have hw := hwire p
    rw [hpq] at hw
    exact hw.symm

/-- Forward invariance of `EmbedsCore` under disjoint union with any `0 → 0` garbage molecule. -/
theorem embedsCore_tensor_garb_right {α : Type u} {P M : Mol α 0 1} (G : Mol α 0 0)
    (hemb : EmbedsCore P M) : EmbedsCore P (tensor M G) := by
  rcases hemb with ⟨f, hf, hnode, hwire⟩
  let g : Fin P.numNodes → Fin (M.numNodes + G.numNodes) := fun v ↦ finSumFinEquiv (.inl (f v))
  have hg_inj : Function.Injective g := fun a b hab ↦
    hf (Sum.inl.inj (finSumFinEquiv.injective hab))
  have hng : ∀ v, (tensor M G).node (g v) = P.node v := fun v ↦ by
    change tensorNode M G (finSumFinEquiv (.inl (f v))) = P.node v
    rw [tensorNode_inl, hnode v]
  refine ⟨g, hg_inj, hng, fun p ↦ ?_⟩
  have hout : mapOutPort g hng p = tensorOutEquiv M G (.inl (mapOutPort f hnode p)) :=
    sigma_fin_ext rfl rfl
  erw [hout, tensor_wire_inr_inl, hwire p]
  cases P.wire (.inr p) with
  | inl o => exact congrArg Sum.inl (Fin.ext rfl)
  | inr q => exact congrArg Sum.inr (sigma_fin_ext rfl rfl)

/-- Single backward step from a target port `y : Fin 1 ⊕ NodeInPort M.node` of `M : Mol α 0 1`:
chases `M.wire.symm y` to its unique source node outgoing port `⟨v, j⟩`, returning `(j.val, ...)`
and stepping to incoming port `0` of `v` when `(M.node v).inArity > 0`. -/
@[expose] def backSourcePort {α : Type u} (M : Mol α 0 1)
    (y : Fin 1 ⊕ NodeInPort M.node) : NodeOutPort M.node :=
  match M.wire.symm y with
  | .inl i => Fin.elim0 i
  | .inr p => p

/-- Outgoing port index (`ℕ`) visited after `d` backward steps along incoming port `0` starting
from external output `0` of `M : Mol α 0 1` (`none` if a `0`-input node is reached earlier). -/
@[expose] def backRootPort {α : Type u} (M : Mol α 0 1) :
    ℕ → (Fin 1 ⊕ NodeInPort M.node) → Option ℕ
  | 0, y => some (backSourcePort M y).2.val
  | d + 1, y =>
    let p := backSourcePort M y
    if h : 0 < (M.node p.1).inArity then
      backRootPort M d (.inr ⟨p.1, ⟨0, h⟩⟩)
    else
      none

/-- `EmbedsCore P M` forces `M` to have the exact same backward root-port sequence as `P` at all
depths `d : ℕ`. -/
theorem embedsCore_backRootPort_eq {α : Type u} {P M : Mol α 0 1}
    (hemb : EmbedsCore P M) (d : ℕ) :
    backRootPort M d (.inl 0) = backRootPort P d (.inl 0) := by
  rcases hemb with ⟨f, _, hnode, hwire⟩
  have hback_inl : backSourcePort M (.inl 0) = mapOutPort f hnode (backSourcePort P (.inl 0)) := by
    have hsrcP : P.wire (.inr (backSourcePort P (.inl 0))) = .inl 0 := by
      dsimp only [backSourcePort]
      rcases hs : P.wire.symm (.inl 0) with i | p
      · exact Fin.elim0 i
      · exact P.wire.eq_symm_apply.mp hs.symm
    have hw := hwire (backSourcePort P (.inl 0))
    rw [hsrcP] at hw
    have hsymm : M.wire.symm (.inl 0) = .inr (mapOutPort f hnode (backSourcePort P (.inl 0))) :=
      M.wire.symm_apply_eq.mpr hw.symm
    simp [backSourcePort, hsymm]
  have hback_inr : ∀ q : NodeInPort P.node,
      backSourcePort M (.inr (mapInPort f hnode q)) =
        mapOutPort f hnode (backSourcePort P (.inr q)) := by
    intro q
    rcases embedsCore_inPort_closed hwire q with ⟨p, hpq, hM⟩
    have hP : P.wire.symm (.inr q) = .inr p := P.wire.symm_apply_eq.mpr hpq.symm
    simp [backSourcePort, hM, hP]
  have hgen : ∀ (k : ℕ) (y : Fin 1 ⊕ NodeInPort P.node),
      backRootPort M k
        (match y with | .inl o => .inl o | .inr q => .inr (mapInPort f hnode q)) =
        backRootPort P k y := by
    intro k
    induction k with
    | zero =>
      rintro (o | q)
      · have ho : o = 0 := Fin.ext (by omega)
        subst ho
        dsimp only [backRootPort]
        rw [hback_inl]
        rfl
      · dsimp only [backRootPort]
        rw [hback_inr q]
        rfl
    | succ k' ih =>
      rintro (o | q)
      · have ho : o = 0 := Fin.ext (by omega)
        subst ho
        dsimp only [backRootPort]
        rw [hback_inl]
        have har : (M.node (mapOutPort f hnode (backSourcePort P (.inl 0))).1).inArity =
            (P.node (backSourcePort P (.inl 0)).1).inArity :=
          congrArg NodeKind.inArity (hnode (backSourcePort P (.inl 0)).1)
        split_ifs with h0' h0 h0''
        · have hq : (⟨(mapOutPort f hnode (backSourcePort P (.inl 0))).1, ⟨0, h0'⟩⟩ :
              NodeInPort M.node) =
              mapInPort f hnode ⟨(backSourcePort P (.inl 0)).1, ⟨0, h0⟩⟩ := sigma_fin_ext rfl rfl
          rw [hq]
          exact ih (.inr ⟨(backSourcePort P (.inl 0)).1, ⟨0, h0⟩⟩)
        · omega
        · omega
        · rfl
      · dsimp only [backRootPort]
        rw [hback_inr q]
        have har : (M.node (mapOutPort f hnode (backSourcePort P (.inr q))).1).inArity =
            (P.node (backSourcePort P (.inr q)).1).inArity :=
          congrArg NodeKind.inArity (hnode (backSourcePort P (.inr q)).1)
        split_ifs with h0' h0 h0''
        · have hq : (⟨(mapOutPort f hnode (backSourcePort P (.inr q))).1, ⟨0, h0'⟩⟩ :
              NodeInPort M.node) =
              mapInPort f hnode ⟨(backSourcePort P (.inr q)).1, ⟨0, h0⟩⟩ := sigma_fin_ext rfl rfl
          rw [hq]
          exact ih (.inr ⟨(backSourcePort P (.inr q)).1, ⟨0, h0⟩⟩)
        · omega
        · omega
        · rfl
  exact hgen d (.inl 0)

/-- Inductive predicate stating that a node `v` of `P : Mol α 0 1` reaches boundary output `0`
along directed edges of `P`. -/
inductive ReachesRoot {α : Type u} (P : Mol α 0 1) : Fin P.numNodes → Prop
  | root {p : NodeOutPort P.node} (h : P.wire (.inr p) = .inl 0) : ReachesRoot P p.1
  | step {p : NodeOutPort P.node} {q : NodeInPort P.node}
      (h : P.wire (.inr p) = .inr q) (hq : ReachesRoot P q.1) : ReachesRoot P p.1

/-- If every node of `P : Mol α 0 1` reaches boundary output `0`, then `EmbedsCore P (tensor M G)`
implies `EmbedsCore P M` (discarding any `0 → 0` garbage molecule `G`). -/
theorem embedsCore_of_tensor_garb {α : Type u} {P M : Mol α 0 1} {G : Mol α 0 0}
    (hconn : ∀ v : Fin P.numNodes, ReachesRoot P v)
    (hemb : EmbedsCore P (tensor M G)) : EmbedsCore P M := by
  rcases hemb with ⟨f, hf, hnode, hwire⟩
  have hin_left : ∀ v : Fin P.numNodes, ∃ w : Fin M.numNodes, f v = finSumFinEquiv (.inl w) := by
    intro v
    induction hconn v with
    | @root p hp =>
      obtain ⟨pM | pG, hfp⟩ := (tensorOutEquiv M G).surjective (mapOutPort f hnode p)
      · exact ⟨pM.1, (congrArg Sigma.fst hfp).symm⟩
      · exfalso
        have hw := hwire p
        rw [hp] at hw
        erw [← hfp, tensor_wire_inr_inr] at hw
        cases hgw : G.wire (.inr pG) with
        | inl o => exact Fin.elim0 o
        | inr qG =>
          rw [hgw] at hw
          cases hw
    | @step p q hpq _ ih =>
      rcases ih with ⟨w_q, hw_q⟩
      obtain ⟨pM | pG, hfp⟩ := (tensorOutEquiv M G).surjective (mapOutPort f hnode p)
      · exact ⟨pM.1, (congrArg Sigma.fst hfp).symm⟩
      · exfalso
        have hw := hwire p
        rw [hpq] at hw
        erw [← hfp, tensor_wire_inr_inr] at hw
        cases hgw : G.wire (.inr pG) with
        | inl o => exact Fin.elim0 o
        | inr qG =>
          rw [hgw] at hw
          have heq_fst : finSumFinEquiv (.inr qG.1) = f q.1 :=
            congrArg Sigma.fst (Sum.inr.inj hw)
          rw [hw_q] at heq_fst
          cases finSumFinEquiv.injective heq_fst
  let g : Fin P.numNodes → Fin M.numNodes := fun v ↦
    match h : finSumFinEquiv.symm (f v) with
    | .inl w => w
    | .inr _ => False.elim (by
        rcases hin_left v with ⟨w, hw⟩
        rw [hw, finSumFinEquiv.symm_apply_apply] at h
        cases h)
  have hfg : ∀ v, f v = finSumFinEquiv (.inl (g v)) := by
    intro v
    rcases hin_left v with ⟨w, hw⟩
    have hg : g v = w := by
      dsimp only [g]
      split
      · next w' hw' =>
        rw [hw, finSumFinEquiv.symm_apply_apply] at hw'
        exact (Sum.inl.inj hw').symm
      · next _ hw' =>
        exfalso
        rw [hw, finSumFinEquiv.symm_apply_apply] at hw'
        cases hw'
    rw [hg, hw]
  have hg_inj : Function.Injective g := fun a b hab ↦
    hf ((hfg a).trans ((congrArg (fun z ↦ finSumFinEquiv (.inl z)) hab).trans (hfg b).symm))
  have hng : ∀ v, M.node (g v) = P.node v := fun v ↦ by
    have hn := hnode v
    change tensorNode M G (f v) = P.node v at hn
    rwa [hfg v, tensorNode_inl] at hn
  refine ⟨g, hg_inj, hng, fun p ↦ ?_⟩
  have hout : mapOutPort f hnode p = tensorOutEquiv M G (.inl (mapOutPort g hng p)) :=
    sigma_fin_ext (hfg p.1) rfl
  have hw := hwire p
  erw [hout, tensor_wire_inr_inl] at hw
  cases hM : M.wire (.inr (mapOutPort g hng p)) with
  | inl oM =>
    rw [hM] at hw
    cases hP : P.wire (.inr p) with
    | inl oP =>
      rw [hP] at hw
      exact congrArg Sum.inl (Fin.ext (congrArg Fin.val (Sum.inl.inj hw)))
    | inr qP =>
      rw [hP] at hw
      cases hw
  | inr qM =>
    rw [hM] at hw
    cases hP : P.wire (.inr p) with
    | inl oP =>
      rw [hP] at hw
      cases hw
    | inr qP =>
      rw [hP] at hw
      have hqin : tensorInEquiv M G (.inl qM) = mapInPort f hnode qP := Sum.inr.inj hw
      have hfst : qM.1 = g qP.1 := by
        have h1 : finSumFinEquiv (.inl qM.1) = f qP.1 := congrArg Sigma.fst hqin
        rw [hfg qP.1] at h1
        exact Sum.inl.inj (finSumFinEquiv.injective h1)
      have hsnd : qM.2.1 = qP.2.1 := congrArg (fun z ↦ z.2.1) hqin
      exact congrArg Sum.inr (sigma_fin_ext hfst hsnd)

/-- Full equivalence `EmbedsCore P (tensor M G) ↔ EmbedsCore P M` for root-connected `P`. -/
theorem embedsCore_tensor_garb {α : Type u} {P M : Mol α 0 1} (G : Mol α 0 0)
    (hconn : ∀ v : Fin P.numNodes, ReachesRoot P v) :
    EmbedsCore P (tensor M G) ↔ EmbedsCore P M :=
  ⟨embedsCore_of_tensor_garb hconn, embedsCore_tensor_garb_right G⟩

end CoreEmbeddings

end

end Papers.arxiv_1309_6914
