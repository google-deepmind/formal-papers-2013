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
# Single-Enzyme Reduction, Beta-Redex Sites, and Wiring Helpers

This module provides single-enzyme rewriting (`EnzymeReduces`), node-counting and port-wiring
helpers, and intrinsic `β⁺`-redex and `β`-inertness predicates (`IsBetaRedexAt`, `HasBetaRedex`,
`UniqueBetaRedex`, `Mol.IsBetaInert`) for Section 3 (`concrete_machine.tex:458-580`,
`zip_list_1.jpg`–`zip_list_5.jpg`) of Marius Buliga, *Chemical concrete machine*
(`arXiv:1309.6914v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1309.6914».EnzymeReduces`: multi-step rewriting restricted to one enzyme `e`.
- `Papers.«arxiv-1309.6914».isAbsKind`, `Papers.«arxiv-1309.6914».isFanInKind`,
  `Papers.«arxiv-1309.6914».molTensorList`: node indicators and `GARB` list tensoring.
- `Papers.«arxiv-1309.6914».IsBetaRedexAt`, `Papers.«arxiv-1309.6914».HasBetaRedex`,
  `Papers.«arxiv-1309.6914».UniqueBetaRedex`, `Papers.«arxiv-1309.6914».Mol.IsBetaInert`:
  intrinsic `(abs.out 0 → app.in 0)` reaction-site characterization and `EnzymeStep .betaPlus`
  necessity (`hasBetaRedex_of_enzymeStep_betaPlus`).

## Source correspondence

- `concrete_machine.tex` (Definition 2.2, Section 3,
  `zip_list_1.jpg`–`zip_list_401.jpg`): single-enzyme availability and `β⁺` redex uniqueness
  (`arXiv:1309.6914v1`).
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section SingleEnzymeAndWiringHelpers

/-- Multi-step rewriting restricted to a single enzyme `e`, modulo `MolIso`. -/
inductive EnzymeReduces {α : Type u} {m n : ℕ} (e : Enzyme) : Mol α m n → Mol α m n → Prop
  | iso {M₁ M₂ : Mol α m n} (h : MolIso M₁ M₂) : EnzymeReduces e M₁ M₂
  | step {M₁ M₂ M₃ : Mol α m n} (h₁ : EnzymeStep e M₁ M₂) (h₂ : EnzymeReduces e M₂ M₃) :
      EnzymeReduces e M₁ M₃

namespace EnzymeReduces

/-- Reflexivity of `EnzymeReduces e`. -/
theorem refl {α : Type u} {m n : ℕ} (e : Enzyme) (M : Mol α m n) : EnzymeReduces e M M :=
  EnzymeReduces.iso (e := e) (MolIso.refl M)

/-- Embeds a single `EnzymeStep e` into `EnzymeReduces e`. -/
theorem single {α : Type u} {m n : ℕ} {e : Enzyme} {M₁ M₂ : Mol α m n}
    (h : EnzymeStep e M₁ M₂) : EnzymeReduces e M₁ M₂ := .step h (.refl e M₂)

/-- Transitivity of `EnzymeReduces e`. -/
theorem trans {α : Type u} {m n : ℕ} {e : Enzyme} {M₁ M₂ M₃ : Mol α m n}
    (h₁₂ : EnzymeReduces e M₁ M₂) (h₂₃ : EnzymeReduces e M₂ M₃) : EnzymeReduces e M₁ M₃ := by
  induction h₁₂ with
  | iso hi =>
    cases h₂₃ with
    | iso hi' => exact .iso (hi.trans hi')
    | step hm hr => exact .step (hm.congr hi (.refl _)) hr
  | step hm _ ih => exact .step hm (ih h₂₃)

/-- Left `MolIso` transport for `EnzymeReduces e`. -/
theorem congr_left {α : Type u} {m n : ℕ} {e : Enzyme} {M₁ M₁' M₂ : Mol α m n}
    (hi : MolIso M₁' M₁) (h : EnzymeReduces e M₁ M₂) : EnzymeReduces e M₁' M₂ :=
  (EnzymeReduces.iso hi).trans h

/-- Right `MolIso` transport for `EnzymeReduces e`. -/
theorem congr_right {α : Type u} {m n : ℕ} {e : Enzyme} {M₁ M₂ M₂' : Mol α m n}
    (h : EnzymeReduces e M₁ M₂) (hi : MolIso M₂ M₂') : EnzymeReduces e M₁ M₂' := h.trans (.iso hi)

/-- Congruence of `EnzymeReduces e` under boundary relabeling `relabelMol`. -/
theorem relabel {α : Type u} {m₁ m₂ n₁ n₂ : ℕ} {e : Enzyme}
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂)
    {M₁ M₂ : Mol α m₁ n₁} (h : EnzymeReduces e M₁ M₂) :
    EnzymeReduces e (relabelMol eIn eOut M₁) (relabelMol eIn eOut M₂) := by
  induction h with
  | iso hi => exact .iso (relabelMol_congr eIn eOut hi)
  | step hm _ ih => exact .step (hm.relabel eIn eOut) ih

/-- Left congruence of `EnzymeReduces e` under `tensor`. -/
theorem tensor_left {α : Type u} {m₁ n₁ m₂ n₂ : ℕ} {e : Enzyme} {M₁ M₁' : Mol α m₁ n₁}
    (M₂ : Mol α m₂ n₂) (h : EnzymeReduces e M₁ M₁') :
    EnzymeReduces e (tensor M₁ M₂) (tensor M₁' M₂) := by
  induction h with
  | iso hi => exact .iso (tensor_congr hi (.refl M₂))
  | step hm _ ih => exact .step (hm.tensor_left M₂) ih

/-- Right congruence of `EnzymeReduces e` under `tensor`. -/
theorem tensor_right {α : Type u} {m₁ n₁ m₂ n₂ : ℕ} {e : Enzyme}
    (M₁ : Mol α m₁ n₁) {M₂ M₂' : Mol α m₂ n₂} (h : EnzymeReduces e M₂ M₂') :
    EnzymeReduces e (tensor M₁ M₂) (tensor M₁ M₂') := by
  induction h with
  | iso hi => exact .iso (tensor_congr (.refl M₁) hi)
  | step hm _ ih => exact .step (hm.tensor_right M₁) ih

/-- Simultaneous congruence of `EnzymeReduces e` under `tensor`. -/
theorem tensor_both {α : Type u} {m₁ n₁ m₂ n₂ : ℕ} {e : Enzyme}
    {M₁ M₁' : Mol α m₁ n₁} {M₂ M₂' : Mol α m₂ n₂}
    (h₁ : EnzymeReduces e M₁ M₁') (h₂ : EnzymeReduces e M₂ M₂') :
    EnzymeReduces e (tensor M₁ M₂) (tensor M₁' M₂') :=
  (h₁.tensor_left M₂).trans (h₂.tensor_right M₁')

/-- Congruence of `EnzymeReduces e` under feedback wire tracing `trace k`. -/
theorem trace_wires {α : Type u} {m n : ℕ} (k : ℕ) {e : Enzyme}
    {M₁ M₂ : Mol α (m + k) (n + k)} (h : EnzymeReduces e M₁ M₂) :
    EnzymeReduces e (trace k M₁) (trace k M₂) := by
  induction h with
  | iso hi => exact .iso (trace_congr k hi)
  | step hm _ ih => exact .step (hm.trace_wires k) ih

/-- Left congruence of `EnzymeReduces e` under `comp`. -/
theorem comp_left {α : Type u} {m n p : ℕ} {e : Enzyme}
    {M₁ M₁' : Mol α m n} (M₂ : Mol α n p) (h : EnzymeReduces e M₁ M₁') :
    EnzymeReduces e (comp M₁ M₂) (comp M₁' M₂) := by
  induction h with
  | iso hi => exact .iso (comp_congr hi (.refl M₂))
  | step hm _ ih => exact .step (hm.comp_left M₂) ih

/-- Right congruence of `EnzymeReduces e` under `comp`. -/
theorem comp_right {α : Type u} {m n p : ℕ} {e : Enzyme}
    (M₁ : Mol α m n) {M₂ M₂' : Mol α n p} (h : EnzymeReduces e M₂ M₂') :
    EnzymeReduces e (comp M₁ M₂) (comp M₁ M₂') := by
  induction h with
  | iso hi => exact .iso (comp_congr (.refl M₁) hi)
  | step hm _ ih => exact .step (hm.comp_right M₁) ih

/-- Simultaneous congruence of `EnzymeReduces e` under `comp`. -/
theorem comp_both {α : Type u} {m n p : ℕ} {e : Enzyme}
    {M₁ M₁' : Mol α m n} {M₂ M₂' : Mol α n p}
    (h₁ : EnzymeReduces e M₁ M₁') (h₂ : EnzymeReduces e M₂ M₂') :
    EnzymeReduces e (comp M₁ M₂) (comp M₁' M₂') :=
  (h₁.comp_left M₂).trans (h₂.comp_right M₁')

/-- Congruence of `EnzymeReduces e` inside an arbitrary context `plug C ·`. -/
theorem plug_ctx {α : Type u} {m n a b : ℕ} {e : Enzyme}
    (C : Mol α (m + b) (n + a)) {X₁ X₂ : Mol α a b} (h : EnzymeReduces e X₁ X₂) :
    EnzymeReduces e (plug C X₁) (plug C X₂) := by
  induction h with
  | iso hi => exact .iso (plug_congr (.refl C) hi)
  | step hm _ ih => exact .step (hm.plug_ctx C) ih

/-- Lifts `EnzymeReduces e` for a forward enzyme `e` into `ForwardReduces`. -/
theorem toForwardReduces {α : Type u} {m n : ℕ} {e : Enzyme} (he : e.IsForward)
    {M₁ M₂ : Mol α m n} (h : EnzymeReduces e M₁ M₂) : ForwardReduces M₁ M₂ := by
  induction h with | iso hi => exact .iso hi | step hm _ ih => exact .step ⟨e, he, hm⟩ ih

end EnzymeReduces

/-- Boolean indicator for `.abs` nodes. -/
@[expose] def isAbsKind {α : Type u} : NodeKind α → Bool | .abs => true | _ => false

@[simp] lemma isAbsKind_abs {α : Type u} : isAbsKind (.abs : NodeKind α) = true := rfl
@[simp] lemma isAbsKind_app {α : Type u} : isAbsKind (.app : NodeKind α) = false := rfl
@[simp] lemma isAbsKind_fanOut {α : Type u} : isAbsKind (.fanOut : NodeKind α) = false := rfl
@[simp] lemma isAbsKind_fanIn {α : Type u} : isAbsKind (.fanIn : NodeKind α) = false := rfl
@[simp] lemma isAbsKind_terminal {α : Type u} : isAbsKind (.terminal : NodeKind α) = false := rfl
@[simp] lemma isAbsKind_atom {α : Type u} (a : α) (i o : ℕ) :
    isAbsKind (.atom a i o : NodeKind α) = false := rfl

/-- Boolean indicator for `.fanIn` nodes. -/
@[expose] def isFanInKind {α : Type u} : NodeKind α → Bool | .fanIn => true | _ => false

@[simp] lemma isFanInKind_abs {α : Type u} : isFanInKind (.abs : NodeKind α) = false := rfl
@[simp] lemma isFanInKind_app {α : Type u} : isFanInKind (.app : NodeKind α) = false := rfl
@[simp] lemma isFanInKind_fanOut {α : Type u} : isFanInKind (.fanOut : NodeKind α) = false := rfl
@[simp] lemma isFanInKind_fanIn {α : Type u} : isFanInKind (.fanIn : NodeKind α) = true := rfl
@[simp] lemma isFanInKind_terminal {α : Type u} : isFanInKind (.terminal : NodeKind α) = false :=
  rfl
@[simp] lemma isFanInKind_atom {α : Type u} (a : α) (i o : ℕ) :
    isFanInKind (.atom a i o : NodeKind α) = false := rfl

/-- Node count of a `tensor` decomposes additively. -/
theorem countNodes_tensor {α : Type u} {m₁ n₁ m₂ n₂ : ℕ} (pred : NodeKind α → Bool)
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) :
    (tensor M₁ M₂).countNodes pred = M₁.countNodes pred + M₂.countNodes pred := by
  let f₁ : Fin M₁.numNodes ↪ Fin (M₁.numNodes + M₂.numNodes) :=
    ⟨fun v ↦ finSumFinEquiv (.inl v), fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective h)⟩
  let f₂ : Fin M₂.numNodes ↪ Fin (M₁.numNodes + M₂.numNodes) :=
    ⟨fun v ↦ finSumFinEquiv (.inr v), fun _ _ h ↦ Sum.inr.inj (finSumFinEquiv.injective h)⟩
  let s₁ := (Finset.univ.filter fun v : Fin M₁.numNodes ↦ pred (M₁.node v) = true).map f₁
  let s₂ := (Finset.univ.filter fun v : Fin M₂.numNodes ↦ pred (M₂.node v) = true).map f₂
  have hd : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩; rcases Finset.mem_map.mp h₂ with ⟨_, _, he⟩
    cases finSumFinEquiv.injective he
  have hU : (Finset.univ.filter fun v ↦ pred (tensorNode M₁ M₂ v) = true) = s₁.disjUnion s₂ hd := by
    ext v; obtain ⟨v₁ | v₂, rfl⟩ := finSumFinEquiv.surjective v <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_disjUnion,
        Finset.mem_map, f₁, f₂, s₁, s₂, tensorNode_inl, tensorNode_inr]
    · exact ⟨fun h ↦ .inl ⟨v₁, h, rfl⟩, by
        rintro (⟨w, hw, he⟩ | ⟨w, _, he⟩)
        · exact (Sum.inl.inj (finSumFinEquiv.injective he)) ▸ hw
        · cases finSumFinEquiv.injective he⟩
    · exact ⟨fun h ↦ .inr ⟨v₂, h, rfl⟩, by
        rintro (⟨w, _, he⟩ | ⟨w, hw, he⟩)
        · cases finSumFinEquiv.injective he
        · exact (Sum.inr.inj (finSumFinEquiv.injective he)) ▸ hw⟩
  rw [Mol.countNodes_def, Mol.countNodes_def, Mol.countNodes_def]
  change (Finset.univ.filter fun v ↦ pred (tensorNode M₁ M₂ v) = true).card = _
  rw [hU, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

/-- Node count of a `1`-node molecule. -/
theorem countNodes_single {α : Type u} (pred : NodeKind α → Bool) {m n : ℕ} {M : Mol α m n}
    (h1 : M.numNodes = 1) (k : NodeKind α) (hk : M.node (Fin.cast h1.symm 0) = k) :
    M.countNodes pred = if pred k then 1 else 0 := by
  have hf : ∀ v : Fin M.numNodes, M.node v = k := fun v ↦
    (congrArg M.node (Fin.ext (by have := v.isLt; omega) : v = Fin.cast h1.symm 0)).trans hk
  rw [Mol.countNodes_def]; simp_rw [hf]; by_cases h : pred k <;> simp [h, Finset.card_univ, h1]

/-- Node count of a `0`-node molecule is `0`. -/
theorem countNodes_zero {α : Type u} {m n : ℕ} (pred : NodeKind α → Bool) {M : Mol α m n}
    (h0 : M.numNodes = 0) : M.countNodes pred = 0 := by
  rw [Mol.countNodes_def, Finset.filter_eq_empty_iff.mpr (fun v _ ↦ Fin.elim0 (Fin.cast h0 v)),
    Finset.card_empty]

/-- Node-count invariants of `e` are preserved along `EnzymeReduces e`. -/
theorem countNodes_preserved_of_enzymeReduces {α : Type u} {m n : ℕ}
    (pred : NodeKind α → Bool) {e : Enzyme} {M₁ M₂ : Mol α m n}
    (hl : (e.lhs (α := α)).countNodes pred = (e.rhs (α := α)).countNodes pred)
    (h : EnzymeReduces e M₁ M₂) : M₁.countNodes pred = M₂.countNodes pred := by
  induction h with
  | iso hi => exact MolIso.countNodes_eq pred hi
  | step hm _ ih =>
    rcases hm with ⟨C, h₁, h₂⟩
    have c1 := (MolIso.countNodes_eq pred h₁).trans (countNodes_tensor pred C e.lhs)
    have c2 := (MolIso.countNodes_eq pred h₂).trans (countNodes_tensor pred C e.rhs); omega

/-- Evaluates `(comp M₁ M₂).wire` on boundary inputs and `M₁`-node outputs. -/
theorem comp_wire_raw {α : Type u} {m n p : ℕ} (M₁ : Mol α m n) (M₂ : Mol α n p)
    (s : Fin m ⊕ NodeOutPort M₁.node) :
    (comp M₁ M₂).wire (Sum.map id (fun p₁ ↦ tensorOutEquiv M₁ M₂ (.inl p₁)) s) =
      Sum.elim (fun l ↦ Sum.elim Sum.inl (fun q₂ ↦ .inr (tensorInEquiv M₁ M₂ (.inr q₂)))
          (M₂.wire (.inl l))) (fun q₁ ↦ .inr (tensorInEquiv M₁ M₂ (.inl q₁))) (M₁.wire s) := by
  let N := relabelMol (.refl (Fin (m + n))) (finAddCommEquiv n p) (tensor M₁ M₂)
  have hc : ∀ y : Fin n ⊕ Fin p, tracePortEquiv (A := NodeInPort N.node) p n
      (.inl (finAddCommEquiv n p (finSumFinEquiv y))) =
      Sum.elim Sum.inr (fun o ↦ .inl (.inl o)) y := by
    rintro (l | o) <;> [rw [finAddCommEquiv_inl]; rw [finAddCommEquiv_inr]] <;>
      [erw [tracePortEquiv_inl_inr]; erw [tracePortEquiv_inl_inl]] <;> rfl
  have hfb : ∀ l : Fin n, traceRawWire n N (.inr l) = .inl (Sum.elim Sum.inl
      (fun q₂ ↦ .inr (tensorInEquiv M₁ M₂ (.inr q₂))) (M₂.wire (.inl l))) := fun l ↦ by
    change tracePortEquiv p n (((finAddCommEquiv n p).sumCongr (.refl _))
      ((tensor M₁ M₂).wire (.inl (finSumFinEquiv (.inr l))))) = _
    rw [tensor_wire_inl_inr]; cases M₂.wire (.inl l) with
    | inl o => exact hc (.inr o) | inr _ => rfl
  have hs : traceRawWire n N (.inl (Sum.map id (fun p₁ ↦ tensorOutEquiv M₁ M₂ (.inl p₁)) s)) =
      Sum.elim Sum.inr (fun q₁ ↦ .inl (.inr (tensorInEquiv M₁ M₂ (.inl q₁)))) (M₁.wire s) := by
    rcases s with i | p₁
    · change tracePortEquiv p n (((finAddCommEquiv n p).sumCongr (.refl _))
        ((tensor M₁ M₂).wire (.inl (finSumFinEquiv (.inl i))))) = _
      rw [tensor_wire_inl_inl]; cases M₁.wire (.inl i) with
      | inl l => exact hc (.inl l) | inr _ => rfl
    · change tracePortEquiv p n (((finAddCommEquiv n p).sumCongr (.refl _))
        ((tensor M₁ M₂).wire (.inr (tensorOutEquiv M₁ M₂ (.inl p₁))))) = _
      rw [tensor_wire_inr_inl]; cases M₁.wire (.inr p₁) with
      | inl l => exact hc (.inl l) | inr _ => rfl
  change traceEquiv (traceRawWire n N) _ = _; erw [traceEquiv_apply_eq_iff]
  cases hm : M₁.wire s <;> rw [hm] at hs; · exact .step hs (.base (hfb _))
  exact .base hs

/-- Evaluates `(comp M₁ M₂).wire` on `M₂`-node outputs. -/
theorem comp_wire_inr_inr_eq {α : Type u} {m n p : ℕ} (M₁ : Mol α m n) (M₂ : Mol α n p)
    (p₂ : NodeOutPort M₂.node) {x} (hx : M₂.wire (.inr p₂) = x) :
    (comp M₁ M₂).wire (.inr (tensorOutEquiv M₁ M₂ (.inr p₂))) =
      Sum.elim Sum.inl (fun q₂ ↦ .inr (tensorInEquiv M₁ M₂ (.inr q₂))) x := by
  let N := relabelMol (.refl (Fin (m + n))) (finAddCommEquiv n p) (tensor M₁ M₂)
  change traceEquiv (traceRawWire n N) (.inr (tensorOutEquiv M₁ M₂ (.inr p₂))) = _
  erw [traceEquiv_apply_eq_iff]; refine .base ?_
  change tracePortEquiv p n (((finAddCommEquiv n p).sumCongr (.refl _))
    ((tensor M₁ M₂).wire (.inr (tensorOutEquiv M₁ M₂ (.inr p₂))))) = _
  rw [tensor_wire_inr_inr, hx]; cases x with
  | inl o =>
    change tracePortEquiv p n (.inl (finAddCommEquiv n p (finSumFinEquiv (.inr o)))) = _
    rw [finAddCommEquiv_inr]; erw [tracePortEquiv_inl_inl]; rfl
  | inr _ => rfl

/-- Disjoint juxtaposition of two closed loop bags merges their loop counts. -/
theorem molIso_loops_tensor_loops {α : Type u} (a b : ℕ) :
    MolIso (tensor (loopsMol (α := α) a) (loopsMol b)) (loopsMol (a + b)) :=
  ⟨rfl, .refl _, fun v ↦ Fin.elim0 v,
    fun x ↦ by rcases x with i | p <;> [exact Fin.elim0 i; exact Fin.elim0 p.1]⟩

/-- Tracing the second wire of `idMol 2` yields `tensor idWire loopMol`. -/
theorem molIso_trace_idMol_two {α : Type u} :
    MolIso (trace 1 (idMol (α := α) 2)) (tensor idWire loopMol) := by
  have h0 : traceRawWire 1 (idMol (α := α) 2) (.inr 0) = .inr (0 : Fin 1) := rfl
  have hc : inPureCycle (traceRawWire 1 (idMol (α := α) 2)) 0 = true := by
    change (traceIter (traceRawWire 1 (idMol (α := α) 2)) 2 (.inr 0)).isNone = true
    have h1 : traceIter (traceRawWire 1 (idMol (α := α) 2)) 2 (.inr 0) = none := by
      calc traceIter (traceRawWire 1 (idMol (α := α) 2)) (1 + 1) (.inr 0)
          = traceIter (traceRawWire 1 (idMol (α := α) 2)) 1 (.inr 0) := by rw [traceIter_succ, h0]
        _ = traceIter (traceRawWire 1 (idMol (α := α) 2)) 0 (.inr 0) := by rw [traceIter_succ, h0]
        _ = none := rfl
    rw [h1]; rfl
  have h1 : traceLoops (traceRawWire 1 (idMol (α := α) 2)) = 1 :=
    Finset.card_eq_one.mpr ⟨0, by ext l; obtain rfl := Fin.eq_zero l; simp [hc, Fin.eq_zero]⟩
  refine ⟨by change 0 + traceLoops _ = 0 + 1; omega, .refl _, fun v ↦ Fin.elim0 v, ?_⟩
  rintro (i | p)
  · obtain rfl := Fin.eq_zero i
    have ht := (traceEquiv_apply_eq_iff (traceRawWire 1 (idMol (α := α) 2)) (.inl 0)
      (.inl (0 : Fin 1))).mpr (.base rfl)
    change ((Equiv.refl (Fin 1)).sumCongr _)
      (traceEquiv (traceRawWire 1 (idMol (α := α) 2)) (.inl (0 : Fin 1))) = _; rw [ht]; rfl
  · exact Fin.elim0 p.1

/-- Disjoint juxtaposition of a list of closed `0 → 0` molecules (`GARB`). -/
@[expose] def molTensorList {α : Type u} : List (Mol α 0 0) → Mol α 0 0
  | [] => emptyMol | G :: gs => tensor G (molTensorList gs)

@[simp] lemma molTensorList_nil {α : Type u} : (molTensorList (α := α) []) = emptyMol := rfl
@[simp] lemma molTensorList_cons {α : Type u} (G : Mol α 0 0) (gs : List (Mol α 0 0)) :
    molTensorList (G :: gs) = tensor G (molTensorList gs) := rfl

/-- `idMol 2` is isomorphic to `tensor idWire idWire`. -/
theorem molIso_idMol_two_tensor {α : Type u} :
    MolIso (idMol (α := α) 2) (tensor idWire idWire) :=
  ⟨rfl, .refl _, fun v ↦ Fin.elim0 v,
    fun x ↦ by rcases x with i | p <;> [fin_cases i <;> rfl; exact Fin.elim0 p.1]⟩

/-- Transport `MolIso` across value-preserving boundary index casts. -/
theorem relabelMol_cast_eq {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂) (hm : m₁ = m₂) (hn : n₁ = n₂)
    (h₁ : ∀ x, (e₁ x).val = x.val) (h₂ : ∀ y, (e₂ y).val = y.val) (M : Mol α m₁ n₁) :
    MolIso (relabelMol e₁ e₂ M) (hm ▸ hn ▸ M) := by
  subst hm; subst hn
  rw [show e₁ = .refl _ from Equiv.ext fun x ↦ Fin.ext (h₁ x),
    show e₂ = .refl _ from Equiv.ext fun y ↦ Fin.ext (h₂ y)]
  exact relabelMol_refl M

/-- Associativity of `tensor` across definitional `Nat.add` casts. -/
theorem molIso_tensor_assoc {α : Type u} {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) (M₃ : Mol α m₃ n₃)
    (hm : m₁ + m₂ + m₃ = m₁ + (m₂ + m₃) := by omega)
    (hn : n₁ + n₂ + n₃ = n₁ + (n₂ + n₃) := by omega) :
    MolIso (hm ▸ hn ▸ tensor (tensor M₁ M₂) M₃) (tensor M₁ (tensor M₂ M₃)) :=
  (relabelMol_cast_eq (finAddAssocEquiv m₁ m₂ m₃) (finAddAssocEquiv n₁ n₂ n₃) hm hn
    (finAddAssocEquiv_val m₁ m₂ m₃) (finAddAssocEquiv_val n₁ n₂ n₃) _).symm.trans
    (tensor_assoc M₁ M₂ M₃)

/-- Swapping the wire outputs of `tensor A idWire` yields `tensor idWire A`. -/
theorem comp_tensorA_swap {α : Type u} (A : Mol α 0 1) :
    MolIso (comp (tensor A (idWire (α := α))) swapMol) (tensor idWire A) := by
  have hs : swapMol (α := α) = permMol (finAddCommEquiv 1 1) := mol_eq_of_parts rfl
    fun x ↦ by rcases x with i | p <;> [fin_cases i <;> rfl; exact Fin.elim0 p.1]
  have hc := tensor_comm A (idWire (α := α))
  rw [show finAddCommEquiv 0 1 = .refl (Fin 1) by ext x; fin_cases x; rfl] at hc; rw [hs]
  exact (comp_permMol_right (tensor A idWire) (finAddCommEquiv 1 1)).trans hc

/-- Factors a `0 → 0` garbage molecule out of the middle of `comp E (comp (tensor M G) E2)`. -/
theorem comp_ends_garb {α : Type u} (E : Mol α 0 1) (M : Mol α 1 1) (E2 : Mol α 1 0)
    (G : Mol α 0 0) : MolIso (comp E (comp (tensor M G) E2)) (tensor (comp E (comp M E2)) G) :=
  (comp_congr (.refl E) (comp_garb_left M G E2)).trans (comp_garb_right E (comp M E2) G)

/-- Empty-list spine normal form `comp E (comp idWire E2) ≈ tensor (comp E E2) (molTensorList [])`.
-/
theorem chain_nil_iso {α : Type u} (E : Mol α 0 1) (E2 : Mol α 1 0) :
    MolIso (comp E (comp idWire E2)) (tensor (comp E E2) (molTensorList [])) :=
  (comp_congr (.refl E) (comp_id_left E2)).trans (tensor_emptyMol_right (comp E E2)).symm

/-- Absorbs a trailing `GARB` component `G` into the head of `molTensorList`. -/
theorem tensor_garb_cons {α : Type u} {m n : ℕ} (M : Mol α m n) (G : Mol α 0 0)
    (gs : List (Mol α 0 0)) :
    MolIso (tensor (tensor M (molTensorList gs)) G) (tensor M (molTensorList (G :: gs))) :=
  (tensor_garb_assoc M (molTensorList gs) G).trans (tensor_congr (.refl M) (tensor_garb_comm _ G))

/-- Sequential chain-unwinding induction helper for `EnzymeReduces`. -/
theorem chain_ends_reduces {α : Type u} {e : Enzyme}
    (wrap : Mol α 0 1 → List (Mol α 0 1 × Mol α 1 0) → Mol α 1 0 → Mol α 0 0)
    (hstep : ∀ E p xs E2,
      EnzymeStep e (wrap E (p :: xs) E2) (tensor (wrap E xs E2) (comp p.1 p.2)))
    (hnil : ∀ E E2, MolIso (wrap E [] E2) (tensor (comp E E2) (molTensorList [])))
    (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0)) (E2 : Mol α 1 0) :
    EnzymeReduces e (wrap E xs E2)
      (tensor (comp E E2) (molTensorList (xs.map fun p ↦ comp p.1 p.2))) :=
  (by
    induction xs with
    | nil => exact .iso (hnil E E2)
    | cons p _ ih =>
      exact .step (hstep E p _ E2) ((ih.tensor_left _).congr_right (tensor_garb_cons ..)) :
    EnzymeReduces e (wrap E xs E2) _)

end SingleEnzymeAndWiringHelpers

section BetaRedexAndInertness

/-- Node `u` (`.abs`, `out 0`) wires directly to node `v` (`.app`, `in 0`) in `M`. -/
@[expose] def IsBetaRedexAt {α : Type u} {m n : ℕ} (M : Mol α m n) (u v : Fin M.numNodes) : Prop :=
  ∃ (hu : M.node u = .abs) (hv : M.node v = .app),
    M.wire (.inr ⟨u, ⟨0, by simp [hu]⟩⟩) = .inr ⟨v, ⟨0, by simp [hv]⟩⟩

/-- Intrinsic predicate stating that `M` has an `(abs.out 0 → app.in 0)` redex. -/
@[expose] def HasBetaRedex {α : Type u} {m n : ℕ} (M : Mol α m n) : Prop :=
  ∃ (u v : Fin M.numNodes) (hu : M.node u = .abs) (hv : M.node v = .app),
    M.wire (.inr ⟨u, ⟨0, by simp [hu]⟩⟩) = .inr ⟨v, ⟨0, by simp [hv]⟩⟩

/-- `M` has a unique `(abs.out 0 → app.in 0)` reaction site. -/
@[expose] def UniqueBetaRedex {α : Type u} {m n : ℕ} (M : Mol α m n) : Prop :=
  ∃! p : Fin M.numNodes × Fin M.numNodes, IsBetaRedexAt M p.1 p.2

/-- A molecule is `β`-inert if it contains no `.abs` and no `.app` nodes. -/
@[expose] def Mol.IsBetaInert {α : Type u} {m n : ℕ} (M : Mol α m n) : Prop :=
  ∀ v : Fin M.numNodes, M.node v ≠ .abs ∧ M.node v ≠ .app

/-- Every `atomNode` (`"other molecule"`) is `β`-inert. -/
theorem atomNode_isBetaInert {α : Type u} (a : α) (i o : ℕ) : (atomNode a i o).IsBetaInert :=
  fun _ ↦ ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩

/-- Every `0`-node molecule is `β`-inert. -/
theorem isBetaInert_of_zero_nodes {α : Type u} {m n : ℕ} {M : Mol α m n} (h0 : M.numNodes = 0) :
    M.IsBetaInert := fun v ↦ Fin.elim0 (Fin.cast h0 v)

/-- `fanInNode` is `β`-inert. -/
theorem fanInNode_isBetaInert {α : Type u} : (fanInNode (α := α)).IsBetaInert :=
  fun _ ↦ ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩

/-- `fanOutNode` is `β`-inert. -/
theorem fanOutNode_isBetaInert {α : Type u} : (fanOutNode (α := α)).IsBetaInert :=
  fun _ ↦ ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩

/-- `Mol.IsBetaInert` is preserved by `comp`. -/
theorem comp_isBetaInert {α : Type u} {m n p : ℕ} {M₁ : Mol α m n} {M₂ : Mol α n p}
    (h₁ : M₁.IsBetaInert) (h₂ : M₂.IsBetaInert) : (comp M₁ M₂).IsBetaInert := fun v ↦ by
  obtain ⟨v₁ | v₂, rfl⟩ := finSumFinEquiv.surjective v
  · change tensorNode M₁ M₂ _ ≠ _ ∧ tensorNode M₁ M₂ _ ≠ _; rw [tensorNode_inl]; exact h₁ v₁
  · change tensorNode M₁ M₂ _ ≠ _ ∧ tensorNode M₁ M₂ _ ≠ _; rw [tensorNode_inr]; exact h₂ v₂

/-- `Mol.IsBetaInert` is preserved by `tensor`. -/
theorem tensor_isBetaInert {α : Type u} {m₁ n₁ m₂ n₂ : ℕ} {M₁ : Mol α m₁ n₁} {M₂ : Mol α m₂ n₂}
    (h₁ : M₁.IsBetaInert) (h₂ : M₂.IsBetaInert) : (tensor M₁ M₂).IsBetaInert := fun v ↦ by
  obtain ⟨v₁ | v₂, rfl⟩ := finSumFinEquiv.surjective v
  · rw [tensor_node, tensorNode_inl]; exact h₁ v₁
  · rw [tensor_node, tensorNode_inr]; exact h₂ v₂

/-- Any `β`-inert molecule has no `β⁺` redex. -/
theorem not_hasBetaRedex_of_isBetaInert {α : Type u} {m n : ℕ} {M : Mol α m n}
    (h : M.IsBetaInert) : ¬ HasBetaRedex M := by rintro ⟨u, _, hu, _⟩; exact (h u).1 hu

private lemma isBetaRedexAt_map_molIso {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n}
    {σ : Fin M₁.numNodes ≃ Fin M₂.numNodes} (hn : ∀ v, M₂.node (σ v) = M₁.node v)
    (hw : ∀ x, ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hn)) (M₁.wire x) =
      M₂.wire (((Equiv.refl (Fin m)).sumCongr (nodeOutEquiv σ hn)) x))
    {u v : Fin M₁.numNodes} (h : IsBetaRedexAt M₁ u v) : IsBetaRedexAt M₂ (σ u) (σ v) := by
  rcases h with ⟨hu, hv, hwire⟩; refine ⟨(hn u).trans hu, (hn v).trans hv, ?_⟩
  have hσ := hw (.inr ⟨u, ⟨0, by simp [hu]⟩⟩)
  have h1 : nodeOutEquiv σ hn ⟨u, ⟨0, by simp [hu]⟩⟩ =
      ⟨σ u, ⟨0, by simp [(hn u).trans hu]⟩⟩ := sigma_fin_ext rfl rfl
  have h2 : nodeInEquiv σ hn ⟨v, ⟨0, by simp [hv]⟩⟩ =
      ⟨σ v, ⟨0, by simp [(hn v).trans hv]⟩⟩ := sigma_fin_ext rfl rfl
  change ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hn))
      (M₁.wire (.inr ⟨u, ⟨0, by simp [hu]⟩⟩)) =
      M₂.wire (.inr (nodeOutEquiv σ hn ⟨u, ⟨0, by simp [hu]⟩⟩)) at hσ
  rw [hwire, h1] at hσ; change Sum.inr (nodeInEquiv σ hn ⟨v, ⟨0, by simp [hv]⟩⟩) = _ at hσ
  rw [h2] at hσ; exact hσ.symm

/-- `HasBetaRedex` is invariant under `MolIso`. -/
theorem HasBetaRedex.of_molIso {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n}
    (h : HasBetaRedex M₁) (hiso : MolIso M₁ M₂) : HasBetaRedex M₂ := by
  rcases h with ⟨u, v, hu, hv, hw⟩; rcases hiso with ⟨_, σ, hn, hw'⟩
  rcases isBetaRedexAt_map_molIso hn hw' ⟨hu, hv, hw⟩ with ⟨hu', hv', hw''⟩
  exact ⟨σ u, σ v, hu', hv', hw''⟩

/-- `UniqueBetaRedex` is invariant under `MolIso`. -/
theorem UniqueBetaRedex.of_molIso {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n}
    (h : UniqueBetaRedex M₁) (hiso : MolIso M₁ M₂) : UniqueBetaRedex M₂ := by
  rcases hiso.symm with ⟨_, τ, hn', hw'⟩; rcases hiso with ⟨_, σ, hn, hw⟩
  rcases h with ⟨⟨u₀, v₀⟩, h₀, huniq⟩; have h₁ := isBetaRedexAt_map_molIso hn hw h₀
  refine ⟨(σ u₀, σ v₀), h₁, fun ⟨u, v⟩ huv ↦ ?_⟩
  have ha := huniq (τ (σ u₀), τ (σ v₀)) (isBetaRedexAt_map_molIso hn' hw' h₁)
  have hb := huniq (τ u, τ v) (isBetaRedexAt_map_molIso hn' hw' huv)
  exact Prod.ext (τ.injective ((congrArg Prod.fst hb).trans (congrArg Prod.fst ha).symm))
    (τ.injective ((congrArg Prod.snd hb).trans (congrArg Prod.snd ha).symm))

/-- `betaLHS` has a unique `β⁺` redex (`(abs.out 0 → app.in 0)`). -/
theorem uniqueBetaRedex_betaLHS {α : Type u} : UniqueBetaRedex (betaLHS (α := α)) := by
  let A := relabelMol (.refl (Fin 2)) (relabelRight 1 (finAddCommEquiv 1 1))
    (tensor (absNode (α := α)) idWire)
  let B : Mol α 3 2 := tensor (appNode (α := α)) idWire; let z : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  let u₀ : Fin (betaLHS (α := α)).numNodes := finSumFinEquiv (.inl (finSumFinEquiv (.inl z)))
  let v₀ : Fin (betaLHS (α := α)).numNodes := finSumFinEquiv (.inr (finSumFinEquiv (.inl z)))
  have hp : A.wire (.inr ⟨finSumFinEquiv (.inl z), ⟨0, Nat.zero_lt_two⟩⟩) = .inl 0 := by
    change ((relabelRight 1 (finAddCommEquiv 1 1)).sumCongr (.refl _))
      ((tensor (absNode (α := α)) idWire).wire
        (.inr (tensorOutEquiv absNode idWire (.inl ⟨z, ⟨0, Nat.zero_lt_two⟩⟩)))) = .inl 0
    rw [tensor_wire_inr_inl]; rfl
  have hq : B.wire (.inl (0 : Fin 3)) = .inr ⟨finSumFinEquiv (.inl z), ⟨0, Nat.zero_lt_two⟩⟩ := by
    change B.wire (.inl (finSumFinEquiv (m := 2) (n := 1) (.inl 0))) = _
    rw [tensor_wire_inl_inl]; exact congrArg Sum.inr (sigma_fin_ext rfl rfl)
  refine ⟨(u₀, v₀), ⟨rfl, rfl, ?_⟩, fun ⟨u, v⟩ ⟨hu, hv, _⟩ ↦ ?_⟩
  · have hs := comp_wire_raw A B (.inr ⟨finSumFinEquiv (.inl z), ⟨0, Nat.zero_lt_two⟩⟩)
    rw [hp, Sum.elim_inl, hq] at hs
    exact (congrArg (comp A B).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
      (hs.trans (congrArg Sum.inr (sigma_fin_ext rfl rfl)))
  · have hnd : ∀ w : Fin (betaLHS (α := α)).numNodes, w = u₀ ∨ w = v₀ := fun w ↦ by
      obtain ⟨w₁ | w₂, rfl⟩ := finSumFinEquiv.surjective w <;>
        obtain ⟨a | e, rfl⟩ := finSumFinEquiv.surjective ‹_›
      · exact .inl (congrArg (fun x ↦ finSumFinEquiv (.inl (finSumFinEquiv (.inl x))))
          (Fin.eq_zero a))
      · exact Fin.elim0 e
      · exact .inr (congrArg (fun x ↦ finSumFinEquiv (.inr (finSumFinEquiv (.inl x))))
          (Fin.eq_zero a))
      · exact Fin.elim0 e
    rcases hnd u with rfl | rfl <;> rcases hnd v with rfl | rfl
    · cases hv
    · rfl
    · cases hu
    · cases hu

/-- `betaLHS` has a `β⁺` redex. -/
theorem hasBetaRedex_betaLHS {α : Type u} : HasBetaRedex (betaLHS (α := α)) :=
  let ⟨⟨u, v⟩, ⟨hu, hv, hw⟩, _⟩ := uniqueBetaRedex_betaLHS (α := α); ⟨u, v, hu, hv, hw⟩

/-- Plugging a molecule `L` containing a `β⁺` redex into any context `C` yields a `β⁺` redex. -/
theorem hasBetaRedex_plug_right {α : Type u} {m n a b : ℕ} (C : Mol α (m + b) (n + a))
    {L : Mol α a b} (h : HasBetaRedex L) : HasBetaRedex (plug C L) := by
  rcases h with ⟨uL, vL, huL, hvL, hwL⟩
  refine ⟨_, _, (tensorNode_inr C L uL).trans huL, (tensorNode_inr C L vL).trans hvL, ?_⟩
  have hp : (plug C L).wire (.inr (tensorOutEquiv C L (.inr ⟨uL, ⟨0, by simp [huL]⟩⟩))) =
      .inr (tensorInEquiv C L (.inr ⟨vL, ⟨0, by simp [hvL]⟩⟩)) := by
    let M := relabelMol (plugInEquiv m a b) (finAddAssocEquiv n a b) (tensor C L)
    refine (traceEquiv_apply_eq_iff (traceRawWire (a + b) M) _ _).mpr (.base ?_)
    change tracePortEquiv n (a + b) (((finAddAssocEquiv n a b).sumCongr (.refl _))
      ((tensor C L).wire (.inr (tensorOutEquiv C L (.inr ⟨uL, ⟨0, by simp [huL]⟩⟩))))) = _
    rw [tensor_wire_inr_inr, hwL]; rfl
  exact (congrArg (plug C L).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
    (hp.trans (congrArg Sum.inr (sigma_fin_ext rfl rfl)))

/-- Every `EnzymeStep .betaPlus` reaction requires an intrinsic `(abs.out 0 → app.in 0)` redex. -/
theorem hasBetaRedex_of_enzymeStep_betaPlus {α : Type u} {m n : ℕ} {M M' : Mol α m n}
    (h : EnzymeStep Enzyme.betaPlus M M') : HasBetaRedex M := by
  rcases h with ⟨C, h₁, _⟩
  exact (hasBetaRedex_plug_right C hasBetaRedex_betaLHS).of_molIso h₁.symm

/-- Absence of a `β⁺` redex forbids any `EnzymeStep .betaPlus` transition. -/
theorem no_enzymeStep_betaPlus_of_not_hasBetaRedex {α : Type u} {m n : ℕ} {M : Mol α m n}
    (h : ¬ HasBetaRedex M) (M2 : Mol α m n) : ¬ EnzymeStep Enzyme.betaPlus M M2 :=
  fun hs ↦ h (hasBetaRedex_of_enzymeStep_betaPlus (M' := M2) hs)

/-- Matches an incoming port `0` inside `tensorNode M₁ M₂` to its summand. -/
theorem tensorIn_sum_eq {α : Type u} {m₁ n₁ m₂ n₂ k : ℕ}
    {M₁ : Mol α m₁ n₁} {M₂ : Mol α m₂ n₂} {v : Fin (M₁.numNodes + M₂.numNodes)}
    {hv : 0 < (tensorNode M₁ M₂ v).inArity} :
    (∀ q₁ : NodeInPort M₁.node, (Sum.inr (tensorInEquiv M₁ M₂ (.inl q₁)) : Fin k ⊕ _) =
      .inr ⟨v, ⟨0, hv⟩⟩ → ∃ v₁, v = finSumFinEquiv (.inl v₁) ∧ q₁.1 = v₁ ∧ q₁.2.1 = 0) ∧
    (∀ q₂ : NodeInPort M₂.node, (Sum.inr (tensorInEquiv M₁ M₂ (.inr q₂)) : Fin k ⊕ _) =
      .inr ⟨v, ⟨0, hv⟩⟩ → ∃ v₂, v = finSumFinEquiv (.inr v₂) ∧ q₂.1 = v₂ ∧ q₂.2.1 = 0) := by
  obtain ⟨v₁ | v₂, rfl⟩ := finSumFinEquiv.surjective v <;> refine ⟨fun q₁ h ↦ ?_, fun q₂ h ↦ ?_⟩
  · exact ⟨v₁, rfl, Sum.inl.inj (finSumFinEquiv.injective (congrArg Sigma.fst (Sum.inr.inj h))),
      congrArg (·.2.1) (Sum.inr.inj h)⟩
  · exact absurd (finSumFinEquiv.injective (congrArg Sigma.fst (Sum.inr.inj h))) (by simp)
  · exact absurd (finSumFinEquiv.injective (congrArg Sigma.fst (Sum.inr.inj h))) (by simp)
  · exact ⟨v₂, rfl, Sum.inr.inj (finSumFinEquiv.injective (congrArg Sigma.fst (Sum.inr.inj h))),
      congrArg (·.2.1) (Sum.inr.inj h)⟩

/-- Case decomposition of `IsBetaRedexAt (comp M₁ M₂)`. -/
theorem isBetaRedexAt_comp_elim {α : Type u} {m n p : ℕ}
    {M₁ : Mol α m n} {M₂ : Mol α n p} {u v : Fin (comp M₁ M₂).numNodes}
    (h : IsBetaRedexAt (comp M₁ M₂) u v) :
    (∃ u₁ v₁, u = finSumFinEquiv (.inl u₁) ∧ v = finSumFinEquiv (.inl v₁) ∧
      IsBetaRedexAt M₁ u₁ v₁) ∨
    (∃ u₂ v₂, u = finSumFinEquiv (.inr u₂) ∧ v = finSumFinEquiv (.inr v₂) ∧
      IsBetaRedexAt M₂ u₂ v₂) ∨
    (∃ u₁ v₂, ∃ hu₁ : M₁.node u₁ = .abs, ∃ hv₂ : M₂.node v₂ = .app, ∃ l : Fin n,
      u = finSumFinEquiv (.inl u₁) ∧ v = finSumFinEquiv (.inr v₂) ∧
      M₁.wire (.inr ⟨u₁, ⟨0, by simp [hu₁]⟩⟩) = .inl l ∧
      M₂.wire (.inl l) = .inr ⟨v₂, ⟨0, by simp [hv₂]⟩⟩) := by
  rcases h with ⟨hu, hv, hw⟩; obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
  · have hu₁ : M₁.node u₁ = .abs := (tensorNode_inl M₁ M₂ u₁).symm.trans hu
    have h0' : 0 < ((comp M₁ M₂).node (finSumFinEquiv (.inl u₁))).outArity := by
      change 0 < (tensorNode M₁ M₂ (finSumFinEquiv (.inl u₁))).outArity
      rw [tensorNode_inl, hu₁]; exact Nat.zero_lt_two
    have hEq : (⟨finSumFinEquiv (.inl u₁), ⟨0, h0'⟩⟩ : NodeOutPort (comp M₁ M₂).node) =
        tensorOutEquiv M₁ M₂ (.inl ⟨u₁, ⟨0, by simp [hu₁]⟩⟩) := sigma_fin_ext rfl rfl
    have hw' := (congrArg (fun x ↦ (comp M₁ M₂).wire (.inr x)) hEq).symm.trans
      ((congrArg (comp M₁ M₂).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans hw)
    have hraw := comp_wire_raw M₁ M₂ (.inr ⟨u₁, ⟨0, by simp [hu₁]⟩⟩)
    cases hm : M₁.wire (.inr ⟨u₁, ⟨0, by simp [hu₁]⟩⟩) with
    | inr q₁ =>
      rw [hm] at hraw
      rcases (tensorIn_sum_eq.1 q₁ (hraw.symm.trans hw')) with ⟨v₁, rfl, h1, h2⟩
      exact .inl ⟨u₁, v₁, rfl, rfl, hu₁, (tensorNode_inl M₁ M₂ v₁).symm.trans hv,
        hm.trans (congrArg Sum.inr (sigma_fin_ext h1 h2))⟩
    | inl l =>
      rw [hm, Sum.elim_inl] at hraw; have heq := hraw.symm.trans hw'
      cases hm2 : M₂.wire (.inl l) with
      | inl _ => rw [hm2] at heq; cases heq
      | inr q₂ =>
        rw [hm2] at heq; rcases (tensorIn_sum_eq.2 q₂ heq) with ⟨v₂, rfl, h1, h2⟩
        exact .inr (.inr ⟨u₁, v₂, hu₁, (tensorNode_inr M₁ M₂ v₂).symm.trans hv, l, rfl, rfl, hm,
          hm2.trans (congrArg Sum.inr (sigma_fin_ext h1 h2))⟩)
  · have hu₂ : M₂.node u₂ = .abs := (tensorNode_inr M₁ M₂ u₂).symm.trans hu
    have h0' : 0 < ((comp M₁ M₂).node (finSumFinEquiv (.inr u₂))).outArity := by
      change 0 < (tensorNode M₁ M₂ (finSumFinEquiv (.inr u₂))).outArity
      rw [tensorNode_inr, hu₂]; exact Nat.zero_lt_two
    have hEq : (⟨finSumFinEquiv (.inr u₂), ⟨0, h0'⟩⟩ : NodeOutPort (comp M₁ M₂).node) =
        tensorOutEquiv M₁ M₂ (.inr ⟨u₂, ⟨0, by simp [hu₂]⟩⟩) := sigma_fin_ext rfl rfl
    have hw' := (congrArg (fun x ↦ (comp M₁ M₂).wire (.inr x)) hEq).symm.trans
      ((congrArg (comp M₁ M₂).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans hw)
    cases hm : M₂.wire (.inr ⟨u₂, ⟨0, by simp [hu₂]⟩⟩) with
    | inl _ => cases (comp_wire_inr_inr_eq M₁ M₂ _ hm).symm.trans hw'
    | inr q₂ =>
      rcases (tensorIn_sum_eq.2 q₂ ((comp_wire_inr_inr_eq M₁ M₂ _ hm).symm.trans hw')) with
        ⟨v₂, rfl, h1, h2⟩
      exact .inr (.inl ⟨u₂, v₂, rfl, rfl, hu₂, (tensorNode_inr M₁ M₂ v₂).symm.trans hv,
        hm.trans (congrArg Sum.inr (sigma_fin_ext h1 h2))⟩)

/-- Lifts a `β⁺` redex into the left factor of `comp`. -/
theorem isBetaRedexAt_comp_inl {α : Type u} {m n p : ℕ} (M₁ : Mol α m n) (M₂ : Mol α n p)
    {u₁ v₁ : Fin M₁.numNodes} (h : IsBetaRedexAt M₁ u₁ v₁) :
    IsBetaRedexAt (comp M₁ M₂) (finSumFinEquiv (.inl u₁)) (finSumFinEquiv (.inl v₁)) := by
  rcases h with ⟨hu₁, hv₁, hw₁⟩
  refine ⟨(tensorNode_inl M₁ M₂ u₁).trans hu₁, (tensorNode_inl M₁ M₂ v₁).trans hv₁, ?_⟩
  have hraw := comp_wire_raw M₁ M₂ (.inr ⟨u₁, ⟨0, by simp [hu₁]⟩⟩)
  rw [hw₁] at hraw
  exact (congrArg (comp M₁ M₂).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
    (hraw.trans (congrArg Sum.inr (sigma_fin_ext rfl rfl)))

/-- Lifts a `β⁺` redex into the right factor of `comp`. -/
theorem isBetaRedexAt_comp_inr {α : Type u} {m n p : ℕ} (M₁ : Mol α m n) (M₂ : Mol α n p)
    {u₂ v₂ : Fin M₂.numNodes} (h : IsBetaRedexAt M₂ u₂ v₂) :
    IsBetaRedexAt (comp M₁ M₂) (finSumFinEquiv (.inr u₂)) (finSumFinEquiv (.inr v₂)) := by
  rcases h with ⟨hu₂, hv₂, hw₂⟩
  refine ⟨(tensorNode_inr M₁ M₂ u₂).trans hu₂, (tensorNode_inr M₁ M₂ v₂).trans hv₂, ?_⟩
  exact (congrArg (comp M₁ M₂).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
    ((comp_wire_inr_inr_eq M₁ M₂ _ hw₂).trans (congrArg Sum.inr (sigma_fin_ext rfl rfl)))

/-- Eliminates `IsBetaRedexAt (tensor M₁ M₂)` when `M₂` is `β`-inert. -/
theorem isBetaRedexAt_tensor_inl_elim {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    {M₁ : Mol α m₁ n₁} {M₂ : Mol α m₂ n₂} (hM₂ : M₂.IsBetaInert)
    {u v : Fin (tensor M₁ M₂).numNodes} (h : IsBetaRedexAt (tensor M₁ M₂) u v) :
    ∃ u₁ v₁, u = finSumFinEquiv (.inl u₁) ∧ v = finSumFinEquiv (.inl v₁) ∧
      IsBetaRedexAt M₁ u₁ v₁ := by
  rcases h with ⟨hu, hv, hw⟩; obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
  · have hu₁ : M₁.node u₁ = .abs := (tensorNode_inl M₁ M₂ u₁).symm.trans hu
    have h0' : 0 < ((tensor M₁ M₂).node (finSumFinEquiv (.inl u₁))).outArity := by
      rw [tensor_node, tensorNode_inl, hu₁]; exact Nat.zero_lt_two
    have hEq : (⟨finSumFinEquiv (.inl u₁), ⟨0, h0'⟩⟩ : NodeOutPort (tensor M₁ M₂).node) =
        tensorOutEquiv M₁ M₂ (.inl ⟨u₁, ⟨0, by simp [hu₁]⟩⟩) := sigma_fin_ext rfl rfl
    have hw' := (congrArg (fun x ↦ (tensor M₁ M₂).wire (.inr x)) hEq).symm.trans
      ((congrArg (tensor M₁ M₂).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans hw)
    rw [tensor_wire_inr_inl] at hw'
    cases hm : M₁.wire (.inr ⟨u₁, ⟨0, by simp [hu₁]⟩⟩) with
    | inl _ => rw [hm] at hw'; cases hw'
    | inr q₁ =>
      rw [hm] at hw'; rcases (tensorIn_sum_eq.1 q₁ hw') with ⟨v₁, rfl, h1, h2⟩
      exact ⟨u₁, v₁, rfl, rfl, hu₁, (tensorNode_inl M₁ M₂ v₁).symm.trans hv,
        hm.trans (congrArg Sum.inr (sigma_fin_ext h1 h2))⟩
  · exact absurd ((tensorNode_inr M₁ M₂ u₂).symm.trans hu) (hM₂ u₂).1

/-- Lifts a `β⁺` redex into the left factor of `tensor`. -/
theorem isBetaRedexAt_tensor_inl {α : Type u} {m₁ n₁ m₂ n₂ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) {u₁ v₁ : Fin M₁.numNodes}
    (h : IsBetaRedexAt M₁ u₁ v₁) :
    IsBetaRedexAt (tensor M₁ M₂) (finSumFinEquiv (.inl u₁)) (finSumFinEquiv (.inl v₁)) := by
  rcases h with ⟨hu₁, hv₁, hw₁⟩
  refine ⟨(tensorNode_inl M₁ M₂ u₁).trans hu₁, (tensorNode_inl M₁ M₂ v₁).trans hv₁, ?_⟩
  have hw0 : (tensor M₁ M₂).wire (.inr (tensorOutEquiv M₁ M₂ (.inl ⟨u₁, ⟨0, by simp [hu₁]⟩⟩))) =
      .inr (tensorInEquiv M₁ M₂ (.inl ⟨v₁, ⟨0, by simp [hv₁]⟩⟩)) := by
    rw [tensor_wire_inr_inl M₁ M₂ _, hw₁]
  exact (congrArg (tensor M₁ M₂).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
    (hw0.trans (congrArg Sum.inr (sigma_fin_ext rfl rfl)))

/-- Any `β⁺` redex in `comp E (comp M E')` with `β`-inert ends `E, E'` lies inside `M`. -/
theorem isBetaRedexAt_comp_inert_ends {α : Type u} {m n p q : ℕ}
    {E : Mol α m n} {M : Mol α n p} {E' : Mol α p q}
    (hE : E.IsBetaInert) (hE' : E'.IsBetaInert) {u v : Fin (comp E (comp M E')).numNodes}
    (h : IsBetaRedexAt (comp E (comp M E')) u v) :
    ∃ uM vM, u = finSumFinEquiv (.inr (finSumFinEquiv (.inl uM))) ∧
      v = finSumFinEquiv (.inr (finSumFinEquiv (.inl vM))) ∧ IsBetaRedexAt M uM vM := by
  rcases isBetaRedexAt_comp_elim h with
    ⟨u₁, _, _, _, hu₁, _⟩ | ⟨_, _, rfl, rfl, h2⟩ | ⟨u₁, _, hu₁, _⟩
  · exact absurd hu₁ (hE u₁).1
  · rcases isBetaRedexAt_comp_elim h2 with
      ⟨uM, vM, rfl, rfl, hM⟩ | ⟨_, v₂, _, _, _, hv₂, _⟩ | ⟨_, v₂, _, hv₂, _⟩
    · exact ⟨uM, vM, rfl, rfl, hM⟩
    · exact absurd hv₂ (hE' v₂).2
    · exact absurd hv₂ (hE' v₂).2
  · exact absurd hu₁ (hE u₁).1

/-- Preserves `UniqueBetaRedex` across `β`-inert outer components `E, E'`. -/
theorem uniqueBetaRedex_comp_inert_ends {α : Type u} {m n p q : ℕ}
    {E : Mol α m n} {M : Mol α n p} {E' : Mol α p q}
    (hE : E.IsBetaInert) (hE' : E'.IsBetaInert) (hM : UniqueBetaRedex M) :
    UniqueBetaRedex (comp E (comp M E')) := by
  rcases hM with ⟨⟨u₀, v₀⟩, hred₀, huniq⟩
  let f : Fin M.numNodes → Fin (comp E (comp M E')).numNodes :=
    fun w ↦ finSumFinEquiv (.inr (finSumFinEquiv (.inl w)))
  refine ⟨(f u₀, f v₀), isBetaRedexAt_comp_inr E _ (isBetaRedexAt_comp_inl M E' hred₀), ?_⟩
  rintro ⟨u, v⟩ huv; rcases isBetaRedexAt_comp_inert_ends hE hE' huv with ⟨uM, vM, rfl, rfl, hM'⟩
  have he := huniq (uM, vM) hM'
  exact Prod.ext (congrArg f (congrArg Prod.fst he)) (congrArg f (congrArg Prod.snd he))

/-- Preserves absence of `β⁺` redexes across `β`-inert outer components `E, E'`. -/
theorem not_hasBetaRedex_comp_inert_ends {α : Type u} {m n p q : ℕ}
    {E : Mol α m n} {M : Mol α n p} {E' : Mol α p q}
    (hE : E.IsBetaInert) (hE' : E'.IsBetaInert) (hM : ¬ HasBetaRedex M) :
    ¬ HasBetaRedex (comp E (comp M E')) := by
  rintro ⟨u, v, hu, hv, hw⟩
  rcases isBetaRedexAt_comp_inert_ends hE hE' ⟨hu, hv, hw⟩ with ⟨uM, vM, _, _, huM, hvM, hwM⟩
  exact hM ⟨uM, vM, huM, hvM, hwM⟩

end BetaRedexAndInertness

end

end Papers.arxiv_1309_6914
