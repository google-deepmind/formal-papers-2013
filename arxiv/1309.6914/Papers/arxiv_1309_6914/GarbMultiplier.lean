module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.BCKWReductions

import Papers.arxiv_1309_6914.ZipperRedex

/-!
# Reduced Combinator Molecule `bGarb` Is Not a Multiplier

Defines `bGarb := tensor kMol (comp kMol terminalNode)` (`K K K ↠ bGarb` via
`kMol_forwardReduces_garb`) and proves `not_isMultiplier_bGarb`: `bGarb ∈ IsCombinatorMol`
(Definition 4.1, `concrete_machine.tex:600-614`) is not a literal multiplier under `ForwardReduces`.
From `comp bGarb fanOutNode : Mol α 0 2`, `GarbMultiplierInv` preserves: zero `.app` nodes;
at most one `.fanOut` node; `.fanOut`-acyclicity along `MainReach`; and
`M.countNodes isAbsKind + absAboveFanOut M ≤ 6` (whereas `tensor bGarb bGarb` has `8` `.abs` nodes).
-/

namespace Papers.arxiv_1309_6914

public section

universe u

/-- A reduced combinator molecule retaining a disconnected `GARB` component
(`K K K ↠ tensor K (comp K ⊥)`), belonging to `IsCombinatorMol` (Definition 4.1) but failing
literal `IsMultiplier`. -/
@[expose] def bGarb {α : Type u} : Mol α 0 1 :=
  tensor kMol (comp kMol terminalNode)

private def isAppKind {α : Type u} : NodeKind α → Bool | .app => true | _ => false
private def isFanOutKind {α : Type u} : NodeKind α → Bool | .fanOut => true | _ => false

private lemma isFanOutKind_eq_false {α : Type u} {k : NodeKind α} (h : k ≠ .fanOut) :
    isFanOutKind k = false := by cases k <;> first | rfl | exact absurd rfl h

private lemma countNodes_comp' {α : Type u} {m n p : ℕ} (pred : NodeKind α → Bool)
    (M₁ : Mol α m n) (M₂ : Mol α n p) :
    (comp M₁ M₂).countNodes pred = M₁.countNodes pred + M₂.countNodes pred :=
  countNodes_tensor pred M₁ M₂
private lemma countNodes_plug' {α : Type u} {m n a b : ℕ} (pred : NodeKind α → Bool)
    (C : Mol α (m + b) (n + a)) (X : Mol α a b) :
    (plug C X).countNodes pred = C.countNodes pred + X.countNodes pred :=
  countNodes_tensor pred C X

private lemma countNodes_fanOutNode {α : Type u} (pred : NodeKind α → Bool) :
    (fanOutNode (α := α)).countNodes pred = if pred .fanOut then 1 else 0 :=
  countNodes_single pred (rfl : (fanOutNode (α := α)).numNodes = 1) .fanOut rfl
private lemma countNodes_fanInNode {α : Type u} (pred : NodeKind α → Bool) :
    (fanInNode (α := α)).countNodes pred = if pred .fanIn then 1 else 0 :=
  countNodes_single pred (rfl : (fanInNode (α := α)).numNodes = 1) .fanIn rfl
private lemma countNodes_absNode {α : Type u} (pred : NodeKind α → Bool) :
    (absNode (α := α)).countNodes pred = if pred .abs then 1 else 0 :=
  countNodes_single pred (rfl : (absNode (α := α)).numNodes = 1) .abs rfl
private lemma countNodes_terminalNode {α : Type u} (pred : NodeKind α → Bool) :
    (terminalNode (α := α)).countNodes pred = if pred .terminal then 1 else 0 :=
  countNodes_single pred (rfl : (terminalNode (α := α)).numNodes = 1) .terminal rfl

private def plugInLEmb {α : Type u} {a b : ℕ} (C : Mol α (0 + b) (2 + a)) (X : Mol α a b) :
    Fin C.numNodes ↪ Fin (plug C X).numNodes :=
  ⟨fun w ↦ finSumFinEquiv (.inl w), fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective h)⟩

private lemma countNodes_kMol {α : Type u} (pred : NodeKind α → Bool) :
    (kMol (α := α)).countNodes pred =
      (if pred .abs then 1 else 0) + (if pred .terminal then 1 else 0) +
        (if pred .abs then 1 else 0) := by
  change (comp (comp (absNode (α := α)) (tensor idWire terminalNode))
    absNode).countNodes pred = _
  rw [countNodes_comp', countNodes_comp', countNodes_tensor, countNodes_absNode,
    countNodes_zero _ rfl, countNodes_terminalNode, Nat.zero_add]

private lemma countNodes_bGarb {α : Type u} (pred : NodeKind α → Bool) :
    (bGarb (α := α)).countNodes pred =
      (kMol (α := α)).countNodes pred +
        ((kMol (α := α)).countNodes pred + (if pred .terminal then 1 else 0)) := by
  change (tensor (kMol (α := α)) (comp kMol terminalNode)).countNodes pred = _
  rw [countNodes_tensor, countNodes_comp', countNodes_terminalNode]

private def MainStep {α : Type u} (M : Mol α 0 2) (u v : Fin M.numNodes) : Prop :=
  (M.node u = .abs ∧
    ∃ h : 0 < (M.node u).outArity, ∃ q, M.wire (.inr ⟨u, ⟨0, h⟩⟩) = .inr q ∧ q.1 = v) ∨
  (M.node u = .fanOut ∧
    ∃ j : Fin (M.node u).outArity, ∃ q, M.wire (.inr ⟨u, j⟩) = .inr q ∧ q.1 = v)

private abbrev MainReach {α : Type u} (M : Mol α 0 2) :
    Fin M.numNodes → Fin M.numNodes → Prop := Relation.ReflTransGen (MainStep M)

private def IsAbsAbove {α : Type u} (M : Mol α 0 2) (u : Fin M.numNodes) : Prop :=
  M.node u = .abs ∧ ∃ f : Fin M.numNodes, M.node f = .fanOut ∧ MainReach M u f

private noncomputable def absAboveSet {α : Type u} (M : Mol α 0 2) : Finset (Fin M.numNodes) := by
  classical exact Finset.univ.filter (IsAbsAbove M)

private noncomputable def absAboveFanOut {α : Type u} (M : Mol α 0 2) : ℕ :=
  (absAboveSet M).card

private lemma mem_absAboveSet {α : Type u} {M : Mol α 0 2} {u : Fin M.numNodes} :
    u ∈ absAboveSet M ↔ IsAbsAbove M u := by
  classical simp [absAboveSet]

private lemma absAboveFanOut_le_of_inj {α : Type u} {M : Mol α 0 2} {ι : Type*}
    (emb : ι ↪ Fin M.numNodes) (s : Finset ι)
    (h : ∀ u : Fin M.numNodes, IsAbsAbove M u → ∃ i ∈ s, emb i = u) :
    absAboveFanOut M ≤ s.card := by
  rw [absAboveFanOut, ← Finset.card_map emb]
  refine Finset.card_le_card fun u hu ↦ ?_
  rcases h u (mem_absAboveSet.mp hu) with ⟨i, hi, rfl⟩
  exact Finset.mem_map.mpr ⟨i, hi, rfl⟩

private lemma card_le_absAboveFanOut_of_inj {α : Type u} {M : Mol α 0 2} {ι : Type*}
    (emb : ι ↪ Fin M.numNodes) (s : Finset ι)
    (h : ∀ i ∈ s, IsAbsAbove M (emb i)) :
    s.card ≤ absAboveFanOut M := by
  rw [absAboveFanOut, ← Finset.card_map emb]
  refine Finset.card_le_card fun u hu ↦ ?_
  rcases Finset.mem_map.mp hu with ⟨i, hi, rfl⟩
  exact mem_absAboveSet.mpr (h i hi)

private structure GarbMultiplierInv {α : Type u} (M : Mol α 0 2) : Prop where
  noApp : M.countNodes isAppKind = 0
  fanOutLe : M.countNodes isFanOutKind ≤ 1
  fanOutAcyclic : ∀ (f : Fin M.numNodes) (_ : M.node f = .fanOut)
    (j : Fin (M.node f).outArity) (q : NodeInPort M.node),
    M.wire (.inr ⟨f, j⟩) = .inr q →
    ∀ f' : Fin M.numNodes, M.node f' = .fanOut → ¬ MainReach M q.1 f'
  bound : M.countNodes isAbsKind + absAboveFanOut M ≤ 6

private lemma mainStep_congr_iff {α : Type u} {M₁ M₂ : Mol α 0 2}
    (σ : Fin M₁.numNodes ≃ Fin M₂.numNodes) (hnode : ∀ v, M₂.node (σ v) = M₁.node v)
    (hwire : ∀ x, ((Equiv.refl (Fin 2)).sumCongr (nodeInEquiv σ hnode)) (M₁.wire x) =
      M₂.wire (((Equiv.refl (Fin 0)).sumCongr (nodeOutEquiv σ hnode)) x))
    (u v : Fin M₁.numNodes) : MainStep M₁ u v ↔ MainStep M₂ (σ u) (σ v) := by
  have hstep : ∀ (j : Fin (M₁.node u).outArity) (q : NodeInPort M₁.node),
      M₁.wire (.inr ⟨u, j⟩) = .inr q ↔
      M₂.wire (.inr ⟨σ u, Fin.cast (congrArg NodeKind.outArity (hnode u).symm) j⟩) =
        .inr (nodeInEquiv σ hnode q) := by
    intro j q; have hw := hwire (.inr ⟨u, j⟩)
    change ((Equiv.refl (Fin 2)).sumCongr (nodeInEquiv σ hnode)) (M₁.wire (.inr ⟨u, j⟩)) =
      M₂.wire (.inr ⟨σ u, Fin.cast (congrArg NodeKind.outArity (hnode u).symm) j⟩) at hw
    rw [← hw]
    cases M₁.wire (.inr ⟨u, j⟩) with
    | inl o => simp
    | inr q' =>
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq]
      exact ⟨fun hq ↦ by subst hq; rfl, fun hq ↦ (nodeInEquiv σ hnode).injective hq⟩
  constructor
  · rintro (⟨hu, h0, q, hq, rfl⟩ | ⟨hu, j, q, hq, rfl⟩)
    · exact .inl ⟨(hnode u).trans hu, by rw [hnode u]; exact h0, nodeInEquiv σ hnode q,
        (hstep ⟨0, h0⟩ q).mp hq, rfl⟩
    · exact .inr ⟨(hnode u).trans hu,
        Fin.cast (congrArg NodeKind.outArity (hnode u).symm) j, nodeInEquiv σ hnode q,
        (hstep j q).mp hq, rfl⟩
  · rintro (⟨hu, h0, q, hq, hqv⟩ | ⟨hu, j, q, hq, hqv⟩)
    · let q₁ := (nodeInEquiv σ hnode).symm q
      have hq0 : nodeInEquiv σ hnode q₁ = q := (nodeInEquiv σ hnode).apply_symm_apply q
      have hq1 : q₁.1 = σ.symm q.1 := rfl
      refine .inl ⟨(hnode u).symm.trans hu, by rw [← hnode u]; exact h0, q₁,
        (hstep ⟨0, by rw [← hnode u]; exact h0⟩ q₁).mpr ?_,
        σ.injective (by rw [hq1, σ.apply_symm_apply, hqv])⟩
      rw [hq0]; exact hq
    · let j₁ : Fin (M₁.node u).outArity := Fin.cast (congrArg NodeKind.outArity (hnode u)) j
      let q₁ := (nodeInEquiv σ hnode).symm q
      have hq0 : nodeInEquiv σ hnode q₁ = q := (nodeInEquiv σ hnode).apply_symm_apply q
      have hj0 : Fin.cast (congrArg NodeKind.outArity (hnode u).symm) j₁ = j := Fin.ext rfl
      have hq1 : q₁.1 = σ.symm q.1 := rfl
      refine .inr ⟨(hnode u).symm.trans hu, j₁, q₁, (hstep j₁ q₁).mpr ?_,
        σ.injective (by rw [hq1, σ.apply_symm_apply, hqv])⟩
      rw [hj0, hq0]; exact hq

private lemma mainReach_congr_iff {α : Type u} {M₁ M₂ : Mol α 0 2}
    (σ : Fin M₁.numNodes ≃ Fin M₂.numNodes) (hnode : ∀ v, M₂.node (σ v) = M₁.node v)
    (hwire : ∀ x, ((Equiv.refl (Fin 2)).sumCongr (nodeInEquiv σ hnode)) (M₁.wire x) =
      M₂.wire (((Equiv.refl (Fin 0)).sumCongr (nodeOutEquiv σ hnode)) x))
    (u v : Fin M₁.numNodes) : MainReach M₁ u v ↔ MainReach M₂ (σ u) (σ v) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail ((mainStep_congr_iff σ hnode hwire _ _).mp hs)
  · intro h
    have h' : ∀ a b, MainReach M₂ a b →
        ∀ a₀ b₀, σ a₀ = a → σ b₀ = b → MainReach M₁ a₀ b₀ := fun a b hab ↦ by
      induction hab with
      | refl => intro a₀ b₀ ha hb; obtain rfl := σ.injective (ha.trans hb.symm); exact .refl
      | @tail m _ _ hs ih =>
        intro a₀ b₀ ha hb
        obtain ⟨c₀, hc₀⟩ := σ.surjective m
        exact (ih a₀ c₀ ha hc₀).tail
          ((mainStep_congr_iff σ hnode hwire c₀ b₀).mpr (hc₀ ▸ hb ▸ hs))
    exact h' _ _ h _ _ rfl rfl

private lemma garbMultiplierInv_of_molIso {α : Type u} {M₁ M₂ : Mol α 0 2}
    (hiso : MolIso M₁ M₂) (h1 : GarbMultiplierInv M₁) : GarbMultiplierInv M₂ := by
  rcases hiso with ⟨hloops, σ, hnode, hwire⟩
  have h1' : MolIso M₁ M₂ := ⟨hloops, σ, hnode, hwire⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1'.countNodes_eq isAppKind]; exact h1.noApp
  · rw [← h1'.countNodes_eq isFanOutKind]; exact h1.fanOutLe
  · intro f hf j q hq f' hf' hreach
    obtain ⟨f₀, rfl⟩ := σ.surjective f; obtain ⟨f₀', rfl⟩ := σ.surjective f'
    let j₀ : Fin (M₁.node f₀).outArity := Fin.cast (congrArg NodeKind.outArity (hnode f₀)) j
    let q₀ := (nodeInEquiv σ hnode).symm q
    have hw := hwire (.inr ⟨f₀, j₀⟩)
    change ((Equiv.refl (Fin 2)).sumCongr (nodeInEquiv σ hnode)) (M₁.wire (.inr ⟨f₀, j₀⟩)) =
      M₂.wire (.inr ⟨σ f₀, j⟩) at hw
    rw [hq] at hw
    have hq₀ : M₁.wire (.inr ⟨f₀, j₀⟩) = .inr q₀ := (Equiv.eq_symm_apply _).mpr hw
    have hq1 : σ q₀.1 = q.1 := σ.apply_symm_apply q.1
    have hreach₀ : MainReach M₁ q₀.1 f₀' :=
      (mainReach_congr_iff σ hnode hwire q₀.1 f₀').mpr (hq1.symm ▸ hreach)
    exact h1.fanOutAcyclic f₀ ((hnode f₀).symm.trans hf) j₀ q₀ hq₀ f₀'
      ((hnode f₀').symm.trans hf') hreach₀
  · have hcards : absAboveFanOut M₂ ≤ absAboveFanOut M₁ :=
      absAboveFanOut_le_of_inj ⟨σ, σ.injective⟩ (absAboveSet M₁) fun u ⟨hu, f, hf, hr⟩ ↦ by
        obtain ⟨u₀, rfl⟩ := σ.surjective u; obtain ⟨f₀, rfl⟩ := σ.surjective f
        exact ⟨u₀, mem_absAboveSet.mpr ⟨(hnode u₀).symm.trans hu, f₀,
          (hnode f₀).symm.trans hf, (mainReach_congr_iff σ hnode hwire u₀ f₀).mpr hr⟩, rfl⟩
    have hbound := h1.bound; rw [← h1'.countNodes_eq isAbsKind]; omega

private lemma comp_node_inl {α : Type u} {a m b : ℕ} (A : Mol α a m) (B : Mol α m b)
    (w : Fin A.numNodes) : (comp A B).node (finSumFinEquiv (.inl w)) = A.node w :=
  tensorNode_inl A B w
private lemma comp_node_inr {α : Type u} {a m b : ℕ} (A : Mol α a m) (B : Mol α m b)
    (u : Fin B.numNodes) : (comp A B).node (finSumFinEquiv (.inr u)) = B.node u :=
  tensorNode_inr A B u
private lemma plug_node_inl {α : Type u} {m n a b : ℕ}
    (C : Mol α (m + b) (n + a)) (X : Mol α a b) (w : Fin C.numNodes) :
    (plug C X).node (finSumFinEquiv (.inl w)) = C.node w :=
  tensorNode_inl C X w
private lemma plug_node_inr {α : Type u} {m n a b : ℕ}
    (C : Mol α (m + b) (n + a)) (X : Mol α a b) (u : Fin X.numNodes) :
    (plug C X).node (finSumFinEquiv (.inr u)) = X.node u :=
  tensorNode_inr C X u

private lemma comp_wire_inl_of_node {α : Type u} {a m b : ℕ} (A : Mol α a m) (B : Mol α m b)
    {i : Fin a} {qA : NodeInPort A.node} (hq : A.wire (.inl i) = .inr qA) :
    (comp A B).wire (.inl i) = .inr (tensorInEquiv A B (.inl qA)) := by
  have h := comp_wire_raw A B (.inl i); rw [hq] at h; exact h
private lemma comp_wire_internal_step {α : Type u} {a m b : ℕ} (A : Mol α a m) (B : Mol α m b)
    {pA : NodeOutPort A.node} {l : Fin m} {qB : NodeInPort B.node}
    (hp : A.wire (.inr pA) = .inl l) (hq : B.wire (.inl l) = .inr qB) :
    (comp A B).wire (.inr (tensorOutEquiv A B (.inl pA))) =
      .inr (tensorInEquiv A B (.inr qB)) := by
  have h := comp_wire_raw A B (.inr pA); rw [hp] at h
  dsimp only [Sum.elim] at h; rw [hq] at h; exact h
private lemma comp_wire_exit_left_gen {α : Type u} {a m b : ℕ} (A : Mol α a m) (B : Mol α m b)
    {pA : NodeOutPort A.node} {l : Fin m} {o : Fin b}
    (hA : A.wire (.inr pA) = .inl l) (hB : B.wire (.inl l) = .inl o) :
    (comp A B).wire (.inr (tensorOutEquiv A B (.inl pA))) = .inl o := by
  have h := comp_wire_raw A B (.inr pA); rw [hA] at h
  dsimp only [Sum.elim] at h; rw [hB] at h; exact h
private lemma comp_wire_internal_left_gen {α : Type u} {a m b : ℕ} (A : Mol α a m) (B : Mol α m b)
    {pA : NodeOutPort A.node} {qA : NodeInPort A.node} (hp : A.wire (.inr pA) = .inr qA) :
    (comp A B).wire (.inr (tensorOutEquiv A B (.inl pA))) =
      .inr (tensorInEquiv A B (.inl qA)) := by
  have h := comp_wire_raw A B (.inr pA); rw [hp] at h; exact h
private lemma comp_wire_inl_exit_gen {α : Type u} {a m b : ℕ} (A : Mol α a m) (B : Mol α m b)
    {i : Fin a} {l : Fin m} {o : Fin b}
    (hA : A.wire (.inl i) = .inl l) (hB : B.wire (.inl l) = .inl o) :
    (comp A B).wire (.inl i) = .inl o := by
  have h := comp_wire_raw A B (.inl i); rw [hA] at h
  dsimp only [Sum.elim] at h; rw [hB] at h; exact h

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 :=
  if h : j.val = 0 then .inl (Fin.ext h) else .inr (Fin.ext (by omega))

private lemma pos_countNodes_of_node {α : Type u} {m n : ℕ} {M : Mol α m n}
    (pred : NodeKind α → Bool) (u : Fin M.numNodes) (hu : pred (M.node u) = true) :
    0 < M.countNodes pred := by
  rw [Mol.countNodes_def, Finset.card_pos]
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩

private lemma comp_bGarb_fanOut_inv {α : Type u} :
    GarbMultiplierInv (comp (bGarb (α := α)) fanOutNode) := by
  let G : Mol α 0 0 := comp kMol terminalNode
  let M : Mol α 0 2 := comp (tensor (kMol (α := α)) G) fanOutNode
  have hG_fo : G.countNodes isFanOutKind = 0 := by
    dsimp only [G]; rw [countNodes_comp', countNodes_kMol, countNodes_terminalNode]; rfl
  have hG_no_fo : ∀ v : Fin G.numNodes, G.node v ≠ .fanOut := fun v hv ↦ by
    have := pos_countNodes_of_node isFanOutKind v (by simp [isFanOutKind, hv]); omega
  have hM_cnt : M.countNodes isAppKind = 0 ∧ M.countNodes isFanOutKind = 1 ∧
      M.countNodes isAbsKind = 4 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · dsimp only [M, G]; rw [countNodes_comp', countNodes_tensor, countNodes_comp',
          countNodes_kMol, countNodes_terminalNode, countNodes_fanOutNode]; rfl
  have hM_acyc : ∀ (f : Fin M.numNodes) (_ : M.node f = .fanOut)
      (j : Fin (M.node f).outArity) (q : NodeInPort M.node),
      M.wire (.inr ⟨f, j⟩) = .inr q →
      ∀ f' : Fin M.numNodes, M.node f' = .fanOut → ¬ MainReach M q.1 f' := by
    intro f hf j q hq
    obtain ⟨f₁ | f₂, rfl⟩ := finSumFinEquiv.surjective f
    · have hf1 : (tensor (kMol (α := α)) G).node f₁ = .fanOut :=
        (comp_node_inl (tensor kMol G) fanOutNode f₁).symm.trans hf
      obtain ⟨f₁₁ | f₁₂, rfl⟩ := finSumFinEquiv.surjective f₁
      · have hno : (kMol (α := α)).countNodes isFanOutKind = 0 := by rw [countNodes_kMol]; rfl
        have := pos_countNodes_of_node isFanOutKind f₁₁
          (by simp [isFanOutKind, (tensorNode_inl kMol G f₁₁).symm.trans hf1]); omega
      · exact absurd ((tensorNode_inr kMol G f₁₂).symm.trans hf1) (hG_no_fo f₁₂)
    · let j₀ : Fin ((fanOutNode (α := α)).node f₂).outArity :=
        Fin.cast (congrArg NodeKind.outArity (comp_node_inr (tensor kMol G) fanOutNode f₂)) j
      have hf₂0 : f₂ = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp f₂.isLt)
      subst hf₂0
      have hfun : ∀ k : Fin ((fanOutNode (α := α)).node ⟨0, Nat.zero_lt_one⟩).outArity,
          (fanOutNode (α := α)).wire (.inr ⟨⟨0, Nat.zero_lt_one⟩, k⟩) = .inl ⟨k.val, k.isLt⟩ :=
        fun ⟨kv, hkv⟩ ↦ by
          rcases fin2_cases ⟨kv, hkv⟩ with h0 | h1
          · have hk0 : kv = 0 := Fin.val_eq_of_eq h0; subst hk0; rfl
          · have hk1 : kv = 1 := Fin.val_eq_of_eq h1; subst hk1; rfl
      have hw := comp_wire_inr_inr_eq (tensor (kMol (α := α)) G) fanOutNode
        ⟨⟨0, Nat.zero_lt_one⟩, j₀⟩ (hfun j₀)
      have heq : (⟨finSumFinEquiv (.inr ⟨0, Nat.zero_lt_one⟩), j⟩ : NodeOutPort M.node) =
          tensorOutEquiv (tensor (kMol (α := α)) G) fanOutNode
            (.inr ⟨⟨0, Nat.zero_lt_one⟩, j₀⟩) := sigma_fin_ext rfl rfl
      rw [← heq] at hw; rw [hw] at hq; cases hq
  have hG_step : ∀ (u : Fin G.numNodes) (w : Fin M.numNodes),
      MainStep M (finSumFinEquiv (.inl (finSumFinEquiv (.inr u)))) w →
      ∃ u' : Fin G.numNodes, w = finSumFinEquiv (.inl (finSumFinEquiv (.inr u'))) := by
    intro u w hstep
    have hwire_G : ∀ pG : NodeOutPort G.node, ∃ qG : NodeInPort G.node,
        M.wire (.inr (tensorOutEquiv (tensor (kMol (α := α)) G) fanOutNode
          (.inl (tensorOutEquiv kMol G (.inr pG))))) = .inr (tensorInEquiv
            (tensor kMol G) fanOutNode (.inl (tensorInEquiv kMol G (.inr qG)))) :=
      fun pG ↦ match hg : G.wire (.inr pG) with
        | .inl o => Fin.elim0 o
        | .inr qG => ⟨qG, comp_wire_internal_left_gen (tensor kMol G) fanOutNode
            (by rw [tensor_wire_inr_inr, hg])⟩
    have hnode_u : M.node (finSumFinEquiv (.inl (finSumFinEquiv (.inr u)))) = G.node u :=
      (comp_node_inl (tensor kMol G) fanOutNode _).trans (tensorNode_inr kMol G u)
    rcases hstep with ⟨_, h0, q, hq, rfl⟩ | ⟨hfo, _⟩
    · have h0' : 0 < (G.node u).outArity := hnode_u ▸ h0
      rcases hwire_G ⟨u, ⟨0, h0'⟩⟩ with ⟨qG, hqG⟩
      have heq : (⟨finSumFinEquiv (.inl (finSumFinEquiv (.inr u))), ⟨0, h0⟩⟩ :
          NodeOutPort M.node) = tensorOutEquiv (tensor kMol G) fanOutNode
            (.inl (tensorOutEquiv kMol G (.inr ⟨u, ⟨0, h0'⟩⟩))) := sigma_fin_ext rfl rfl
      rw [heq, hqG] at hq; injection hq with hq'; rw [← hq']; exact ⟨qG.1, rfl⟩
    · exact absurd (hnode_u.symm.trans hfo) (hG_no_fo u)
  have hG_no_reach : ∀ (u : Fin G.numNodes) (f : Fin M.numNodes),
      M.node f = .fanOut → ¬ MainReach M (finSumFinEquiv (.inl (finSumFinEquiv (.inr u)))) f := by
    intro u f hf hreach
    have haux : ∀ a b, MainReach M a b →
        (∃ u₀ : Fin G.numNodes, a = finSumFinEquiv (.inl (finSumFinEquiv (.inr u₀)))) →
        ∃ u₁ : Fin G.numNodes,
          b = finSumFinEquiv (.inl (finSumFinEquiv (.inr u₁))) := fun a b h ↦ by
      induction h with
      | refl => exact id
      | tail _ hs ih => intro ha; rcases ih ha with ⟨u', rfl⟩; exact hG_step u' _ hs
    rcases haux _ _ hreach ⟨u, rfl⟩ with ⟨u₁, rfl⟩
    exact hG_no_fo u₁ ((tensorNode_inr kMol G u₁).symm.trans
      ((comp_node_inl (tensor kMol G) fanOutNode _).symm.trans hf))
  have hM_above : absAboveFanOut M ≤ 2 := by
    let emb : Fin (kMol (α := α)).numNodes ↪ Fin M.numNodes :=
      ⟨fun v ↦ finSumFinEquiv (.inl (finSumFinEquiv (.inl v))), fun _ _ h ↦
        Sum.inl.inj (finSumFinEquiv.injective (Sum.inl.inj (finSumFinEquiv.injective h)))⟩
    have hle := absAboveFanOut_le_of_inj emb
        (Finset.univ.filter fun v : Fin (kMol (α := α)).numNodes ↦ isAbsKind (kMol.node v) = true)
        fun u ⟨hu, f, hf, hr⟩ ↦ by
      obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective u
      · obtain ⟨u₁₁ | u₁₂, rfl⟩ := finSumFinEquiv.surjective u₁
        · have hk : (kMol (α := α)).node u₁₁ = .abs :=
            (tensorNode_inl kMol G u₁₁).symm.trans
              ((comp_node_inl (tensor kMol G) fanOutNode _).symm.trans hu)
          exact ⟨u₁₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [hk]; exact isAbsKind_abs⟩, rfl⟩
        · exact absurd hr (hG_no_reach u₁₂ f hf)
      · have hfo2 : M.node (finSumFinEquiv (.inr u₂)) = .fanOut :=
          comp_node_inr (tensor kMol G) fanOutNode u₂
        rw [hu] at hfo2; cases hfo2
    rw [← Mol.countNodes_def, countNodes_kMol, isAbsKind_abs, isAbsKind_terminal] at hle
    exact le_trans hle (by decide)
  change GarbMultiplierInv M
  exact ⟨hM_cnt.1, by omega, hM_acyc, by omega⟩

private lemma plug2_trace_in_l {α : Type u} {a b : ℕ} (C : Mol α (0 + b) (2 + a)) (X : Mol α a b)
    {i : Fin a} {qX : NodeInPort X.node} (hX : X.wire (.inl i) = .inr qX) :
    traceRawWire (a + b) (relabelMol (plugInEquiv 0 a b) (finAddAssocEquiv 2 a b) (tensor C X))
      (.inr (finSumFinEquiv (.inl i))) = .inl (.inr (tensorInEquiv C X (.inr qX))) := by
  have hsrc : (plugInEquiv 0 a b).symm (finSumFinEquiv (.inr (finSumFinEquiv (.inl i)))) =
      finSumFinEquiv (.inr i) := (Equiv.symm_apply_eq _).mpr (plugInEquiv_inr 0 a b i).symm
  change tracePortEquiv 2 (a + b) (((finAddAssocEquiv 2 a b).sumCongr (.refl _))
    ((tensor C X).wire
      (.inl ((plugInEquiv 0 a b).symm (finSumFinEquiv (.inr (finSumFinEquiv (.inl i)))))))) = _
  rw [hsrc, tensor_wire_inl_inr, hX]; rfl

private lemma plug2_trace_in_r_step1 {α : Type u} {a b : ℕ}
    (C : Mol α (0 + b) (2 + a)) (X : Mol α a b) {pX : NodeOutPort X.node} {k : Fin b}
    (hX : X.wire (.inr pX) = .inl k) :
    traceRawWire (a + b) (relabelMol (plugInEquiv 0 a b) (finAddAssocEquiv 2 a b) (tensor C X))
      (.inl (.inr (tensorOutEquiv C X (.inr pX)))) = .inr (finSumFinEquiv (.inr k)) := by
  change tracePortEquiv 2 (a + b) (((finAddAssocEquiv 2 a b).sumCongr (.refl _))
    ((tensor C X).wire (.inr (tensorOutEquiv C X (.inr pX))))) = _
  rw [tensor_wire_inr_inr, hX]
  change tracePortEquiv 2 (a + b) (.inl (finAddAssocEquiv 2 a b (finSumFinEquiv (.inr k)))) = _
  rw [finAddAssocEquiv_inr]; erw [tracePortEquiv_inl_inr]; rfl

private lemma plug2_trace_in_r_raw {α : Type u} {a b : ℕ}
    (C : Mol α (0 + b) (2 + a)) (X : Mol α a b) (k : Fin b) :
    traceRawWire (a + b) (relabelMol (plugInEquiv 0 a b) (finAddAssocEquiv 2 a b) (tensor C X))
      (.inr (finSumFinEquiv (.inr k))) =
    tracePortEquiv 2 (a + b) (((finAddAssocEquiv 2 a b).sumCongr (.refl _))
      ((tensor C X).wire (.inl (finSumFinEquiv (.inl (finSumFinEquiv (.inr k))))))) := by
  have hsrc : (plugInEquiv 0 a b).symm (finSumFinEquiv (.inr (finSumFinEquiv (.inr k)))) =
      finSumFinEquiv (.inl (finSumFinEquiv (.inr k))) :=
    (Equiv.symm_apply_eq _).mpr (plugInEquiv_inl_inr 0 a b k).symm
  change tracePortEquiv 2 (a + b) (((finAddAssocEquiv 2 a b).sumCongr (.refl _))
    ((tensor C X).wire
      (.inl ((plugInEquiv 0 a b).symm (finSumFinEquiv (.inr (finSumFinEquiv (.inr k)))))))) = _
  rw [hsrc]

private lemma plug2_wire_inr_inl {α : Type u} {a b : ℕ}
    (C : Mol α (0 + b) (2 + a)) (X : Mol α a b)
    {pC : NodeOutPort C.node} {qC : NodeInPort C.node} (h : C.wire (.inr pC) = .inr qC) :
    (plug C X).wire (.inr (tensorOutEquiv C X (.inl pC))) =
      .inr (tensorInEquiv C X (.inl qC)) := by
  let M := relabelMol (plugInEquiv 0 a b) (finAddAssocEquiv 2 a b) (tensor C X)
  refine (traceEquiv_apply_eq_iff (traceRawWire (a + b) M) _ _).mpr (.base ?_)
  change tracePortEquiv 2 (a + b) (((finAddAssocEquiv 2 a b).sumCongr (.refl _))
    ((tensor C X).wire (.inr (tensorOutEquiv C X (.inl pC))))) = _
  rw [tensor_wire_inr_inl, h]; rfl

private lemma plug2_wire_inr_inr {α : Type u} {a b : ℕ}
    (C : Mol α (0 + b) (2 + a)) (X : Mol α a b)
    {pX : NodeOutPort X.node} {qX : NodeInPort X.node} (h : X.wire (.inr pX) = .inr qX) :
    (plug C X).wire (.inr (tensorOutEquiv C X (.inr pX))) =
      .inr (tensorInEquiv C X (.inr qX)) := by
  let M := relabelMol (plugInEquiv 0 a b) (finAddAssocEquiv 2 a b) (tensor C X)
  refine (traceEquiv_apply_eq_iff (traceRawWire (a + b) M) _ _).mpr (.base ?_)
  change tracePortEquiv 2 (a + b) (((finAddAssocEquiv 2 a b).sumCongr (.refl _))
    ((tensor C X).wire (.inr (tensorOutEquiv C X (.inr pX))))) = _
  rw [tensor_wire_inr_inr, h]; rfl

private lemma plug2_wire_left_ext {α : Type u} {a b : ℕ}
    (C : Mol α (0 + b) (2 + a)) (X : Mol α a b)
    {pC : NodeOutPort C.node} {o : Fin 2}
    (h : C.wire (.inr pC) = .inl (finSumFinEquiv (.inl o))) :
    (plug C X).wire (.inr (tensorOutEquiv C X (.inl pC))) = .inl o := by
  let M := relabelMol (plugInEquiv 0 a b) (finAddAssocEquiv 2 a b) (tensor C X)
  refine (traceEquiv_apply_eq_iff (traceRawWire (a + b) M) _ _).mpr (.base ?_)
  change tracePortEquiv 2 (a + b) (((finAddAssocEquiv 2 a b).sumCongr (.refl _))
    ((tensor C X).wire (.inr (tensorOutEquiv C X (.inl pC))))) = _
  rw [tensor_wire_inr_inl, h]
  change tracePortEquiv 2 (a + b)
    (.inl (finAddAssocEquiv 2 a b (finSumFinEquiv (.inl (finSumFinEquiv (.inl o)))))) = _
  rw [finAddAssocEquiv_inl_inl]; erw [tracePortEquiv_inl_inl]; rfl

private lemma plug2_wire_left_cut {α : Type u} {a b : ℕ}
    (C : Mol α (0 + b) (2 + a)) (X : Mol α a b)
    {pC : NodeOutPort C.node} {i : Fin a} {qX : NodeInPort X.node}
    (hC : C.wire (.inr pC) = .inl (finSumFinEquiv (.inr i))) (hX : X.wire (.inl i) = .inr qX) :
    (plug C X).wire (.inr (tensorOutEquiv C X (.inl pC))) =
      .inr (tensorInEquiv C X (.inr qX)) := by
  let M := relabelMol (plugInEquiv 0 a b) (finAddAssocEquiv 2 a b) (tensor C X)
  refine (traceEquiv_apply_eq_iff (traceRawWire (a + b) M) _ _).mpr
    (.step ?_ (.base (plug2_trace_in_l C X hX)))
  change tracePortEquiv 2 (a + b) (((finAddAssocEquiv 2 a b).sumCongr (.refl _))
    ((tensor C X).wire (.inr (tensorOutEquiv C X (.inl pC))))) = _
  rw [tensor_wire_inr_inl, hC]
  change tracePortEquiv 2 (a + b)
    (.inl (finAddAssocEquiv 2 a b (finSumFinEquiv (.inl (finSumFinEquiv (.inr i)))))) = _
  rw [finAddAssocEquiv_inl_inr]; erw [tracePortEquiv_inl_inr]; rfl

private lemma plug2_wire_right_to_left {α : Type u} {a b : ℕ}
    (C : Mol α (0 + b) (2 + a)) (X : Mol α a b) {pX : NodeOutPort X.node} {k : Fin b}
    {qC : NodeInPort C.node} (hX : X.wire (.inr pX) = .inl k)
    (hC : C.wire (.inl (finSumFinEquiv (.inr k))) = .inr qC) :
    (plug C X).wire (.inr (tensorOutEquiv C X (.inr pX))) =
      .inr (tensorInEquiv C X (.inl qC)) := by
  let M := relabelMol (plugInEquiv 0 a b) (finAddAssocEquiv 2 a b) (tensor C X)
  refine (traceEquiv_apply_eq_iff (traceRawWire (a + b) M) _ _).mpr
    (.step (plug2_trace_in_r_step1 C X hX)
      (.base (by rw [plug2_trace_in_r_raw, tensor_wire_inl_inl, hC]; rfl)))

private lemma plug2_wire_right_to_ext {α : Type u} {a b : ℕ}
    (C : Mol α (0 + b) (2 + a)) (X : Mol α a b) {pX : NodeOutPort X.node} {k : Fin b} {o : Fin 2}
    (hX : X.wire (.inr pX) = .inl k)
    (hC : C.wire (.inl (finSumFinEquiv (.inr k))) = .inl (finSumFinEquiv (.inl o))) :
    (plug C X).wire (.inr (tensorOutEquiv C X (.inr pX))) = .inl o := by
  let M := relabelMol (plugInEquiv 0 a b) (finAddAssocEquiv 2 a b) (tensor C X)
  refine (traceEquiv_apply_eq_iff (traceRawWire (a + b) M) _ _).mpr
    (.step (plug2_trace_in_r_step1 C X hX) (.base (by
      rw [plug2_trace_in_r_raw, tensor_wire_inl_inl, hC]
      change tracePortEquiv 2 (a + b)
        (.inl (finAddAssocEquiv 2 a b (finSumFinEquiv (.inl (finSumFinEquiv (.inl o)))))) = _
      rw [finAddAssocEquiv_inl_inl]; erw [tracePortEquiv_inl_inl]; rfl)))

private lemma plug2_wire_right_to_cut {α : Type u} {a b : ℕ}
    (C : Mol α (0 + b) (2 + a)) (X : Mol α a b) {pX : NodeOutPort X.node} {k : Fin b} {i : Fin a}
    {qX : NodeInPort X.node} (hX : X.wire (.inr pX) = .inl k)
    (hC : C.wire (.inl (finSumFinEquiv (.inr k))) = .inl (finSumFinEquiv (.inr i)))
    (hXi : X.wire (.inl i) = .inr qX) :
    (plug C X).wire (.inr (tensorOutEquiv C X (.inr pX))) =
      .inr (tensorInEquiv C X (.inr qX)) := by
  let M := relabelMol (plugInEquiv 0 a b) (finAddAssocEquiv 2 a b) (tensor C X)
  refine (traceEquiv_apply_eq_iff (traceRawWire (a + b) M) _ _).mpr
    (.step (plug2_trace_in_r_step1 C X hX) (.step (by
      rw [plug2_trace_in_r_raw, tensor_wire_inl_inl, hC]
      change tracePortEquiv 2 (a + b)
        (.inl (finAddAssocEquiv 2 a b (finSumFinEquiv (.inl (finSumFinEquiv (.inr i)))))) = _
      rw [finAddAssocEquiv_inl_inr]; erw [tracePortEquiv_inl_inr]; rfl)
      (.base (plug2_trace_in_l C X hXi))))

private lemma baseRule_app_pos {α : Type u} (r : BaseRule)
    (hr : r = .beta ∨ r = .distApp ∨ r = .pruneApp) :
    0 < (r.lhs (α := α)).countNodes isAppKind := by
  rcases hr with rfl | rfl | rfl
  · exact pos_countNodes_of_node isAppKind ⟨1, Nat.one_lt_two⟩ rfl
  · exact pos_countNodes_of_node isAppKind ⟨0, Nat.zero_lt_two⟩ rfl
  · exact pos_countNodes_of_node isAppKind ⟨0, Nat.zero_lt_two⟩ rfl

private lemma baseRule_coAssoc_fanOut {α : Type u} :
    2 ≤ (coAssocLHS (α := α)).countNodes isFanOutKind ∧
    2 ≤ (coAssocRHS (α := α)).countNodes isFanOutKind := by
  constructor
  · change 2 ≤ (comp (fanOutNode (α := α)) (tensor fanOutNode idWire)).countNodes isFanOutKind
    rw [countNodes_comp', countNodes_tensor, countNodes_fanOutNode, countNodes_zero _ rfl]
    simp [isFanOutKind]
  · change 2 ≤ (comp (fanOutNode (α := α)) (tensor idWire fanOutNode)).countNodes isFanOutKind
    rw [countNodes_comp', countNodes_tensor, countNodes_fanOutNode, countNodes_zero _ rfl]
    simp [isFanOutKind]

private lemma plug2_fanOutZero_step_of_zero {α : Type u} {a b : ℕ}
    (C : Mol α (0 + b) (2 + a)) (L R : Mol α a b) (hinv : GarbMultiplierInv (plug C L))
    (hL_fo : L.countNodes isFanOutKind = 1) (hR_fo : R.countNodes isFanOutKind = 0)
    (hL_abs : L.countNodes isAbsKind = 0) (hR_abs : R.countNodes isAbsKind = 0)
    (hR_app : R.countNodes isAppKind = 0) : GarbMultiplierInv (plug C R) := by
  have hC_app : C.countNodes isAppKind = 0 := by
    have := hinv.noApp; rw [countNodes_plug'] at this; omega
  have hC_fo : C.countNodes isFanOutKind = 0 := by
    have := hinv.fanOutLe; rw [countNodes_plug', hL_fo] at this; omega
  have hR_fo0 : (plug C R).countNodes isFanOutKind = 0 := by rw [countNodes_plug', hC_fo, hR_fo]
  have hno_fo : ∀ v : Fin (plug C R).numNodes, (plug C R).node v ≠ .fanOut := fun v hv ↦ by
    have := pos_countNodes_of_node isFanOutKind v (by simp [isFanOutKind, hv]); omega
  have habove : absAboveFanOut (plug C R) = 0 := Nat.le_zero.mp
    (absAboveFanOut_le_of_inj (Function.Embedding.refl _) ∅ fun _ ⟨_, f, hf, _⟩ ↦
      absurd hf (hno_fo f))
  have hL_abs0 : (plug C L).countNodes isAbsKind = C.countNodes isAbsKind := by
    rw [countNodes_plug', hL_abs, Nat.add_zero]
  have hR_abs0 : (plug C R).countNodes isAbsKind = C.countNodes isAbsKind := by
    rw [countNodes_plug', hR_abs, Nat.add_zero]
  have hbound := hinv.bound
  refine ⟨by rw [countNodes_plug', hC_app, hR_app], by omega, fun f hf ↦ absurd hf (hno_fo f),
    by omega⟩

private def ZeroOutCStep {α : Type u} {a : ℕ} (C : Mol α (0 + 0) (2 + a))
    (w₁ w₂ : Fin C.numNodes) : Prop :=
  (C.node w₁ = .abs ∧ ∃ h : 0 < (C.node w₁).outArity,
    ∃ q, C.wire (.inr ⟨w₁, ⟨0, h⟩⟩) = .inr q ∧ q.1 = w₂) ∨
  (C.node w₁ = .fanOut ∧ ∃ j : Fin (C.node w₁).outArity,
    ∃ q, C.wire (.inr ⟨w₁, j⟩) = .inr q ∧ q.1 = w₂)

private lemma plug2_zero_out_mainReach_iff {α : Type u} {a : ℕ}
    (C : Mol α (0 + 0) (2 + a)) (X : Mol α a 0)
    (hX_fo : ∀ u : Fin X.numNodes, X.node u ≠ .fanOut)
    (hX_abs : ∀ (u : Fin X.numNodes) (_ : X.node u = .abs) (h0 : 0 < (X.node u).outArity),
      ∃ q : NodeInPort X.node, X.wire (.inr ⟨u, ⟨0, h0⟩⟩) = .inr q ∧
        X.node q.1 ≠ .abs ∧ X.node q.1 ≠ .fanOut) :
    (∀ u : Fin X.numNodes, ∀ f : Fin (plug C X).numNodes,
      (plug C X).node f = .fanOut → ¬ MainReach (plug C X) (finSumFinEquiv (.inr u)) f) ∧
    (∀ w f : Fin C.numNodes,
      MainReach (plug C X) (finSumFinEquiv (.inl w)) (finSumFinEquiv (.inl f)) ↔
      Relation.ReflTransGen (ZeroOutCStep C) w f) := by
  let inL : Fin C.numNodes → Fin (plug C X).numNodes := fun w ↦ finSumFinEquiv (.inl w)
  let inR : Fin X.numNodes → Fin (plug C X).numNodes := fun u ↦ finSumFinEquiv (.inr u)
  have hX_step : ∀ (u : Fin X.numNodes) (v : Fin (plug C X).numNodes),
      MainStep (plug C X) (inR u) v →
      ∃ u' : Fin X.numNodes, v = inR u' ∧ X.node u' ≠ .abs ∧ X.node u' ≠ .fanOut := by
    rintro u v (⟨hu, h0, q, hq, rfl⟩ | ⟨hu, _⟩)
    · have huX : X.node u = .abs := (plug_node_inr C X u).symm.trans hu
      have h0X : 0 < (X.node u).outArity := (plug_node_inr C X u) ▸ h0
      rcases hX_abs u huX h0X with ⟨qX, hqX, hna, hnf⟩
      have heq : (⟨inR u, ⟨0, h0⟩⟩ : NodeOutPort (plug C X).node) =
          tensorOutEquiv C X (.inr ⟨u, ⟨0, h0X⟩⟩) := sigma_fin_ext rfl rfl
      rw [heq, plug2_wire_inr_inr C X hqX] at hq
      injection hq with hq'; rw [← hq']; exact ⟨qX.1, rfl, hna, hnf⟩
    · exact absurd ((plug_node_inr C X u).symm.trans hu) (hX_fo u)
  have hR_no_reach : ∀ (u : Fin X.numNodes) (f : Fin (plug C X).numNodes),
      (plug C X).node f = .fanOut → ¬ MainReach (plug C X) (inR u) f := fun u f hf hreach ↦ by
    have haux : ∀ a b, MainReach (plug C X) a b → a = inR u →
        b = inR u ∨ ∃ u', b = inR u' ∧ X.node u' ≠ .abs ∧ X.node u' ≠ .fanOut := fun _ _ hab ↦ by
      induction hab with
      | refl => exact fun h ↦ .inl h
      | tail _ hs ih =>
        intro ha; rcases ih ha with rfl | ⟨u', rfl, hna, hnf⟩
        · exact .inr (hX_step u _ hs)
        · rcases hs with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
            exact absurd ((plug_node_inr C X u').symm.trans hb) (by first | exact hna | exact hnf)
    rcases haux _ _ hreach rfl with rfl | ⟨u', rfl, _, hnf⟩
    · exact hX_fo u ((plug_node_inr C X u).symm.trans hf)
    · exact hnf ((plug_node_inr C X u').symm.trans hf)
  have hL_step_fwd : ∀ w₁ w₂, ZeroOutCStep C w₁ w₂ → MainStep (plug C X) (inL w₁) (inL w₂) := by
    rintro w₁ w₂ (⟨hw, h0, q, hq, rfl⟩ | ⟨hw, j, q, hq, rfl⟩)
    · have h0P : 0 < ((plug C X).node (inL w₁)).outArity := (plug_node_inl C X w₁).symm ▸ h0
      refine .inl ⟨(plug_node_inl C X w₁).trans hw, h0P, tensorInEquiv C X (.inl q), ?_, rfl⟩
      exact (congrArg (plug C X).wire (congrArg Sum.inr
        (sigma_fin_ext rfl rfl : (⟨inL w₁, ⟨0, h0P⟩⟩ : NodeOutPort (plug C X).node) =
          tensorOutEquiv C X (.inl ⟨w₁, ⟨0, h0⟩⟩)))).trans (plug2_wire_inr_inl C X hq)
    · let jP : Fin ((plug C X).node (inL w₁)).outArity :=
        Fin.cast (congrArg NodeKind.outArity (plug_node_inl C X w₁).symm) j
      refine .inr ⟨(plug_node_inl C X w₁).trans hw, jP, tensorInEquiv C X (.inl q), ?_, rfl⟩
      exact (congrArg (plug C X).wire (congrArg Sum.inr
        (sigma_fin_ext rfl rfl : (⟨inL w₁, jP⟩ : NodeOutPort (plug C X).node) =
          tensorOutEquiv C X (.inl ⟨w₁, j⟩)))).trans (plug2_wire_inr_inl C X hq)
  have hwire_C : ∀ pC : NodeOutPort C.node,
      (∃ qC, (plug C X).wire (.inr (tensorOutEquiv C X (.inl pC))) =
        .inr (tensorInEquiv C X (.inl qC)) ∧ C.wire (.inr pC) = .inr qC) ∨
      (∃ o, (plug C X).wire (.inr (tensorOutEquiv C X (.inl pC))) = .inl o) ∨
      (∃ qX, (plug C X).wire (.inr (tensorOutEquiv C X (.inl pC))) =
        .inr (tensorInEquiv C X (.inr qX))) := fun pC ↦ by
    cases hc : C.wire (.inr pC) with
    | inr qC => exact .inl ⟨qC, plug2_wire_inr_inl C X hc, rfl⟩
    | inl idx =>
      obtain ⟨o | i, rfl⟩ := finSumFinEquiv.surjective idx
      · exact .inr (.inl ⟨o, plug2_wire_left_ext C X hc⟩)
      · cases hx : X.wire (.inl i) with
        | inl k => exact Fin.elim0 k
        | inr qX => exact .inr (.inr ⟨qX, plug2_wire_left_cut C X hc hx⟩)
  have hL_step_rev : ∀ w₁ v, MainStep (plug C X) (inL w₁) v →
      (∃ w₂, v = inL w₂ ∧ ZeroOutCStep C w₁ w₂) ∨ ∃ u, v = inR u := fun w₁ v hs ↦ by
    have hfin : ∀ (pC : NodeOutPort C.node) {q : NodeInPort (plug C X).node},
        (plug C X).wire (.inr (tensorOutEquiv C X (.inl pC))) = .inr q →
        (∃ qC, C.wire (.inr pC) = .inr qC ∧ q.1 = inL qC.1) ∨ ∃ u, q.1 = inR u :=
      fun pC {q} hq ↦ by
      rcases hwire_C pC with ⟨qC, hqC, hcw⟩ | ⟨o, ho⟩ | ⟨qX, hqX⟩
      · rw [hqC] at hq; injection hq with hq'; exact .inl ⟨qC, hcw, congrArg Sigma.fst hq'.symm⟩
      · rw [ho] at hq; cases hq
      · rw [hqX] at hq; injection hq with hq'; exact .inr ⟨qX.1, congrArg Sigma.fst hq'.symm⟩
    rcases hs with ⟨hw, h0, q, hq, rfl⟩ | ⟨hw, j, q, hq, rfl⟩
    · have hwC : C.node w₁ = .abs := (plug_node_inl C X w₁).symm.trans hw
      have h0C : 0 < (C.node w₁).outArity := (plug_node_inl C X w₁) ▸ h0
      have heq : (⟨inL w₁, ⟨0, h0⟩⟩ : NodeOutPort (plug C X).node) =
          tensorOutEquiv C X (.inl ⟨w₁, ⟨0, h0C⟩⟩) := sigma_fin_ext rfl rfl
      rw [heq] at hq
      rcases hfin ⟨w₁, ⟨0, h0C⟩⟩ hq with ⟨qC, hcw, hq1⟩ | ⟨u, hq1⟩
      · exact .inl ⟨qC.1, hq1, .inl ⟨hwC, h0C, qC, hcw, rfl⟩⟩
      · exact .inr ⟨u, hq1⟩
    · have hwC : C.node w₁ = .fanOut := (plug_node_inl C X w₁).symm.trans hw
      let jC : Fin (C.node w₁).outArity :=
        Fin.cast (congrArg NodeKind.outArity (plug_node_inl C X w₁)) j
      have heq : (⟨inL w₁, j⟩ : NodeOutPort (plug C X).node) =
          tensorOutEquiv C X (.inl ⟨w₁, jC⟩) := sigma_fin_ext rfl rfl
      rw [heq] at hq
      rcases hfin ⟨w₁, jC⟩ hq with ⟨qC, hcw, hq1⟩ | ⟨u, hq1⟩
      · exact .inl ⟨qC.1, hq1, .inr ⟨hwC, jC, qC, hcw, rfl⟩⟩
      · exact .inr ⟨u, hq1⟩
  refine ⟨hR_no_reach, fun w f ↦ ⟨fun hreach ↦ ?_, fun hrc ↦ ?_⟩⟩
  · have haux : ∀ a b, MainReach (plug C X) a b → a = inL w →
        (∃ f', b = inL f' ∧ Relation.ReflTransGen (ZeroOutCStep C) w f') ∨ ∃ u, b = inR u :=
      fun a b hab ↦ by
        induction hab with
        | refl => exact fun h ↦ .inl ⟨w, h, .refl⟩
        | tail _ hs ih =>
          intro ha; rcases ih ha with ⟨c, rfl, hrc⟩ | ⟨u, rfl⟩
          · rcases hL_step_rev c _ hs with ⟨w₂, rfl, hcs⟩ | ⟨u, rfl⟩
            · exact .inl ⟨w₂, rfl, hrc.tail hcs⟩
            · exact .inr ⟨u, rfl⟩
          · rcases hX_step u _ hs with ⟨u', rfl, _, _⟩; exact .inr ⟨u', rfl⟩
    rcases haux _ _ hreach rfl with ⟨f', hf', hrc⟩ | ⟨u, hu⟩
    · obtain rfl := Sum.inl.inj (finSumFinEquiv.injective hf'); exact hrc
    · cases finSumFinEquiv.injective hu
  · induction hrc with | refl => exact .refl | tail _ hs ih => exact ih.tail (hL_step_fwd _ _ hs)

private lemma plug2_zero_out_step {α : Type u} {a : ℕ}
    (C : Mol α (0 + 0) (2 + a)) (L R : Mol α a 0) (hinv : GarbMultiplierInv (plug C L))
    (hL_fo : ∀ u : Fin L.numNodes, L.node u ≠ .fanOut)
    (hL_abs : ∀ (u : Fin L.numNodes) (_ : L.node u = .abs) (h0 : 0 < (L.node u).outArity),
      ∃ q : NodeInPort L.node, L.wire (.inr ⟨u, ⟨0, h0⟩⟩) = .inr q ∧
        L.node q.1 ≠ .abs ∧ L.node q.1 ≠ .fanOut)
    (hR_fo : ∀ u : Fin R.numNodes, R.node u ≠ .fanOut)
    (hR_abs : ∀ (u : Fin R.numNodes) (_ : R.node u = .abs) (h0 : 0 < (R.node u).outArity),
      ∃ q : NodeInPort R.node, R.wire (.inr ⟨u, ⟨0, h0⟩⟩) = .inr q ∧
        R.node q.1 ≠ .abs ∧ R.node q.1 ≠ .fanOut)
    (hR_app : R.countNodes isAppKind = 0)
    (hR_abs_le : R.countNodes isAbsKind ≤ L.countNodes isAbsKind) :
    GarbMultiplierInv (plug C R) := by
  have hC_app : C.countNodes isAppKind = 0 := by
    have := hinv.noApp; rw [countNodes_plug'] at this; omega
  have hno_fo : ∀ {c d} (M : Mol α c d), (∀ u, M.node u ≠ .fanOut) →
      M.countNodes isFanOutKind = 0 := fun M hM ↦ by
    rw [Mol.countNodes_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun u _ ↦ by simp [isFanOutKind_eq_false (hM u)]
  have hR_fo0 := hno_fo R hR_fo; have hL_fo0 := hno_fo L hL_fo
  have hC_fo : C.countNodes isFanOutKind ≤ 1 := by
    have := hinv.fanOutLe; rw [countNodes_plug', hL_fo0] at this; omega
  rcases plug2_zero_out_mainReach_iff C L hL_fo hL_abs with ⟨_, hL_iff⟩
  rcases plug2_zero_out_mainReach_iff C R hR_fo hR_abs with ⟨hR_r, hR_iff⟩
  refine ⟨by rw [countNodes_plug', hC_app, hR_app], by rw [countNodes_plug', hR_fo0]; omega, ?_, ?_⟩
  · intro f hf j q hq f' hf' hreach
    obtain ⟨w | u, rfl⟩ := finSumFinEquiv.surjective f
    · obtain ⟨w' | u', rfl⟩ := finSumFinEquiv.surjective f'
      · have hfC : C.node w = .fanOut := (plug_node_inl C R w).symm.trans hf
        have hfC' : C.node w' = .fanOut := (plug_node_inl C R w').symm.trans hf'
        let jC : Fin (C.node w).outArity :=
          Fin.cast (congrArg NodeKind.outArity (plug_node_inl C R w)) j
        cases hc : C.wire (.inr ⟨w, jC⟩) with
        | inr qC =>
          have heq : (⟨finSumFinEquiv (.inl w), j⟩ : NodeOutPort (plug C R).node) =
              tensorOutEquiv C R (.inl ⟨w, jC⟩) := sigma_fin_ext rfl rfl
          rw [heq, plug2_wire_inr_inl C R hc] at hq; injection hq with hq'
          have hq1 : q.1 = finSumFinEquiv (.inl qC.1) := congrArg Sigma.fst hq'.symm
          have hrc := (hR_iff qC.1 w').mp (hq1 ▸ hreach)
          have hqL := plug2_wire_inr_inl C L hc
          let jL : Fin ((plug C L).node (finSumFinEquiv (.inl w))).outArity :=
            Fin.cast (congrArg NodeKind.outArity (plug_node_inl C L w).symm) jC
          have heqL : (⟨finSumFinEquiv (.inl w), jL⟩ : NodeOutPort (plug C L).node) =
              tensorOutEquiv C L (.inl ⟨w, jC⟩) := sigma_fin_ext rfl rfl
          rw [← heqL] at hqL
          exact hinv.fanOutAcyclic (finSumFinEquiv (.inl w)) ((plug_node_inl C L w).trans hfC)
            jL (tensorInEquiv C L (.inl qC)) hqL (finSumFinEquiv (.inl w'))
            ((plug_node_inl C L w').trans hfC') ((hL_iff qC.1 w').mpr hrc)
        | inl idx =>
          obtain ⟨o | i, rfl⟩ := finSumFinEquiv.surjective idx
          · have h2 := (congrArg (plug C R).wire (congrArg Sum.inr
              (sigma_fin_ext rfl rfl : (⟨finSumFinEquiv (.inl w), j⟩ :
                NodeOutPort (plug C R).node) = tensorOutEquiv C R (.inl ⟨w, jC⟩)))).trans
              (plug2_wire_left_ext C R hc)
            rw [h2] at hq; cases hq
          · cases hxr : R.wire (.inl i) with
            | inl k => exact Fin.elim0 k
            | inr qR =>
              have h2 := (congrArg (plug C R).wire (congrArg Sum.inr
                (sigma_fin_ext rfl rfl : (⟨finSumFinEquiv (.inl w), j⟩ :
                  NodeOutPort (plug C R).node) = tensorOutEquiv C R (.inl ⟨w, jC⟩)))).trans
                (plug2_wire_left_cut C R hc hxr)
              rw [h2] at hq; injection hq with hq'
              have hq1 : q.1 = finSumFinEquiv (.inr qR.1) := congrArg Sigma.fst hq'.symm
              exact hR_r qR.1 (finSumFinEquiv (.inl w')) hf' (hq1 ▸ hreach)
      · exact absurd ((plug_node_inr C R u').symm.trans hf') (hR_fo u')
    · exact absurd ((plug_node_inr C R u).symm.trans hf) (hR_fo u)
  · classical
    let sC := Finset.univ.filter fun w : Fin C.numNodes ↦
      C.node w = .abs ∧ ∃ wf : Fin C.numNodes,
        C.node wf = .fanOut ∧ Relation.ReflTransGen (ZeroOutCStep C) w wf
    have hR_le : absAboveFanOut (plug C R) ≤ sC.card :=
      absAboveFanOut_le_of_inj (plugInLEmb C R) sC fun x ⟨hx, f, hf, hr⟩ ↦ by
        obtain ⟨w | u, rfl⟩ := finSumFinEquiv.surjective x
        · obtain ⟨wf | uf, rfl⟩ := finSumFinEquiv.surjective f
          · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (plug_node_inl C R w).symm.trans hx, wf,
              (plug_node_inl C R wf).symm.trans hf, (hR_iff w wf).mp hr⟩, rfl⟩
          · exact absurd ((plug_node_inr C R uf).symm.trans hf) (hR_fo uf)
        · exact absurd hr (hR_r u f hf)
    have hL_ge : sC.card ≤ absAboveFanOut (plug C L) :=
      card_le_absAboveFanOut_of_inj (plugInLEmb C L) sC fun w hw ↦ by
        rw [Finset.mem_filter] at hw; rcases hw.2 with ⟨hw_abs, wf, hwf, hrc⟩
        exact ⟨(plug_node_inl C L w).trans hw_abs, finSumFinEquiv (.inl wf),
          (plug_node_inl C L wf).trans hwf, (hL_iff w wf).mpr hrc⟩
    have hbound := hinv.bound; rw [countNodes_plug'] at hbound ⊢; omega

private def COnlyAbsStep {α : Type u} {b : ℕ} (C : Mol α (0 + b) (2 + 1))
    (w₁ w₂ : Fin C.numNodes) : Prop :=
  C.node w₁ = .abs ∧ ∃ h : 0 < (C.node w₁).outArity,
    ∃ qC, C.wire (.inr ⟨w₁, ⟨0, h⟩⟩) = .inr qC ∧ qC.1 = w₂

private def CReachesCut {α : Type u} {b : ℕ} (C : Mol α (0 + b) (2 + 1))
    (w : Fin C.numNodes) : Prop :=
  ∃ w', Relation.ReflTransGen (COnlyAbsStep C) w w' ∧
    C.node w' = .abs ∧ ∃ h : 0 < (C.node w').outArity,
      C.wire (.inr ⟨w', ⟨0, h⟩⟩) = .inl (finSumFinEquiv (.inr 0))

private def COutReachesCut {α : Type u} {b : ℕ} (C : Mol α (0 + b) (2 + 1)) (k : Fin b) : Prop :=
  match C.wire (.inl (finSumFinEquiv (.inr k))) with
  | .inr qC => CReachesCut C qC.1
  | .inl idx => idx = finSumFinEquiv (.inr 0)

private lemma plug2_one_in_char {α : Type u} {b : ℕ}
    (C : Mol α (0 + b) (2 + 1)) (X : Mol α 1 b)
    (hC_fo : ∀ w : Fin C.numNodes, C.node w ≠ .fanOut)
    (f₀ entry : Fin X.numNodes) (hentry_in : 0 < (X.node entry).inArity)
    (hentry : X.wire (.inl 0) = .inr ⟨entry, ⟨0, hentry_in⟩⟩)
    (hEntry_reach : MainReach (plug C X) (finSumFinEquiv (.inr entry)) (finSumFinEquiv (.inr f₀))) :
    (∀ w : Fin C.numNodes,
      MainReach (plug C X) (finSumFinEquiv (.inl w)) (finSumFinEquiv (.inr f₀)) ↔
        CReachesCut C w) ∧
    (∀ (k : Fin b) (y : Fin (plug C X).numNodes),
      (match C.wire (.inl (finSumFinEquiv (.inr k))) with
       | .inr qC => y = finSumFinEquiv (.inl qC.1)
       | .inl (idx : Fin (2 + 1)) =>
         idx = finSumFinEquiv (.inr 0) ∧ y = finSumFinEquiv (.inr entry)) →
      (MainReach (plug C X) y (finSumFinEquiv (.inr f₀)) ↔ COutReachesCut C k)) := by
  let inL : Fin C.numNodes → Fin (plug C X).numNodes := fun w ↦ finSumFinEquiv (.inl w)
  let inR : Fin X.numNodes → Fin (plug C X).numNodes := fun u ↦ finSumFinEquiv (.inr u)
  have hC_step : ∀ w₁ w₂, COnlyAbsStep C w₁ w₂ → MainStep (plug C X) (inL w₁) (inL w₂) := by
    rintro w₁ w₂ ⟨hw, h0, qC, hq, rfl⟩
    have h0P : 0 < ((plug C X).node (inL w₁)).outArity := (plug_node_inl C X w₁).symm ▸ h0
    refine .inl ⟨(plug_node_inl C X w₁).trans hw, h0P, tensorInEquiv C X (.inl qC), ?_, rfl⟩
    exact (congrArg (plug C X).wire (congrArg Sum.inr
      (sigma_fin_ext rfl rfl : (⟨inL w₁, ⟨0, h0P⟩⟩ : NodeOutPort (plug C X).node) =
        tensorOutEquiv C X (.inl ⟨w₁, ⟨0, h0⟩⟩)))).trans (plug2_wire_inr_inl C X hq)
  have hC_reach_L : ∀ w₁ w₂, Relation.ReflTransGen (COnlyAbsStep C) w₁ w₂ →
      MainReach (plug C X) (inL w₁) (inL w₂) := fun _ _ h ↦ by
    induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (hC_step _ _ hs)
  have hL_reach : ∀ w, MainReach (plug C X) (inL w) (inR f₀) ↔ CReachesCut C w := fun w ↦ by
    constructor
    · intro hreach
      have haux : ∀ a b, MainReach (plug C X) a b → ∀ w₀, a = inL w₀ →
          (∃ w₁, b = inL w₁ ∧ Relation.ReflTransGen (COnlyAbsStep C) w₀ w₁) ∨
            CReachesCut C w₀ := fun _ _ hab ↦ by
        induction hab with
        | refl => exact fun w₀ hw₀ ↦ .inl ⟨w₀, hw₀, .refl⟩
        | tail _ hs ih =>
          intro w₀ hw₀; rcases ih w₀ hw₀ with ⟨w₁, rfl, hrc⟩ | hc
          · rcases hs with ⟨hw, h0, q, hq, rfl⟩ | ⟨hw, _⟩
            · have hwC : C.node w₁ = .abs := (plug_node_inl C X w₁).symm.trans hw
              have h0C : 0 < (C.node w₁).outArity := (plug_node_inl C X w₁) ▸ h0
              have heq : (⟨inL w₁, ⟨0, h0⟩⟩ : NodeOutPort (plug C X).node) =
                  tensorOutEquiv C X (.inl ⟨w₁, ⟨0, h0C⟩⟩) := sigma_fin_ext rfl rfl
              rw [heq] at hq
              cases hc : C.wire (.inr (⟨w₁, ⟨0, h0C⟩⟩ : NodeOutPort C.node)) with
              | inr qC =>
                rw [plug2_wire_inr_inl C X hc] at hq; injection hq with hq'
                exact .inl ⟨qC.1, congrArg Sigma.fst hq'.symm, hrc.tail ⟨hwC, h0C, qC, hc, rfl⟩⟩
              | inl idx =>
                obtain ⟨o | i, rfl⟩ := finSumFinEquiv.surjective idx
                · rw [plug2_wire_left_ext C X hc] at hq; cases hq
                · exact .inr ⟨w₁, hrc, hwC, h0C, Subsingleton.elim i 0 ▸ hc⟩
            · exact absurd ((plug_node_inl C X w₁).symm.trans hw) (hC_fo w₁)
          · exact .inr hc
      rcases haux _ _ hreach w rfl with ⟨w₁, hw₁, _⟩ | hc
      · cases finSumFinEquiv.injective hw₁
      · exact hc
    · rintro ⟨w', hrc, hw', h0, hcut⟩
      have h0P : 0 < ((plug C X).node (inL w')).outArity := (plug_node_inl C X w').symm ▸ h0
      have hs : MainStep (plug C X) (inL w') (inR entry) := by
        refine .inl ⟨(plug_node_inl C X w').trans hw', h0P,
          tensorInEquiv C X (.inr ⟨entry, ⟨0, hentry_in⟩⟩), ?_, rfl⟩
        exact (congrArg (plug C X).wire (congrArg Sum.inr
          (sigma_fin_ext rfl rfl : (⟨inL w', ⟨0, h0P⟩⟩ : NodeOutPort (plug C X).node) =
            tensorOutEquiv C X (.inl ⟨w', ⟨0, h0⟩⟩)))).trans (plug2_wire_left_cut C X hcut hentry)
      exact ((hC_reach_L w w' hrc).tail hs).trans hEntry_reach
  refine ⟨hL_reach, fun k y hy ↦ ?_⟩
  dsimp only [COutReachesCut]
  cases hc : C.wire (.inl (finSumFinEquiv (.inr k))) with
  | inr qC => rw [hc] at hy; subst hy; exact hL_reach qC.1
  | inl idx => rw [hc] at hy; rcases hy with ⟨rfl, rfl⟩; exact iff_of_true hEntry_reach rfl

private lemma coCommLHS_node0 {α : Type u} :
    (coCommLHS (α := α)).node ⟨0, Nat.zero_lt_one⟩ = .fanOut :=
  comp_node_inl fanOutNode swapMol ⟨0, Nat.zero_lt_one⟩
private lemma coCommLHS_wire_in0 {α : Type u} :
    (coCommLHS (α := α)).wire (.inl 0) = .inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩ :=
  (comp_wire_inl_of_node fanOutNode swapMol rfl).trans (congrArg Sum.inr (sigma_fin_ext rfl rfl))
private lemma coCommLHS_wire_out0 {α : Type u} :
    (coCommLHS (α := α)).wire (.inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩) = .inl 1 :=
  (congrArg (coCommLHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
    (comp_wire_exit_left_gen fanOutNode swapMol (pA := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩)
      rfl (congrArg Sum.inl (by decide : Equiv.swap (0 : Fin 2) 1 0 = 1)))
private lemma coCommLHS_wire_out1 {α : Type u} :
    (coCommLHS (α := α)).wire (.inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩) = .inl 0 :=
  (congrArg (coCommLHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
    (comp_wire_exit_left_gen fanOutNode swapMol (pA := ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩)
      rfl (congrArg Sum.inl (by decide : Equiv.swap (0 : Fin 2) 1 1 = 0)))

private lemma distAbsLHS_node0 {α : Type u} :
    (distAbsLHS (α := α)).node ⟨0, Nat.zero_lt_two⟩ = .abs :=
  comp_node_inl absNode (tensor fanOutNode idWire) ⟨0, Nat.zero_lt_one⟩
private lemma distAbsLHS_node1 {α : Type u} :
    (distAbsLHS (α := α)).node ⟨1, Nat.one_lt_two⟩ = .fanOut :=
  (comp_node_inr absNode (tensor fanOutNode idWire) ⟨0, Nat.zero_lt_one⟩).trans
    (tensorNode_inl (α := α) fanOutNode idWire ⟨0, Nat.zero_lt_one⟩)
private lemma distAbsLHS_wire_in0 {α : Type u} :
    (distAbsLHS (α := α)).wire (.inl 0) = .inr ⟨⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.zero_lt_one⟩⟩ :=
  (comp_wire_inl_of_node absNode (tensor fanOutNode idWire) rfl).trans
    (congrArg Sum.inr (sigma_fin_ext rfl rfl))

private lemma distAbsLHS_wire_abs_fanOut {α : Type u} :
    (distAbsLHS (α := α)).wire
        (.inr ⟨⟨0, Nat.zero_lt_two⟩, ⟨0, by rw [distAbsLHS_node0]; exact Nat.zero_lt_two⟩⟩) =
      .inr ⟨⟨1, Nat.one_lt_two⟩, ⟨0, by rw [distAbsLHS_node1]; exact Nat.zero_lt_one⟩⟩ := by
  have hq : (tensor (fanOutNode (α := α)) idWire).wire (.inl (0 : Fin 2)) =
      .inr (tensorInEquiv fanOutNode idWire
        (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)) := by
    rw [show (0 : Fin 2) = finSumFinEquiv (m := 1) (n := 1) (.inl 0) from Fin.ext rfl,
      tensor_wire_inl_inl]; rfl
  exact (congrArg (distAbsLHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
    ((comp_wire_internal_step absNode (tensor fanOutNode idWire)
      (pA := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩) rfl hq).trans
      (congrArg Sum.inr (sigma_fin_ext rfl rfl)))

private lemma distAbsLHS_wire_fanOut0 {α : Type u} :
    (distAbsLHS (α := α)).wire
        (.inr ⟨⟨1, Nat.one_lt_two⟩, ⟨0, by rw [distAbsLHS_node1]; exact Nat.zero_lt_two⟩⟩) =
      .inl 0 := by
  have hq : (tensor (fanOutNode (α := α)) idWire).wire (.inr (tensorOutEquiv fanOutNode idWire
      (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩))) = .inl (0 : Fin 3) := by
    rw [tensor_wire_inr_inl]; exact congrArg Sum.inl (Fin.ext rfl)
  exact (congrArg (distAbsLHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
    (comp_wire_inr_inr_eq absNode (tensor fanOutNode idWire) _ hq)

private lemma distAbsLHS_wire_fanOut1 {α : Type u} :
    (distAbsLHS (α := α)).wire
        (.inr ⟨⟨1, Nat.one_lt_two⟩, ⟨1, by rw [distAbsLHS_node1]; exact Nat.one_lt_two⟩⟩) =
      .inl 1 := by
  have hq : (tensor (fanOutNode (α := α)) idWire).wire (.inr (tensorOutEquiv fanOutNode idWire
      (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩))) = .inl (1 : Fin 3) := by
    rw [tensor_wire_inr_inl]; exact congrArg Sum.inl (Fin.ext rfl)
  exact (congrArg (distAbsLHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
    (comp_wire_inr_inr_eq absNode (tensor fanOutNode idWire) _ hq)

private lemma distAbsRHS_numNodes {α : Type u} : (distAbsRHS (α := α)).numNodes = 4 := rfl
private abbrev dIdx {α : Type u} (k : Fin 4) : Fin (distAbsRHS (α := α)).numNodes :=
  Fin.cast distAbsRHS_numNodes.symm k

private lemma distAbsRHS_node_cases {α : Type u} (u : Fin (distAbsRHS (α := α)).numNodes) :
    u = dIdx 0 ∨ u = dIdx 1 ∨ u = dIdx 2 ∨ u = dIdx 3 := by
  rcases u with ⟨uv, huv⟩; change uv < 4 at huv
  by_cases h0 : uv = 0; · exact .inl (Fin.ext h0)
  by_cases h1 : uv = 1; · exact .inr (.inl (Fin.ext h1))
  by_cases h2 : uv = 2; · exact .inr (.inr (.inl (Fin.ext h2)))
  have h3 : uv = 3 := by omega
  exact .inr (.inr (.inr (Fin.ext h3)))

private lemma distAbsRHS_node0 {α : Type u} : (distAbsRHS (α := α)).node (dIdx 0) = .fanOut := rfl
private lemma distAbsRHS_node1 {α : Type u} : (distAbsRHS (α := α)).node (dIdx 1) = .abs := rfl
private lemma distAbsRHS_node2 {α : Type u} : (distAbsRHS (α := α)).node (dIdx 2) = .abs := rfl
private lemma distAbsRHS_node3 {α : Type u} : (distAbsRHS (α := α)).node (dIdx 3) = .fanIn := rfl

private lemma distAbsRHS_wire_in0 {α : Type u} :
    (distAbsRHS (α := α)).wire (.inl 0) =
      .inr ⟨dIdx 0, ⟨0, by rw [distAbsRHS_node0]; exact Nat.zero_lt_one⟩⟩ :=
  (comp_wire_inl_of_node fanOutNode _ rfl).trans (congrArg Sum.inr (sigma_fin_ext rfl rfl))

private lemma distAbsRHS_wire_abs1_out0 {α : Type u} :
    (distAbsRHS (α := α)).wire
        (.inr ⟨dIdx 1, ⟨0, by rw [distAbsRHS_node1]; exact Nat.zero_lt_two⟩⟩) = .inl 0 := by
  let tail : Mol α 4 3 := comp swapMiddleFour (tensor (idMol 2) (comp swapMol fanInNode))
  let pMid : NodeOutPort (tensor (absNode (α := α)) absNode).node :=
    tensorOutEquiv absNode absNode (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩)
  let pR : NodeOutPort (comp (tensor (absNode (α := α)) absNode) tail).node :=
    tensorOutEquiv (tensor absNode absNode) tail (.inl pMid)
  have hmid : (tensor (absNode (α := α)) absNode).wire (.inr pMid) = .inl (0 : Fin 4) := by
    rw [tensor_wire_inr_inl]; rfl
  have htr : (tensor (idMol (α := α) 2) (comp swapMol fanInNode)).wire (.inl (0 : Fin 4)) =
      .inl (0 : Fin 3) := by
    rw [show (0 : Fin 4) = finSumFinEquiv (m := 2) (n := 2) (.inl 0) from Fin.ext rfl,
      tensor_wire_inl_inl]; rfl
  have hsw : (swapMiddleFour (α := α)).wire (.inl (0 : Fin 4)) = .inl (0 : Fin 4) :=
    congrArg Sum.inl (by decide : swapMiddleEquiv 1 1 1 1 0 = 0)
  have hcomp := comp_wire_inr_inr_eq (fanOutNode (α := α)) (comp (tensor absNode absNode) tail) pR
    (comp_wire_exit_left_gen (tensor absNode absNode) tail hmid
      (comp_wire_inl_exit_gen swapMiddleFour _ hsw htr))
  exact (congrArg (distAbsRHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
    hcomp

private lemma distAbsRHS_wire_abs2_out0 {α : Type u} :
    (distAbsRHS (α := α)).wire
        (.inr ⟨dIdx 2, ⟨0, by rw [distAbsRHS_node2]; exact Nat.zero_lt_two⟩⟩) = .inl 1 := by
  let tail : Mol α 4 3 := comp swapMiddleFour (tensor (idMol 2) (comp swapMol fanInNode))
  let pMid : NodeOutPort (tensor (absNode (α := α)) absNode).node :=
    tensorOutEquiv absNode absNode (.inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩)
  let pR : NodeOutPort (comp (tensor (absNode (α := α)) absNode) tail).node :=
    tensorOutEquiv (tensor absNode absNode) tail (.inl pMid)
  have hmid : (tensor (absNode (α := α)) absNode).wire (.inr pMid) = .inl (2 : Fin 4) := by
    rw [tensor_wire_inr_inr]; rfl
  have htr : (tensor (idMol (α := α) 2) (comp swapMol fanInNode)).wire (.inl (1 : Fin 4)) =
      .inl (1 : Fin 3) := by
    rw [show (1 : Fin 4) = finSumFinEquiv (m := 2) (n := 2) (.inl 1) from Fin.ext rfl,
      tensor_wire_inl_inl]; rfl
  have hsw : (swapMiddleFour (α := α)).wire (.inl (2 : Fin 4)) = .inl (1 : Fin 4) :=
    congrArg Sum.inl (by decide : swapMiddleEquiv 1 1 1 1 2 = 1)
  have hcomp := comp_wire_inr_inr_eq (fanOutNode (α := α)) (comp (tensor absNode absNode) tail) pR
    (comp_wire_exit_left_gen (tensor absNode absNode) tail hmid
      (comp_wire_inl_exit_gen swapMiddleFour _ hsw htr))
  exact (congrArg (distAbsRHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
    hcomp

private lemma distAbsRHS_wire_fanOut0 {α : Type u} :
    (distAbsRHS (α := α)).wire
        (.inr ⟨dIdx 0, ⟨0, by rw [distAbsRHS_node0]; exact Nat.zero_lt_two⟩⟩) =
      .inr ⟨dIdx 1, ⟨0, by rw [distAbsRHS_node1]; exact Nat.zero_lt_one⟩⟩ := by
  have h2 : (tensor (absNode (α := α)) absNode).wire (.inl (0 : Fin 2)) =
      .inr (tensorInEquiv absNode absNode
        (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)) := by
    rw [show (0 : Fin 2) = finSumFinEquiv (m := 1) (n := 1) (.inl 0) from Fin.ext rfl,
      tensor_wire_inl_inl]; rfl
  exact (congrArg (distAbsRHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
    ((comp_wire_internal_step fanOutNode _ (pA := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩) rfl
      (comp_wire_inl_of_node (tensor absNode absNode) _ h2)).trans
      (congrArg Sum.inr (sigma_fin_ext rfl rfl)))

private lemma distAbsRHS_wire_fanOut1 {α : Type u} :
    (distAbsRHS (α := α)).wire
        (.inr ⟨dIdx 0, ⟨1, by rw [distAbsRHS_node0]; exact Nat.one_lt_two⟩⟩) =
      .inr ⟨dIdx 2, ⟨0, by rw [distAbsRHS_node2]; exact Nat.zero_lt_one⟩⟩ := by
  have h2 : (tensor (absNode (α := α)) absNode).wire (.inl (1 : Fin 2)) =
      .inr (tensorInEquiv absNode absNode
        (.inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)) := by
    rw [show (1 : Fin 2) = finSumFinEquiv (m := 1) (n := 1) (.inr 0) from Fin.ext rfl,
      tensor_wire_inl_inr]; rfl
  exact (congrArg (distAbsRHS (α := α)).wire (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans
    ((comp_wire_internal_step fanOutNode _ (pA := ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩) rfl
      (comp_wire_inl_of_node (tensor absNode absNode) _ h2)).trans
      (congrArg Sum.inr (sigma_fin_ext rfl rfl)))

private lemma coComm_step {α : Type u} (C : Mol α (0 + 2) (2 + 1)) (L R : Mol α 1 2)
    (hL : L = coCommLHS ∨ L = coCommRHS) (hR : R = coCommLHS ∨ R = coCommRHS)
    (hinv : GarbMultiplierInv (plug C L)) : GarbMultiplierInv (plug C R) := by
  have hcnt : ∀ X : Mol α 1 2, X = coCommLHS ∨ X = coCommRHS →
      X.numNodes = 1 ∧ X.countNodes isFanOutKind = 1 ∧ X.countNodes isAbsKind = 0 ∧
        X.countNodes isAppKind = 0 := fun X hX ↦ by
    rcases hX with rfl | rfl
    · refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        · change (comp (fanOutNode (α := α)) swapMol).countNodes _ = _
          rw [countNodes_comp', countNodes_fanOutNode, countNodes_zero _ rfl]; rfl
    · refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        · change (fanOutNode (α := α)).countNodes _ = _; rw [countNodes_fanOutNode]; rfl
  rcases hcnt L hL with ⟨hL1, hL_fo, hL_abs, _⟩
  rcases hcnt R hR with ⟨hR1, hR_fo, hR_abs, hR_app⟩
  have hC_app : C.countNodes isAppKind = 0 := by
    have := hinv.noApp; rw [countNodes_plug'] at this; omega
  have hC_fo0 : C.countNodes isFanOutKind = 0 := by
    have := hinv.fanOutLe; rw [countNodes_plug', hL_fo] at this; omega
  have hC_fo : ∀ w : Fin C.numNodes, C.node w ≠ .fanOut := fun w hw ↦ by
    have := pos_countNodes_of_node isFanOutKind w (by simp [isFanOutKind, hw]); omega
  have hnode0 : ∀ (X : Mol α 1 2) (hX : X = coCommLHS ∨ X = coCommRHS) (h1 : X.numNodes = 1),
      X.node ⟨0, h1.symm ▸ Nat.zero_lt_one⟩ = .fanOut := fun X hX _ ↦ by
    rcases hX with rfl | rfl
    · exact coCommLHS_node0
    · rfl
  have hin0 : ∀ (X : Mol α 1 2) (hX : X = coCommLHS ∨ X = coCommRHS) (h1 : X.numNodes = 1),
      ∃ h : 0 < (X.node ⟨0, h1.symm ▸ Nat.zero_lt_one⟩).inArity,
        X.wire (.inl 0) = .inr ⟨⟨0, h1.symm ▸ Nat.zero_lt_one⟩, ⟨0, h⟩⟩ := fun X hX _ ↦ by
    rcases hX with rfl | rfl
    · exact ⟨by rw [coCommLHS_node0]; exact Nat.zero_lt_one, coCommLHS_wire_in0⟩
    · exact ⟨Nat.zero_lt_one, rfl⟩
  let hchar (X : Mol α 1 2) (hX : X = coCommLHS ∨ X = coCommRHS) (h1 : X.numNodes = 1) :=
    let ⟨h_in, hw⟩ := hin0 X hX h1
    plug2_one_in_char C X hC_fo ⟨0, h1.symm ▸ Nat.zero_lt_one⟩
      ⟨0, h1.symm ▸ Nat.zero_lt_one⟩ h_in hw .refl
  rcases hchar L hL hL1 with ⟨hL_r, hL_out⟩
  rcases hchar R hR hR1 with ⟨hR_r, hR_out⟩
  have h_no_out : ∀ k : Fin 2, ¬ COutReachesCut C k := by
    intro k hk
    let l0 : Fin L.numNodes := ⟨0, hL1.symm ▸ Nat.zero_lt_one⟩
    have hfL : L.node l0 = .fanOut := hnode0 L hL hL1
    have hLk : ∃ j : Fin (L.node l0).outArity, L.wire (.inr ⟨l0, j⟩) = .inl k := by
      rcases hL with rfl | rfl <;> rcases fin2_cases k with rfl | rfl
      · exact ⟨⟨1, by rw [coCommLHS_node0]; exact Nat.one_lt_two⟩, coCommLHS_wire_out1⟩
      · exact ⟨⟨0, by rw [coCommLHS_node0]; exact Nat.zero_lt_two⟩, coCommLHS_wire_out0⟩
      · exact ⟨⟨0, Nat.zero_lt_two⟩, rfl⟩
      · exact ⟨⟨1, Nat.one_lt_two⟩, rfl⟩
    rcases hLk with ⟨j, hLj⟩; rcases hin0 L hL hL1 with ⟨_, hLw⟩
    let jP : Fin ((plug C L).node (finSumFinEquiv (.inr l0))).outArity :=
      Fin.cast (congrArg NodeKind.outArity (plug_node_inr C L l0).symm) j
    have heq : (⟨finSumFinEquiv (.inr l0), jP⟩ : NodeOutPort (plug C L).node) =
        tensorOutEquiv C L (.inr ⟨l0, j⟩) := sigma_fin_ext rfl rfl
    have hfP : (plug C L).node (finSumFinEquiv (.inr l0)) = .fanOut :=
      (plug_node_inr C L l0).trans hfL
    cases hc : C.wire (.inl (finSumFinEquiv (.inr k))) with
    | inr qC =>
      have hq := plug2_wire_right_to_left C L hLj hc; rw [← heq] at hq
      exact hinv.fanOutAcyclic (finSumFinEquiv (.inr l0)) hfP jP _ hq
        (finSumFinEquiv (.inr l0)) hfP ((hL_out k (finSumFinEquiv (.inl qC.1)) (by rw [hc])).mpr hk)
    | inl idx =>
      obtain ⟨o | i, rfl⟩ := finSumFinEquiv.surjective idx
      · dsimp only [COutReachesCut] at hk; rw [hc] at hk; cases finSumFinEquiv.injective hk
      · have hi : i = 0 := Subsingleton.elim i 0; subst hi
        have hq := plug2_wire_right_to_cut C L hLj hc hLw; rw [← heq] at hq
        exact hinv.fanOutAcyclic (finSumFinEquiv (.inr l0)) hfP jP _ hq
          (finSumFinEquiv (.inr l0)) hfP .refl
  refine ⟨by rw [countNodes_plug', hC_app, hR_app], by rw [countNodes_plug', hC_fo0, hR_fo], ?_, ?_⟩
  · intro f hf j q hq f' hf' hreach
    obtain ⟨w | u, rfl⟩ := finSumFinEquiv.surjective f <;>
      obtain ⟨w' | u', rfl⟩ := finSumFinEquiv.surjective f'
    · exact absurd ((plug_node_inl C R w).symm.trans hf) (hC_fo w)
    · exact absurd ((plug_node_inl C R w).symm.trans hf) (hC_fo w)
    · exact absurd ((plug_node_inl C R w').symm.trans hf') (hC_fo w')
    · obtain rfl : u = ⟨0, hR1.symm ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := u.isLt; omega)
      obtain rfl : u' = ⟨0, hR1.symm ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := u'.isLt; omega)
      let r0 : Fin R.numNodes := ⟨0, hR1.symm ▸ Nat.zero_lt_one⟩
      let jR : Fin (R.node r0).outArity :=
        Fin.cast (congrArg NodeKind.outArity (plug_node_inr C R r0)) j
      have hRk : ∃ k : Fin 2, R.wire (.inr ⟨r0, jR⟩) = .inl k := by
        rcases hR with rfl | rfl <;> rcases jR with ⟨jv, hjv⟩ <;>
          have h2 : jv < 2 := by first | (rw [coCommLHS_node0] at hjv; exact hjv) | exact hjv
        · rcases fin2_cases ⟨jv, h2⟩ with h0 | h1
          · obtain rfl := Fin.val_eq_of_eq h0; exact ⟨1, coCommLHS_wire_out0⟩
          · obtain rfl := Fin.val_eq_of_eq h1; exact ⟨0, coCommLHS_wire_out1⟩
        · rcases fin2_cases ⟨jv, h2⟩ with h0 | h1
          · obtain rfl := Fin.val_eq_of_eq h0; exact ⟨0, rfl⟩
          · obtain rfl := Fin.val_eq_of_eq h1; exact ⟨1, rfl⟩
      rcases hRk with ⟨k, hRj⟩; rcases hin0 R hR hR1 with ⟨_, hRw⟩
      have heq : (⟨finSumFinEquiv (.inr r0), j⟩ : NodeOutPort (plug C R).node) =
          tensorOutEquiv C R (.inr ⟨r0, jR⟩) := sigma_fin_ext rfl rfl
      cases hc : C.wire (.inl (finSumFinEquiv (.inr k))) with
      | inr qC =>
        rw [heq, plug2_wire_right_to_left C R hRj hc] at hq; injection hq with hq'
        have hq1 : q.1 = finSumFinEquiv (.inl qC.1) := congrArg Sigma.fst hq'.symm
        exact h_no_out k ((hR_out k (finSumFinEquiv (.inl qC.1)) (by rw [hc])).mp (hq1 ▸ hreach))
      | inl idx =>
        obtain ⟨o | i, rfl⟩ := finSumFinEquiv.surjective idx
        · rw [heq, plug2_wire_right_to_ext C R hRj hc] at hq; cases hq
        · have hi : i = 0 := Subsingleton.elim i 0; subst hi
          rw [heq, plug2_wire_right_to_cut C R hRj hc hRw] at hq; injection hq with hq'
          have hq1 : q.1 = finSumFinEquiv (.inr r0) := congrArg Sigma.fst hq'.symm
          exact h_no_out k ((hR_out k (finSumFinEquiv (.inr r0))
            (by rw [hc]; exact ⟨rfl, rfl⟩)).mp (hq1 ▸ hreach))
  · classical
    let sC := Finset.univ.filter fun w : Fin C.numNodes ↦ C.node w = .abs ∧ CReachesCut C w
    have hR_le : absAboveFanOut (plug C R) ≤ sC.card :=
      absAboveFanOut_le_of_inj (plugInLEmb C R) sC fun x ⟨hx, f, hf, hr⟩ ↦ by
        obtain ⟨w | u, rfl⟩ := finSumFinEquiv.surjective x
        · obtain ⟨wf | uf, rfl⟩ := finSumFinEquiv.surjective f
          · exact absurd ((plug_node_inl C R wf).symm.trans hf) (hC_fo wf)
          · obtain rfl : uf = ⟨0, hR1.symm ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := uf.isLt; omega)
            exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (plug_node_inl C R w).symm.trans hx, (hR_r w).mp hr⟩, rfl⟩
        · obtain rfl : u = ⟨0, hR1.symm ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := u.isLt; omega)
          have hfo := (plug_node_inr C R _).trans (hnode0 R hR hR1)
          rw [hx] at hfo; cases hfo
    have hL_ge : sC.card ≤ absAboveFanOut (plug C L) :=
      card_le_absAboveFanOut_of_inj (plugInLEmb C L) sC fun w hw ↦ by
        rw [Finset.mem_filter] at hw
        exact ⟨(plug_node_inl C L w).trans hw.2.1,
          finSumFinEquiv (.inr ⟨0, hL1.symm ▸ Nat.zero_lt_one⟩),
          (plug_node_inr C L _).trans (hnode0 L hL hL1), (hL_r w).mpr hw.2.2⟩
    have hbound := hinv.bound
    rw [countNodes_plug', hR_abs]; rw [countNodes_plug', hL_abs] at hbound; omega

private lemma distAbs_step {α : Type u} (C : Mol α (0 + 3) (2 + 1))
    (hinv : GarbMultiplierInv (plug C distAbsLHS)) : GarbMultiplierInv (plug C distAbsRHS) := by
  have hL_cnt' : ∀ p, (distAbsLHS (α := α)).countNodes p =
      (if p .abs then 1 else 0) + ((if p .fanOut then 1 else 0) + 0) := fun p ↦ by
    change (comp (absNode (α := α)) (tensor fanOutNode idWire)).countNodes p = _
    rw [countNodes_comp', countNodes_tensor, countNodes_absNode, countNodes_fanOutNode,
      countNodes_zero _ rfl]
  have hL_cnt : (distAbsLHS (α := α)).countNodes isFanOutKind = 1 ∧
      (distAbsLHS (α := α)).countNodes isAbsKind = 1 :=
    ⟨by rw [hL_cnt']; rfl, by rw [hL_cnt']; rfl⟩
  have hR_cnt' : ∀ p, (distAbsRHS (α := α)).countNodes p =
      (if p .fanOut then 1 else 0) + (((if p .abs then 1 else 0) + (if p .abs then 1 else 0)) +
        (0 + (0 + (0 + (if p .fanIn then 1 else 0))))) := fun p ↦ by
    change (comp (fanOutNode (α := α)) (comp (tensor absNode absNode) (comp swapMiddleFour
      (tensor (idMol 2) (comp swapMol fanInNode))))).countNodes p = _
    rw [countNodes_comp', countNodes_comp', countNodes_tensor, countNodes_comp',
      countNodes_tensor, countNodes_comp', countNodes_fanOutNode, countNodes_absNode,
      countNodes_fanInNode, countNodes_zero _ rfl, countNodes_zero _ rfl, countNodes_zero _ rfl]
  have hR_cnt : (distAbsRHS (α := α)).countNodes isFanOutKind = 1 ∧
      (distAbsRHS (α := α)).countNodes isAbsKind = 2 ∧
      (distAbsRHS (α := α)).countNodes isAppKind = 0 :=
    ⟨by rw [hR_cnt']; rfl, by rw [hR_cnt']; rfl, by rw [hR_cnt']; rfl⟩
  have hC_app : C.countNodes isAppKind = 0 := by
    have := hinv.noApp; rw [countNodes_plug'] at this; omega
  have hC_fo0 : C.countNodes isFanOutKind = 0 := by
    have := hinv.fanOutLe; rw [countNodes_plug', hL_cnt.1] at this; omega
  have hC_fo : ∀ w : Fin C.numNodes, C.node w ≠ .fanOut := fun w hw ↦ by
    have := pos_countNodes_of_node isFanOutKind w (by simp [isFanOutKind, hw]); omega
  have hL_step01 : MainStep (plug C distAbsLHS)
      (finSumFinEquiv (.inr ⟨0, Nat.zero_lt_two⟩))
      (finSumFinEquiv (.inr ⟨1, Nat.one_lt_two⟩)) := by
    have h0P : 0 < ((plug C distAbsLHS).node
        (finSumFinEquiv (.inr ⟨0, Nat.zero_lt_two⟩))).outArity := by
      rw [plug_node_inr, distAbsLHS_node0]; exact Nat.zero_lt_two
    refine .inl ⟨(plug_node_inr C distAbsLHS _).trans distAbsLHS_node0, h0P,
      tensorInEquiv C distAbsLHS (.inr ⟨⟨1, Nat.one_lt_two⟩,
        ⟨0, by rw [distAbsLHS_node1]; exact Nat.zero_lt_one⟩⟩), ?_, rfl⟩
    have heq : (⟨finSumFinEquiv (.inr ⟨0, Nat.zero_lt_two⟩), ⟨0, h0P⟩⟩ :
        NodeOutPort (plug C distAbsLHS).node) =
        tensorOutEquiv C distAbsLHS (.inr ⟨⟨0, Nat.zero_lt_two⟩,
          ⟨0, by rw [distAbsLHS_node0]; exact Nat.zero_lt_two⟩⟩) := sigma_fin_ext rfl rfl
    rw [heq]; exact plug2_wire_inr_inr C distAbsLHS distAbsLHS_wire_abs_fanOut
  have hL_char := plug2_one_in_char C distAbsLHS hC_fo ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩
    (by rw [distAbsLHS_node0]; exact Nat.zero_lt_one) distAbsLHS_wire_in0 (.single hL_step01)
  have hR_char := plug2_one_in_char C distAbsRHS hC_fo (dIdx 0) (dIdx 0)
    (by rw [distAbsRHS_node0]; exact Nat.zero_lt_one) distAbsRHS_wire_in0 .refl
  have h_no_out : ∀ k : Fin 3, (k = 0 ∨ k = 1) → ¬ COutReachesCut C k := by
    intro k hk hcut
    have hLj : ∃ j : Fin ((distAbsLHS (α := α)).node ⟨1, Nat.one_lt_two⟩).outArity,
        (distAbsLHS (α := α)).wire (.inr ⟨⟨1, Nat.one_lt_two⟩, j⟩) = .inl k := by
      rcases hk with rfl | rfl
      · exact ⟨⟨0, by rw [distAbsLHS_node1]; exact Nat.zero_lt_two⟩, distAbsLHS_wire_fanOut0⟩
      · exact ⟨⟨1, by rw [distAbsLHS_node1]; exact Nat.one_lt_two⟩, distAbsLHS_wire_fanOut1⟩
    rcases hLj with ⟨j, hLj⟩
    let jP : Fin ((plug C distAbsLHS).node (finSumFinEquiv (.inr ⟨1, Nat.one_lt_two⟩))).outArity :=
      Fin.cast (congrArg NodeKind.outArity (plug_node_inr C distAbsLHS _).symm) j
    have hfP : (plug C distAbsLHS).node (finSumFinEquiv (.inr ⟨1, Nat.one_lt_two⟩)) = .fanOut :=
      (plug_node_inr C distAbsLHS _).trans distAbsLHS_node1
    have heq : (⟨finSumFinEquiv (.inr ⟨1, Nat.one_lt_two⟩), jP⟩ :
        NodeOutPort (plug C distAbsLHS).node) =
        tensorOutEquiv C distAbsLHS (.inr ⟨⟨1, Nat.one_lt_two⟩, j⟩) := sigma_fin_ext rfl rfl
    cases hc : C.wire (.inl (finSumFinEquiv (.inr k))) with
    | inr qC =>
      have hq := plug2_wire_right_to_left C distAbsLHS hLj hc; rw [← heq] at hq
      exact hinv.fanOutAcyclic (finSumFinEquiv (.inr ⟨1, Nat.one_lt_two⟩)) hfP jP _ hq
        (finSumFinEquiv (.inr ⟨1, Nat.one_lt_two⟩)) hfP
        ((hL_char.2 k (finSumFinEquiv (.inl qC.1)) (by rw [hc])).mpr hcut)
    | inl idx =>
      obtain ⟨o | i, rfl⟩ := finSumFinEquiv.surjective idx
      · dsimp only [COutReachesCut] at hcut; rw [hc] at hcut; cases finSumFinEquiv.injective hcut
      · have hi : i = 0 := Subsingleton.elim i 0; subst hi
        have hq := plug2_wire_right_to_cut C distAbsLHS hLj hc distAbsLHS_wire_in0
        rw [← heq] at hq
        exact hinv.fanOutAcyclic (finSumFinEquiv (.inr ⟨1, Nat.one_lt_two⟩)) hfP jP _ hq
          (finSumFinEquiv (.inr ⟨1, Nat.one_lt_two⟩)) hfP (.single hL_step01)
  have hR_abs_no_reach : ∀ (u : Fin (distAbsRHS (α := α)).numNodes),
      u = dIdx 1 ∨ u = dIdx 2 →
      ¬ MainReach (plug C distAbsRHS) (finSumFinEquiv (.inr u))
        (finSumFinEquiv (.inr (dIdx 0))) := by
    intro u hu hreach
    have hk : ∃ k : Fin 3, (k = 0 ∨ k = 1) ∧ ∃ h0 : 0 < ((distAbsRHS (α := α)).node u).outArity,
        (distAbsRHS (α := α)).wire (.inr ⟨u, ⟨0, h0⟩⟩) = .inl k := by
      rcases hu with rfl | rfl
      · exact ⟨0, .inl rfl, by rw [distAbsRHS_node1]; exact Nat.zero_lt_two,
          distAbsRHS_wire_abs1_out0⟩
      · exact ⟨1, .inr rfl, by rw [distAbsRHS_node2]; exact Nat.zero_lt_two,
          distAbsRHS_wire_abs2_out0⟩
    rcases hk with ⟨k, hk01, h0R, hRk⟩
    have hnotfo : (distAbsRHS (α := α)).node u ≠ .fanOut := by
      rcases hu with rfl | rfl <;> (first | rw [distAbsRHS_node1] | rw [distAbsRHS_node2]) <;>
        exact by rintro ⟨⟩
    rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨y, hstep, htail⟩
    · rcases hu with rfl | rfl <;>
        cases Fin.val_eq_of_eq (Sum.inr.inj (finSumFinEquiv.injective hEq))
    rcases hstep with ⟨_, h0, q, hq, rfl⟩ | ⟨hfo, _⟩
    · have heq : (⟨finSumFinEquiv (.inr u), ⟨0, h0⟩⟩ : NodeOutPort (plug C distAbsRHS).node) =
          tensorOutEquiv C distAbsRHS (.inr ⟨u, ⟨0, h0R⟩⟩) := sigma_fin_ext rfl rfl
      cases hc : C.wire (.inl (finSumFinEquiv (.inr k))) with
      | inr qC =>
        rw [heq, plug2_wire_right_to_left C distAbsRHS hRk hc] at hq; injection hq with hq'
        have hq1 : q.1 = finSumFinEquiv (.inl qC.1) := congrArg Sigma.fst hq'.symm
        exact h_no_out k hk01
          ((hR_char.2 k (finSumFinEquiv (.inl qC.1)) (by rw [hc])).mp (hq1 ▸ htail))
      | inl idx =>
        obtain ⟨o | i, rfl⟩ := finSumFinEquiv.surjective idx
        · rw [heq, plug2_wire_right_to_ext C distAbsRHS hRk hc] at hq; cases hq
        · exact h_no_out k hk01 (by simp [COutReachesCut, hc, Subsingleton.elim i 0])
    · exact absurd ((plug_node_inr C distAbsRHS u).symm.trans hfo) hnotfo
  have hd_fo : ∀ u : Fin (distAbsRHS (α := α)).numNodes,
      (distAbsRHS (α := α)).node u = .fanOut → u = dIdx 0 := fun u hu ↦ by
    rcases distAbsRHS_node_cases u with rfl | rfl | rfl | rfl <;> first | rfl | cases hu
  refine ⟨by rw [countNodes_plug', hC_app, hR_cnt.2.2],
    by rw [countNodes_plug', hC_fo0, hR_cnt.1], ?_, ?_⟩
  · intro f hf j q hq f' hf' hreach
    obtain ⟨w | u, rfl⟩ := finSumFinEquiv.surjective f <;>
      obtain ⟨w' | u', rfl⟩ := finSumFinEquiv.surjective f'
    · exact absurd ((plug_node_inl C distAbsRHS w).symm.trans hf) (hC_fo w)
    · exact absurd ((plug_node_inl C distAbsRHS w).symm.trans hf) (hC_fo w)
    · exact absurd ((plug_node_inl C distAbsRHS w').symm.trans hf') (hC_fo w')
    · obtain rfl := hd_fo u ((plug_node_inr C distAbsRHS u).symm.trans hf)
      obtain rfl := hd_fo u' ((plug_node_inr C distAbsRHS u').symm.trans hf')
      rcases j with ⟨jv, hjv⟩
      have h2 : jv < 2 := by rw [plug_node_inr, distAbsRHS_node0] at hjv; exact hjv
      rcases fin2_cases ⟨jv, h2⟩ with h0 | h1
      · obtain rfl : jv = 0 := Fin.val_eq_of_eq h0
        have heq : (⟨finSumFinEquiv (.inr (dIdx 0)), ⟨0, hjv⟩⟩ :
            NodeOutPort (plug C distAbsRHS).node) = tensorOutEquiv C distAbsRHS
              (.inr ⟨dIdx 0, ⟨0, by rw [distAbsRHS_node0]; exact Nat.zero_lt_two⟩⟩) :=
          sigma_fin_ext rfl rfl
        rw [heq, plug2_wire_inr_inr C distAbsRHS distAbsRHS_wire_fanOut0] at hq
        injection hq with hq'
        have hq1 : q.1 = finSumFinEquiv (.inr (dIdx 1)) := congrArg Sigma.fst hq'.symm
        exact hR_abs_no_reach (dIdx 1) (.inl rfl) (hq1 ▸ hreach)
      · obtain rfl : jv = 1 := Fin.val_eq_of_eq h1
        have heq : (⟨finSumFinEquiv (.inr (dIdx 0)), ⟨1, hjv⟩⟩ :
            NodeOutPort (plug C distAbsRHS).node) = tensorOutEquiv C distAbsRHS
              (.inr ⟨dIdx 0, ⟨1, by rw [distAbsRHS_node0]; exact Nat.one_lt_two⟩⟩) :=
          sigma_fin_ext rfl rfl
        rw [heq, plug2_wire_inr_inr C distAbsRHS distAbsRHS_wire_fanOut1] at hq
        injection hq with hq'
        have hq1 : q.1 = finSumFinEquiv (.inr (dIdx 2)) := congrArg Sigma.fst hq'.symm
        exact hR_abs_no_reach (dIdx 2) (.inr rfl) (hq1 ▸ hreach)
  · classical
    let sC := Finset.univ.filter fun w : Fin C.numNodes ↦ C.node w = .abs ∧ CReachesCut C w
    have hR_le : absAboveFanOut (plug C distAbsRHS) ≤ sC.card :=
      absAboveFanOut_le_of_inj (plugInLEmb C distAbsRHS) sC fun x ⟨hx, f, hf, hr⟩ ↦ by
        obtain ⟨w | u, rfl⟩ := finSumFinEquiv.surjective x <;>
          obtain ⟨wf | uf, rfl⟩ := finSumFinEquiv.surjective f
        · exact absurd ((plug_node_inl C distAbsRHS wf).symm.trans hf) (hC_fo wf)
        · have huf := hd_fo uf ((plug_node_inr C distAbsRHS uf).symm.trans hf); subst huf
          exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (plug_node_inl C distAbsRHS w).symm.trans hx, (hR_char.1 w).mp hr⟩, rfl⟩
        · exact absurd ((plug_node_inl C distAbsRHS wf).symm.trans hf) (hC_fo wf)
        · have huf := hd_fo uf ((plug_node_inr C distAbsRHS uf).symm.trans hf); subst huf
          have hxR := (plug_node_inr C distAbsRHS u).symm.trans hx
          rcases distAbsRHS_node_cases u with rfl | rfl | rfl | rfl
          · rw [distAbsRHS_node0] at hxR; cases hxR
          · exact absurd hr (hR_abs_no_reach (dIdx 1) (.inl rfl))
          · exact absurd hr (hR_abs_no_reach (dIdx 2) (.inr rfl))
          · rw [distAbsRHS_node3] at hxR; cases hxR
    let u0 : Fin (plug C distAbsLHS).numNodes := finSumFinEquiv (.inr ⟨0, Nat.zero_lt_two⟩)
    have hu0 : u0 ∉ sC.map (plugInLEmb C distAbsLHS) := by
      simp only [Finset.mem_map, plugInLEmb, not_exists, not_and]
      intro _ _ h; cases finSumFinEquiv.injective h
    have hL_ge : sC.card + 1 ≤ absAboveFanOut (plug C distAbsLHS) := by
      have hle := card_le_absAboveFanOut_of_inj (Function.Embedding.refl _)
        (insert u0 (sC.map (plugInLEmb C distAbsLHS))) fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ⟨(plug_node_inr C distAbsLHS _).trans distAbsLHS_node0,
              finSumFinEquiv (.inr ⟨1, Nat.one_lt_two⟩),
              (plug_node_inr C distAbsLHS _).trans distAbsLHS_node1, .single hL_step01⟩
          · rcases Finset.mem_map.mp hx' with ⟨w, hw, rfl⟩
            rw [Finset.mem_filter] at hw
            exact ⟨(plug_node_inl C distAbsLHS w).trans hw.2.1,
              finSumFinEquiv (.inr ⟨1, Nat.one_lt_two⟩),
              (plug_node_inr C distAbsLHS _).trans distAbsLHS_node1, (hL_char.1 w).mpr hw.2.2⟩
      rw [Finset.card_insert_of_notMem hu0, Finset.card_map] at hle; exact hle
    have hbound := hinv.bound
    rw [countNodes_plug', hL_cnt.2] at hbound; rw [countNodes_plug', hR_cnt.2.1]; omega

private lemma pruneFanIn_step {α : Type u} (C : Mol α (0 + 0) (2 + 2))
    (hinvL : GarbMultiplierInv (plug C pruneFanInLHS)) :
    GarbMultiplierInv (plug C pruneFanInRHS) := by
  let L₀ : Mol α 2 0 := comp fanInNode terminalNode
  let R₀ : Mol α 2 0 := tensor terminalNode terminalNode
  change GarbMultiplierInv (plug C L₀) at hinvL; change GarbMultiplierInv (plug C R₀)
  have hLno : ∀ u : Fin L₀.numNodes, L₀.node u ≠ .abs ∧ L₀.node u ≠ .fanOut := fun ⟨u, hu⟩ ↦ by
    change u < 2 at hu
    match u with
    | 0 | 1 => exact ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
    | _ + 2 => omega
  have hRno : ∀ u : Fin R₀.numNodes, R₀.node u ≠ .abs ∧ R₀.node u ≠ .fanOut := fun ⟨u, hu⟩ ↦ by
    change u < 2 at hu
    match u with
    | 0 | 1 => exact ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
    | _ + 2 => omega
  exact plug2_zero_out_step C L₀ R₀ hinvL
    (fun u ↦ (hLno u).2) (fun u hu ↦ absurd hu (hLno u).1)
    (fun u ↦ (hRno u).2) (fun u hu ↦ absurd hu (hRno u).1)
    (by change (tensor (terminalNode (α := α)) terminalNode).countNodes _ = _
        rw [countNodes_tensor, countNodes_terminalNode]; rfl)
    (by change (tensor (terminalNode (α := α)) terminalNode).countNodes _ ≤
          (comp (fanInNode (α := α)) terminalNode).countNodes _
        rw [countNodes_comp', countNodes_tensor, countNodes_fanInNode, countNodes_terminalNode]
        simp [isAbsKind_fanIn, isAbsKind_terminal])

private lemma pruneAbs_step {α : Type u} (C : Mol α (0 + 0) (2 + 1))
    (hinvL : GarbMultiplierInv (plug C pruneAbsLHS)) :
    GarbMultiplierInv (plug C pruneAbsRHS) := by
  let T₂ : Mol α 2 0 := tensor terminalNode terminalNode
  let L₀ : Mol α 1 0 := comp absNode T₂
  change GarbMultiplierInv (plug C L₀) at hinvL
  change GarbMultiplierInv (plug C (terminalNode (α := α)))
  have hLfo : ∀ u : Fin L₀.numNodes, L₀.node u ≠ .fanOut := fun ⟨u, hu⟩ ↦ by
    change u < 3 at hu
    match u with
    | 0 | 1 | 2 => rintro ⟨⟩
    | _ + 3 => omega
  exact plug2_zero_out_step C L₀ terminalNode hinvL hLfo
    (fun ⟨u, hu⟩ heq h0 ↦ by
      change u < 3 at hu
      match u with
      | 0 =>
        have hq : T₂.wire (.inl (0 : Fin 2)) = .inr (tensorInEquiv terminalNode terminalNode
            (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)) := by
          change (tensor (terminalNode (α := α)) terminalNode).wire (.inl 0) = _
          rw [show (0 : Fin 2) = finSumFinEquiv (m := 1) (n := 1) (.inl 0) from Fin.ext rfl,
            tensor_wire_inl_inl]; rfl
        have hstep := comp_wire_internal_step absNode T₂
          (pA := ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩) rfl hq
        have heqP : (⟨⟨0, hu⟩, ⟨0, h0⟩⟩ : NodeOutPort L₀.node) = tensorOutEquiv absNode T₂
            (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩) := sigma_fin_ext rfl rfl
        have ht : L₀.node (tensorInEquiv absNode T₂ (.inr
            (tensorInEquiv terminalNode terminalNode
              (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)))).1 = .terminal := rfl
        refine ⟨_, (congrArg L₀.wire (congrArg Sum.inr heqP)).trans hstep, ?_, ?_⟩ <;>
          · rw [ht]; rintro ⟨⟩
      | 1 | 2 => cases heq
      | _ + 3 => omega)
    (fun u h ↦ by cases h) (fun u h _ ↦ by cases h) (by rw [countNodes_terminalNode]; rfl)
    (by change (terminalNode (α := α)).countNodes _ ≤
          (comp (absNode (α := α)) (tensor terminalNode terminalNode)).countNodes _
        rw [countNodes_comp', countNodes_tensor, countNodes_absNode, countNodes_terminalNode]
        simp [isAbsKind_abs, isAbsKind_terminal])

private lemma fanOutOne_to_zero {α : Type u} {a b : ℕ} (C : Mol α (0 + b) (2 + a))
    (L R : Mol α a b) (hinv : GarbMultiplierInv (plug C L))
    (hL : L.countNodes isFanOutKind = 1) (hLa : L.countNodes isAbsKind = 0)
    (hR : R.numNodes = 0) : GarbMultiplierInv (plug C R) :=
  plug2_fanOutZero_step_of_zero C L R hinv hL (countNodes_zero _ hR) hLa
    (countNodes_zero _ hR) (countNodes_zero _ hR)

private lemma phi_step {α : Type u} (C : Mol α (0 + 2) (2 + 2))
    (hinvL : GarbMultiplierInv (plug C phiLHS)) : GarbMultiplierInv (plug C phiRHS) :=
  fanOutOne_to_zero C phiLHS phiRHS hinvL
    (by change (comp (fanInNode (α := α)) fanOutNode).countNodes _ = 1
        rw [countNodes_comp', countNodes_fanInNode, countNodes_fanOutNode]; rfl)
    (by change (comp (fanInNode (α := α)) fanOutNode).countNodes _ = 0
        rw [countNodes_comp', countNodes_fanInNode, countNodes_fanOutNode]; rfl) rfl

private lemma pruneFanOutLeft_step {α : Type u} (C : Mol α (0 + 1) (2 + 1))
    (hinvL : GarbMultiplierInv (plug C pruneFanOutLeftLHS)) :
    GarbMultiplierInv (plug C pruneFanOutLeftRHS) :=
  fanOutOne_to_zero C pruneFanOutLeftLHS pruneFanOutLeftRHS hinvL
    (by change (comp (fanOutNode (α := α)) (tensor terminalNode idWire)).countNodes _ = 1
        rw [countNodes_comp', countNodes_tensor, countNodes_fanOutNode,
          countNodes_terminalNode, countNodes_zero _ rfl]; rfl)
    (by change (comp (fanOutNode (α := α)) (tensor terminalNode idWire)).countNodes _ = 0
        rw [countNodes_comp', countNodes_tensor, countNodes_fanOutNode,
          countNodes_terminalNode, countNodes_zero _ rfl]; rfl) rfl

private lemma pruneFanOutRight_step {α : Type u} (C : Mol α (0 + 1) (2 + 1))
    (hinvL : GarbMultiplierInv (plug C pruneFanOutRightLHS)) :
    GarbMultiplierInv (plug C pruneFanOutRightRHS) :=
  fanOutOne_to_zero C pruneFanOutRightLHS pruneFanOutRightRHS hinvL
    (by change (comp (fanOutNode (α := α)) (tensor idWire terminalNode)).countNodes _ = 1
        rw [countNodes_comp', countNodes_tensor, countNodes_fanOutNode,
          countNodes_zero _ rfl, countNodes_terminalNode]; rfl)
    (by change (comp (fanOutNode (α := α)) (tensor idWire terminalNode)).countNodes _ = 0
        rw [countNodes_comp', countNodes_tensor, countNodes_fanOutNode,
          countNodes_zero _ rfl, countNodes_terminalNode]; rfl) rfl

private lemma loopElim_step {α : Type u} (C : Mol α (0 + 0) (2 + 0))
    (hinvL : GarbMultiplierInv (plug C loopMol)) :
    GarbMultiplierInv (plug C emptyMol) :=
  plug2_zero_out_step C (loopMol (α := α)) emptyMol hinvL
    (fun u ↦ Fin.elim0 u) (fun u _ _ ↦ Fin.elim0 u)
    (fun u ↦ Fin.elim0 u) (fun u _ _ ↦ Fin.elim0 u)
    (countNodes_zero _ rfl) (by rw [countNodes_zero _ rfl, countNodes_zero _ rfl])

private lemma coAssoc_plus_absurd {α : Type u} (C : Mol α (0 + 3) (2 + 1))
    (hinvL : GarbMultiplierInv (plug C coAssocLHS)) : False := by
  have h2 := (baseRule_coAssoc_fanOut (α := α)).1
  have hle := hinvL.fanOutLe; rw [countNodes_plug'] at hle; omega

private lemma coAssoc_minus_absurd {α : Type u} (C : Mol α (0 + 3) (2 + 1))
    (hinvL : GarbMultiplierInv (plug C coAssocRHS)) : False := by
  have h2 := (baseRule_coAssoc_fanOut (α := α)).2
  have hle := hinvL.fanOutLe; rw [countNodes_plug'] at hle; omega

private lemma garbMultiplierInv_of_baseRule_plus {α : Type u} (r : BaseRule)
    (C : Mol α (0 + r.outPorts) (2 + r.inPorts))
    (hinvL : GarbMultiplierInv (plug C r.lhs)) : GarbMultiplierInv (plug C r.rhs) := by
  cases r with
  | beta =>
    have := baseRule_app_pos (α := α) .beta (.inl rfl)
    have := hinvL.noApp; rw [countNodes_plug'] at this; omega
  | distApp =>
    have := baseRule_app_pos (α := α) .distApp (.inr (.inl rfl))
    have := hinvL.noApp; rw [countNodes_plug'] at this; omega
  | pruneApp =>
    have := baseRule_app_pos (α := α) .pruneApp (.inr (.inr rfl))
    have := hinvL.noApp; rw [countNodes_plug'] at this; omega
  | coAssoc => exact absurd hinvL (coAssoc_plus_absurd C)
  | phi => exact phi_step C hinvL
  | pruneFanOutLeft => exact pruneFanOutLeft_step C hinvL
  | pruneFanOutRight => exact pruneFanOutRight_step C hinvL
  | coComm => exact coComm_step C coCommLHS coCommRHS (.inl rfl) (.inr rfl) hinvL
  | distAbs => exact distAbs_step C hinvL
  | pruneFanIn => exact pruneFanIn_step C hinvL
  | pruneAbs => exact pruneAbs_step C hinvL
  | loopElim => exact loopElim_step C hinvL

private lemma garbMultiplierInv_of_forwardMove {α : Type u} {M₁ M₂ : Mol α 0 2}
    (h1 : GarbMultiplierInv M₁) (hm : ForwardMove M₁ M₂) : GarbMultiplierInv M₂ := by
  rcases hm with ⟨e, he, C, hC₁, hC₂⟩
  have hinvL := garbMultiplierInv_of_molIso hC₁ h1
  have hinvR : GarbMultiplierInv (plug C e.rhs) := by
    rcases e with ⟨r, pol⟩
    have hfwd : pol = .plus ∨ r = .coComm ∨ r = .coAssoc := he
    rcases hfwd with rfl | rfl | rfl
    · exact garbMultiplierInv_of_baseRule_plus r C hinvL
    · cases pol with
      | plus => exact coComm_step C coCommLHS coCommRHS (.inl rfl) (.inr rfl) hinvL
      | minus => exact coComm_step C coCommRHS coCommLHS (.inr rfl) (.inl rfl) hinvL
    · cases pol
      · exact absurd hinvL (coAssoc_plus_absurd C)
      · exact absurd hinvL (coAssoc_minus_absurd C)
  exact garbMultiplierInv_of_molIso hC₂.symm hinvR

private lemma garbMultiplierInv_of_forwardReduces {α : Type u} {M₁ M₂ : Mol α 0 2}
    (h1 : GarbMultiplierInv M₁) (hred : ForwardReduces M₁ M₂) : GarbMultiplierInv M₂ := by
  induction hred with
  | iso hi => exact garbMultiplierInv_of_molIso hi h1
  | step hm _ ih => exact ih (garbMultiplierInv_of_forwardMove h1 hm)

/-- Reduced combinator molecule `bGarb` (`K K K ↠ bGarb`) is not a multiplier under
local forward CCM moves (`(comp bGarb fanOutNode)` caps total `.abs` nodes at `6`, whereas
`tensor bGarb bGarb` has `8` `.abs` nodes). -/
theorem not_isMultiplier_bGarb {α : Type u} : ¬ IsMultiplier (bGarb (α := α)) := by
  intro hm
  have hinv := garbMultiplierInv_of_forwardReduces comp_bGarb_fanOut_inv hm
  have h8 : (tensor (bGarb (α := α)) bGarb).countNodes isAbsKind = 8 := by
    rw [countNodes_tensor, countNodes_bGarb, countNodes_kMol]; rfl
  have hbound := hinv.bound; omega

end

end Papers.arxiv_1309_6914
