module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.Combinators
public import Papers.arxiv_1309_6914.Disentangle

import Mathlib.Tactic.FinCases

/-!
# Combinator Multipliers and Weak Operational Reduction Laws

This module proves that `wPrimeMol`, `iMol`, `wMol`, `trace 1 absNode`, `falseMol`, and
`ifThenElseMol` are multipliers (`bckw_4.jpg`, `ad_1.jpg`) and establishes direct forward weak
reduction laws in `ForwardReduces` and `ForwardGarbReduces` for `B, C, K, W', I, W, TRUE, FALSE`
and `IFTHENELSE` (Theorem 4.2, `bckw_112.jpg`, `bck_113.jpg`) of Marius Buliga, *Chemical
concrete machine* (`arXiv:1309.6914v1`), under standard Lean axioms:

1. **Remaining multipliers (`wPrimeMol_isMultiplier`, `iMol_isMultiplier`, `wMol_isMultiplier`,
   `trace_absNode_isMultiplier`, `falseMol_isMultiplier`, `ifThenElseMol_isMultiplier`)**:
   Derives `wPrimeMol_isMultiplier` from `dupApp_isPropagator` (`bckw_7.jpg`,
   `forwardReduces_disentangle`) and `trace_absLadder_isMultiplier`, and lifts across `appMol`.
2. **Curried abstraction & pruned-variable contractions (`beta_abs_trace_two`,
   `beta_abs_trace_three`, `beta_absTerm`)**:
   Contracts `2`- and `3`-argument traced abstraction ladders and terminated bound variables.
3. **Combinator and Church conditional reductions (`bMol_forwardReduces`, `cMol_forwardReduces`,
   `wPrimeMol_forwardReduces`, `kMol_forwardGarbReduces`, `falseMol_forwardGarbReduces`,
   `iMol_forwardGarbReduces`, `wMol_forwardGarbReduces`, `ifThenElse_true_forwardReduces`,
   `ifThenElse_false_forwardReduces`)**:
   Exact operational `β⁺` and `GARB` reduction laws for `B, C, K, W', I, W` and Church boolean
   conditionals (`bckw_112.jpg`, `bck_113.jpg`).

## Main declarations

- `Papers.«arxiv-1309.6914».wPrimeMol_isMultiplier`,
  `Papers.«arxiv-1309.6914».wMol_isMultiplier`,
  `Papers.«arxiv-1309.6914».ifThenElseMol_isMultiplier`: multiplier theorems (`bckw_4.jpg`).
- `Papers.«arxiv-1309.6914».bMol_forwardReduces`,
  `Papers.«arxiv-1309.6914».cMol_forwardReduces`,
  `Papers.«arxiv-1309.6914».wPrimeMol_forwardReduces`,
  `Papers.«arxiv-1309.6914».kMol_forwardGarbReduces`,
  `Papers.«arxiv-1309.6914».wMol_forwardGarbReduces`: weak combinator reduction laws.
- `Papers.«arxiv-1309.6914».ifThenElse_true_betaReduces`,
  `Papers.«arxiv-1309.6914».ifThenElse_true_forwardReduces`,
  `Papers.«arxiv-1309.6914».ifThenElse_true_forwardGarbReduces`,
  `Papers.«arxiv-1309.6914».ifThenElse_false_betaReduces`,
  `Papers.«arxiv-1309.6914».ifThenElse_false_forwardReduces`,
  `Papers.«arxiv-1309.6914».ifThenElse_false_forwardGarbReduces`:
  `β⁺`-only and `GARB`-shedding `IFTHENELSE` conditional branching on `TRUE` and `FALSE`
  (`bckw_112.jpg`, `bck_113.jpg`).

## Source correspondence

- `concrete_machine.tex` (Section 4, lines 585–755,
  `bckw_4.jpg`, `bckw_7.jpg`, `bckw_112.jpg`, `bck_113.jpg`, Theorem 4.2): multiplier proofs,
  weak `B, C, K, W` reductions, and Church conditional evaluation (`arXiv:1309.6914v1`).

## Formalization notes

- **`W'` vs. Curry's `W` (`bckw_2.jpg` row 3, `bckw_4.jpg`)**: `wPrimeMol_isMultiplier` and
  `wPrimeMol_forwardReduces` formalize the `W'` diagram drawn in `bckw_2.jpg` and `bckw_4.jpg`,
  while `wMol_isMultiplier` and `wMol_forwardGarbReduces` establish the same for Curry's derived
  `W` combinator `wMol`.
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section RemainingMultipliers

private lemma equiv_eq_refl {n : ℕ} (e : Fin n ≃ Fin n) (h : ∀ x, (e x).val = x.val) :
    e = Equiv.refl (Fin n) := Equiv.ext fun x ↦ Fin.ext (h x)

/-- `wPrimeMol` is a multiplier (`bckw_4.jpg`: `4 δ⁺ + DISENTANGLE + 2 φ⁺`). -/
theorem wPrimeMol_isMultiplier {α : Type u} : IsMultiplier (wPrimeMol (α := α)) := by
  let W := comp (tensor (idWire (α := α)) dupApp : Mol α 2 2) appNode
  have hW : IsDistPropagator W :=
    (idWire_isDistPropagator.tensor dupApp_isPropagator.isDistPropagator).comp
      appNode_isDistPropagator
  refine (trace_absLadder_isMultiplier W hW).of_molIso ?_
  rw [equiv_eq_refl (finCastEquiv (Nat.zero_add 2).symm) fun x ↦ by fin_cases x <;> rfl]
  exact trace_congr 2 ((relabelMol_refl _).trans
    (comp_congr (MolIso.refl W) absLadder_two_iso_abs2Ladder))

/-- `iMol` (`(C K) K`) is a multiplier. -/
theorem iMol_isMultiplier {α : Type u} : IsMultiplier (iMol (α := α)) :=
  (cMol_isMultiplier.appMol kMol_isMultiplier).appMol kMol_isMultiplier

/-- Derived Curry duplicator `wMol` is a multiplier (Theorem 4.2, `ad_1.jpg`). -/
theorem wMol_isMultiplier {α : Type u} : IsMultiplier (wMol (α := α)) :=
  (bMol_isMultiplier.appMol ((cMol_isMultiplier.appMol bMol_isMultiplier).appMol
      (cMol_isMultiplier.appMol cMol_isMultiplier))).appMol
    ((bMol_isMultiplier.appMol wPrimeMol_isMultiplier).appMol
      (cMol_isMultiplier.appMol ((cMol_isMultiplier.appMol kMol_isMultiplier).appMol
        kMol_isMultiplier)))

/-- `trace 1 absNode` (`λy. y`) is a multiplier. -/
theorem trace_absNode_isMultiplier {α : Type u} : IsMultiplier (trace 1 (absNode (α := α))) := by
  have h1 : MolIso (absLadder (α := α) 1) absNode :=
    (comp_congr (MolIso.refl absNode) (tensor_idMol 1 1)).trans (comp_id_right absNode)
  refine (trace_absLadder_isMultiplier (idWire (α := α)) idWire_isDistPropagator).of_molIso ?_
  rw [equiv_eq_refl (finCastEquiv (Nat.zero_add 1).symm) fun x ↦ by fin_cases x; rfl]
  exact trace_congr 1 ((relabelMol_refl _).trans ((comp_id_left _).trans h1))

/-- Church boolean `falseMol` (`λx. λy. y`) is a multiplier. -/
theorem falseMol_isMultiplier {α : Type u} : IsMultiplier (falseMol (α := α)) :=
  trace_absNode_isMultiplier.comp_propagator absTerm_isPropagator

/-- Church conditional `ifThenElseMol` (`λc. λa. λb. c a b`) is a multiplier. -/
theorem ifThenElseMol_isMultiplier {α : Type u} : IsMultiplier (ifThenElseMol (α := α)) := by
  let C := comp (tensor (appNode (α := α)) idWire : Mol α 3 2) appNode
  have hC : IsDistPropagator C :=
    (appNode_isDistPropagator.tensor idWire_isDistPropagator).comp appNode_isDistPropagator
  refine (trace_absLadder_isMultiplier C hC).of_molIso ?_
  rw [equiv_eq_refl (finCastEquiv (Nat.zero_add 3).symm) fun x ↦ by fin_cases x <;> rfl]
  exact trace_congr 3 ((relabelMol_refl _).trans
    (comp_congr (MolIso.refl C) absLadder_three_iso_abs3Ladder))

end RemainingMultipliers

section CurriedBetaHelpers

private lemma idMol_one_iso {α : Type u} : MolIso (idMol (α := α) 1) idWire :=
  ⟨rfl, .refl _, fun v ↦ Fin.elim0 v, fun x ↦ by
    cases x with
    | inl i => fin_cases i; rfl
    | inr p => exact Fin.elim0 p.1⟩

private lemma tensor_emptyMol_left_one {α : Type u} (y : Mol α 0 1) :
    MolIso (tensor emptyMol y) y := by
  have h := tensor_emptyMol_left y
  rwa [equiv_eq_refl (finCastEquiv (Nat.zero_add 0).symm) fun x ↦ Fin.elim0 x,
    equiv_eq_refl (finCastEquiv (Nat.zero_add 1).symm) fun x ↦ by fin_cases x; rfl,
    relabelMol_refl_eq] at h

private lemma tensor_emptyMol_left_two {α : Type u} (p : Mol α 0 2) :
    MolIso (tensor emptyMol p) p := by
  have h := tensor_emptyMol_left p
  rwa [equiv_eq_refl (finCastEquiv (Nat.zero_add 0).symm) fun x ↦ Fin.elim0 x,
    equiv_eq_refl (finCastEquiv (Nat.zero_add 2).symm) fun x ↦ by fin_cases x <;> rfl,
    relabelMol_refl_eq] at h

private lemma emptyMol_iso_idMol_zero {α : Type u} : MolIso (emptyMol (α := α)) (idMol 0) :=
  molIso_empty_of_zero rfl rfl

private lemma comp_y_tensor_x_id {α : Type u} (x y : Mol α 0 1) :
    MolIso (comp y (tensor x (idWire (α := α)))) (tensor x y) := by
  have h0 : MolIso (comp emptyMol x) x :=
    (comp_congr emptyMol_iso_idMol_zero (MolIso.refl x)).trans (comp_id_left x)
  exact (comp_congr (tensor_emptyMol_left_one y).symm (MolIso.refl _)).trans
    ((tensor_comp emptyMol x y idWire).symm.trans (tensor_congr h0 (comp_id_right y)))

private lemma comp_p_tensor_x_id2 {α : Type u} (p : Mol α 0 2) (x : Mol α 0 1) :
    MolIso (comp p (tensor x (idMol (α := α) 2))) (tensor x p) := by
  have h0 : MolIso (comp emptyMol x) x :=
    (comp_congr emptyMol_iso_idMol_zero (MolIso.refl x)).trans (comp_id_left x)
  exact (comp_congr (tensor_emptyMol_left_two p).symm (MolIso.refl _)).trans
    ((tensor_comp emptyMol x p (idMol 2)).symm.trans (tensor_congr h0 (comp_id_right p)))

/-- Contraction of a `2`-variable traced abstraction ladder `trace 2 (comp B abs2Ladder)`
applied to `x₁` and `x₂` using only `β⁺` enzymes. -/
theorem beta_abs_trace_two_betaReduces {α : Type u} (B : Mol α 2 1) (x₁ x₂ : Mol α 0 1) :
    EnzymeReduces Enzyme.betaPlus
      (appMol (appMol (trace 2 (comp B abs2Ladder)) x₁) x₂) (comp (tensor x₁ x₂) B) := by
  have hwrap : MolIso
      (trace (1 + 1) (relabelMol (finCastEquiv (Nat.zero_add (1 + 1)).symm)
        (finCastEquiv (Nat.add_assoc 1 1 1))
        (comp (comp B absNode) (tensor absNode (idMol 1)))))
      (trace 2 (comp B abs2Ladder)) := by
    rw [equiv_eq_refl (finCastEquiv (Nat.zero_add (1 + 1)).symm) fun z ↦ by fin_cases z <;> rfl,
      equiv_eq_refl (finCastEquiv (Nat.add_assoc 1 1 1)) fun z ↦ by fin_cases z <;> rfl,
      relabelMol_refl_eq]
    exact trace_congr 2 ((comp_assoc B absNode (tensor absNode (idMol 1))).trans
      (comp_congr (MolIso.refl B) (comp_congr (MolIso.refl absNode)
        (tensor_congr (MolIso.refl absNode) idMol_one_iso))))
  have h1 : EnzymeReduces Enzyme.betaPlus
      (appMol (appMol (trace 2 (comp B abs2Ladder)) x₁) x₂)
      (appMol (trace 1 (comp (tensor x₁ (idMol 1)) (comp B absNode))) x₂) :=
    ((beta_abs_trace_betaReduces 1 (comp B absNode) x₁).congr_left
      (appMol_congr hwrap.symm (MolIso.refl x₁))).appMol (EnzymeReduces.refl _ x₂)
  have hmid : MolIso (trace 1 (comp (tensor x₁ (idMol 1)) (comp B absNode)))
      (trace 1 (comp (comp (tensor x₁ idWire) B) absNode)) :=
    trace_congr 1 ((comp_congr (tensor_congr (MolIso.refl x₁) idMol_one_iso)
      (MolIso.refl _)).trans (comp_assoc (tensor x₁ idWire) B absNode).symm)
  have h2 := (beta_abs_trace_zero_betaReduces (comp (tensor x₁ idWire) B) x₂).congr_left
    (appMol_congr hmid (MolIso.refl x₂))
  have h3 : MolIso (comp x₂ (comp (tensor x₁ idWire) B)) (comp (tensor x₁ x₂) B) :=
    (comp_assoc x₂ (tensor x₁ idWire) B).symm.trans
      (comp_congr (comp_y_tensor_x_id x₁ x₂) (MolIso.refl B))
  exact (h1.trans h2).congr_right h3

/-- Contraction of a `2`-variable traced abstraction ladder `trace 2 (comp B abs2Ladder)`
applied to `x₁` and `x₂`. -/
theorem beta_abs_trace_two {α : Type u} (B : Mol α 2 1) (x₁ x₂ : Mol α 0 1) :
    ForwardReduces (appMol (appMol (trace 2 (comp B abs2Ladder)) x₁) x₂)
      (comp (tensor x₁ x₂) B) :=
  (beta_abs_trace_two_betaReduces B x₁ x₂).toForwardReduces (Enzyme.isForward_plus .beta)

/-- Contraction of a `3`-variable traced abstraction ladder `trace 3 (comp B abs3Ladder)`
applied to `x₁`, `x₂`, and `x₃` using only `β⁺` enzymes. -/
theorem beta_abs_trace_three_betaReduces {α : Type u} (B : Mol α 3 1) (x₁ x₂ x₃ : Mol α 0 1) :
    EnzymeReduces Enzyme.betaPlus
      (appMol (appMol (appMol (trace 3 (comp B abs3Ladder)) x₁) x₂) x₃)
      (comp (tensor x₁ (tensor x₂ x₃)) B) := by
  let T₃ : Mol α 3 4 := tensor absNode (idMol 2)
  have habs : MolIso (comp (abs2Ladder (α := α)) T₃) abs3Ladder :=
    comp_assoc absNode (tensor absNode idWire) T₃
  have hwrap : MolIso
      (trace (1 + 2) (relabelMol (finCastEquiv (Nat.zero_add (1 + 2)).symm)
        (finCastEquiv (Nat.add_assoc 1 1 2))
        (comp (comp B abs2Ladder) (tensor absNode (idMol 2)))))
      (trace 3 (comp B abs3Ladder)) := by
    rw [equiv_eq_refl (finCastEquiv (Nat.zero_add (1 + 2)).symm) fun z ↦ by fin_cases z <;> rfl,
      equiv_eq_refl (finCastEquiv (Nat.add_assoc 1 1 2)) fun z ↦ by fin_cases z <;> rfl,
      relabelMol_refl_eq]
    exact trace_congr 3 ((comp_assoc B abs2Ladder T₃).trans (comp_congr (MolIso.refl B) habs))
  have h1 : EnzymeReduces Enzyme.betaPlus
      (appMol (appMol (appMol (trace 3 (comp B abs3Ladder)) x₁) x₂) x₃)
      (appMol (appMol (trace 2 (comp (tensor x₁ (idMol 2)) (comp B abs2Ladder))) x₂) x₃) :=
    (((beta_abs_trace_betaReduces 2 (comp B abs2Ladder) x₁).congr_left
      (appMol_congr hwrap.symm (MolIso.refl x₁))).appMol (EnzymeReduces.refl _ x₂)).appMol
      (EnzymeReduces.refl _ x₃)
  have hmid : MolIso (trace 2 (comp (tensor x₁ (idMol 2)) (comp B abs2Ladder)))
      (trace 2 (comp (comp (tensor x₁ (idMol 2)) B) abs2Ladder)) :=
    trace_congr 2 (comp_assoc (tensor x₁ (idMol 2)) B abs2Ladder).symm
  have h2 := (beta_abs_trace_two_betaReduces (comp (tensor x₁ (idMol 2)) B) x₂ x₃).congr_left
    (appMol_congr (appMol_congr hmid (MolIso.refl x₂)) (MolIso.refl x₃))
  have h3 : MolIso (comp (tensor x₂ x₃) (comp (@tensor α 0 1 2 2 x₁ (idMol 2)) B))
      (comp (@tensor α 0 1 0 2 x₁ (tensor x₂ x₃)) B) :=
    (comp_assoc (tensor x₂ x₃) (@tensor α 0 1 2 2 x₁ (idMol 2)) B).symm.trans
      (comp_congr (comp_p_tensor_x_id2 (tensor x₂ x₃) x₁) (MolIso.refl B))
  exact (h1.trans h2).congr_right h3

/-- Contraction of a `3`-variable traced abstraction ladder `trace 3 (comp B abs3Ladder)`
applied to `x₁`, `x₂`, and `x₃`. -/
theorem beta_abs_trace_three {α : Type u} (B : Mol α 3 1) (x₁ x₂ x₃ : Mol α 0 1) :
    ForwardReduces (appMol (appMol (appMol (trace 3 (comp B abs3Ladder)) x₁) x₂) x₃)
      (comp (tensor x₁ (tensor x₂ x₃)) B) :=
  (beta_abs_trace_three_betaReduces B x₁ x₂ x₃).toForwardReduces (Enzyme.isForward_plus .beta)

private lemma absTerm_app_iso_betaLHS {α : Type u} :
    MolIso (comp (tensor (absTerm (α := α)) idWire) appNode)
      (comp betaLHS (tensor idWire terminalNode)) := by
  let eSwap : Fin 3 ≃ Fin 3 := relabelRight 1 (finAddCommEquiv 1 1)
  let T₁ : Mol α 2 1 := tensor terminalNode idWire
  let T₂ : Mol α 2 1 := tensor idWire terminalNode
  let T₃ : Mol α 3 2 := tensor (idWire (α := α)) T₁
  let T₄ : Mol α 3 2 := tensor (idWire (α := α)) T₂
  have hterm : MolIso T₁ (relabelMol (finAddCommEquiv 1 1) (Equiv.refl (Fin 1)) T₂) := by
    have ht := (tensor_comm (idWire (α := α)) terminalNode).symm
    rwa [equiv_eq_refl (finAddCommEquiv 1 0) fun z ↦ by fin_cases z; rfl] at ht
  have ha1 : MolIso (tensor T₂ idWire) T₃ := by
    have ha := tensor_assoc (idWire (α := α)) terminalNode idWire
    rwa [equiv_eq_refl (finAddAssocEquiv 1 1 1) (finAddAssocEquiv_val 1 1 1),
      equiv_eq_refl (finAddAssocEquiv 1 0 1) (finAddAssocEquiv_val 1 0 1),
      relabelMol_refl_eq] at ha
  have ha2 : MolIso (tensor (tensor (idWire (α := α)) idWire) terminalNode) T₄ := by
    have ha := tensor_assoc (idWire (α := α)) idWire terminalNode
    rwa [equiv_eq_refl (finAddAssocEquiv 1 1 1) (finAddAssocEquiv_val 1 1 1),
      equiv_eq_refl (finAddAssocEquiv 1 1 0) (finAddAssocEquiv_val 1 1 0),
      relabelMol_refl_eq] at ha
  have hten1 : MolIso (tensor T₂ idWire)
      (relabelMol eSwap (Equiv.refl (Fin 2)) (tensor (tensor idWire idWire) terminalNode)) := by
    refine ha1.trans ((tensor_congr (MolIso.refl idWire) hterm).trans ?_)
    have htr : tensor (idWire (α := α)) (relabelMol (finAddCommEquiv 1 1) (Equiv.refl (Fin 1)) T₂) =
        relabelMol eSwap (Equiv.refl (Fin 2)) (tensor idWire T₂) := by
      rw [tensor_relabel_right, relabelRight_refl]
    rw [htr]
    exact relabelMol_congr eSwap (Equiv.refl (Fin 2)) ha2.symm
  have hmid : MolIso (comp (tensor T₂ idWire) appNode)
      (relabelMol eSwap (Equiv.refl (Fin 1)) (comp (tensor appNode idWire) T₂)) := by
    refine (comp_congr hten1 (MolIso.refl appNode)).trans
      ((comp_relabel_left eSwap (tensor (tensor idWire idWire) terminalNode) appNode).trans
        (relabelMol_congr eSwap (Equiv.refl (Fin 1)) ?_))
    have ha_app : MolIso (comp (tensor (idWire (α := α)) idWire) appNode) appNode :=
      (comp_congr (tensor_idMol 1 1) (MolIso.refl appNode)).trans (comp_id_left appNode)
    have ha := (comp_congr (MolIso.refl (tensor (tensor (idWire (α := α)) idWire) terminalNode))
        (tensor_emptyMol_right (appNode (α := α))).symm).trans
      ((comp_congr (MolIso.refl _) (tensor_congr (MolIso.refl appNode)
        emptyMol_iso_idMol_zero)).trans
        ((tensor_comp (tensor idWire idWire) appNode terminalNode (idMol 0)).symm.trans
          (tensor_congr ha_app (comp_id_right terminalNode))))
    have hb := (tensor_comp (appNode (α := α)) idWire idWire terminalNode).symm.trans
      (tensor_congr (comp_id_right appNode) (comp_id_left terminalNode))
    exact ha.trans hb.symm
  have hcomp : MolIso (comp (tensor (absTerm (α := α)) idWire) appNode)
      (comp (tensor absNode idWire) (relabelMol eSwap (Equiv.refl (Fin 1))
        (comp (tensor appNode idWire) T₂))) := by
    have h1 : MolIso (tensor (absTerm (α := α)) idWire)
        (comp (tensor absNode idWire) (tensor T₂ idWire)) :=
      (tensor_congr (MolIso.refl absTerm) (comp_id_right idWire).symm).trans
        (tensor_comp absNode T₂ idWire idWire)
    exact (comp_congr h1 (MolIso.refl appNode)).trans
      ((comp_assoc (tensor absNode idWire) (tensor T₂ idWire) appNode).trans
        (comp_congr (MolIso.refl (tensor absNode idWire)) hmid))
  have heSwap : eSwap.trans eSwap = Equiv.refl (Fin 3) :=
    Equiv.ext fun x ↦ by fin_cases x <;> rfl
  let M₂ : Mol α 3 1 := comp (tensor appNode idWire) T₂
  have hm := comp_relabel_mid eSwap (tensor (absNode (α := α)) idWire)
    (relabelMol eSwap (Equiv.refl (Fin 1)) M₂)
  rw [relabelMol_relabelMol_eq, heSwap, Equiv.refl_trans, relabelMol_refl_eq] at hm
  exact hcomp.trans (hm.symm.trans
    (comp_assoc (relabelMol (Equiv.refl (Fin 2)) eSwap (tensor absNode idWire))
      (tensor appNode idWire) T₂).symm)

/-- Contraction of a terminated bound variable `comp x absTerm` applied to `y` (`β⁺`-only). -/
theorem beta_absTerm_betaReduces {α : Type u} (x y : Mol α 0 1) :
    EnzymeReduces Enzyme.betaPlus (appMol (comp x absTerm) y) (tensor x (comp y terminalNode)) := by
  have hlhs : MolIso (appMol (comp x absTerm) y)
      (comp (tensor x y) (comp betaLHS (tensor idWire terminalNode))) := by
    have h1 := (comp_congr (tensor_congr (MolIso.refl (comp x absTerm))
      (comp_id_right y).symm) (MolIso.refl appNode)).trans
      ((comp_congr (tensor_comp x absTerm y idWire) (MolIso.refl appNode)).trans
        (comp_assoc (tensor x y) (tensor absTerm idWire) appNode))
    exact h1.trans (comp_congr (MolIso.refl (tensor x y)) absTerm_app_iso_betaLHS)
  have hstep : EnzymeReduces Enzyme.betaPlus
      (comp (tensor x y) (comp betaLHS (tensor idWire terminalNode)))
      (comp (tensor x y) (comp (idMol 2) (tensor idWire terminalNode))) :=
    ((EnzymeReduces.single (enzymeStep_root Enzyme.betaPlus)).comp_left
      (tensor idWire terminalNode)).comp_right (tensor x y)
  have hrhs : MolIso (comp (tensor x y) (comp (idMol 2) (tensor idWire terminalNode)))
      (tensor x (comp y terminalNode)) :=
    (comp_congr (MolIso.refl (tensor x y)) (comp_id_left _)).trans
      ((tensor_comp x idWire y terminalNode).symm.trans
        (tensor_congr (comp_id_right x) (MolIso.refl _)))
  exact (hstep.congr_left hlhs).congr_right hrhs

/-- Contraction of a terminated bound variable `comp x absTerm` applied to `y`. -/
theorem beta_absTerm {α : Type u} (x y : Mol α 0 1) :
    ForwardReduces (appMol (comp x absTerm) y) (tensor x (comp y terminalNode)) :=
  (beta_absTerm_betaReduces x y).toForwardReduces (Enzyme.isForward_plus .beta)

end CurriedBetaHelpers

section CombinatorReductionLaws

/-- Weak reduction law for `bMol` using only `β⁺` enzymes: `B f g x ↠ f (g x)` via `3 β⁺` moves. -/
theorem bMol_betaReduces {α : Type u} (f g x : Mol α 0 1) :
    EnzymeReduces Enzyme.betaPlus
      (appMol (appMol (appMol bMol f) g) x) (appMol f (appMol g x)) := by
  let B := comp (tensor (idWire (α := α)) appNode : Mol α 3 2) appNode
  have hrhs : MolIso (comp (tensor f (tensor g x)) B) (appMol f (appMol g x)) :=
    (comp_assoc (tensor f (tensor g x)) (tensor idWire appNode) appNode).symm.trans
      (comp_congr ((tensor_comp f idWire (tensor g x) appNode).symm.trans
        (tensor_congr (comp_id_right f) (MolIso.refl _))) (MolIso.refl appNode))
  exact (beta_abs_trace_three_betaReduces B f g x).congr_right hrhs

/-- Weak reduction law for `bMol`: `B f g x ↠ f (g x)` via `3 β⁺` moves. -/
theorem bMol_forwardReduces {α : Type u} (f g x : Mol α 0 1) :
    ForwardReduces (appMol (appMol (appMol bMol f) g) x) (appMol f (appMol g x)) :=
  (bMol_betaReduces f g x).toForwardReduces (Enzyme.isForward_plus .beta)

/-- Weak reduction law for `cMol` using only `β⁺` enzymes: `C f x y ↠ (f y) x` via `3 β⁺` moves.
-/
theorem cMol_betaReduces {α : Type u} (f x y : Mol α 0 1) :
    EnzymeReduces Enzyme.betaPlus
      (appMol (appMol (appMol cMol f) x) y) (appMol (appMol f y) x) := by
  let C := comp (tensor (idWire (α := α)) swapMol : Mol α 3 3)
    (comp (tensor (appNode (α := α)) idWire : Mol α 3 2) appNode)
  have hsw : MolIso (comp (tensor x y) (swapMol (α := α))) (tensor y x) := by
    have hs : swapMol (α := α) = permMol (finAddCommEquiv 1 1) :=
      congrArg permMol (Equiv.ext fun z ↦ by fin_cases z <;> rfl)
    have hc := tensor_comm x y
    rw [equiv_eq_refl (finAddCommEquiv 0 0) fun z ↦ Fin.elim0 z] at hc
    rw [hs]; exact (comp_permMol_right (tensor x y) (finAddCommEquiv 1 1)).trans hc
  have hass : MolIso (tensor f (tensor y x)) (@tensor α 0 2 0 1 (tensor f y) x) := by
    have ha := (tensor_assoc f y x).symm
    rwa [equiv_eq_refl (finAddAssocEquiv 0 0 0) (finAddAssocEquiv_val 0 0 0),
      equiv_eq_refl (finAddAssocEquiv 1 1 1) (finAddAssocEquiv_val 1 1 1),
      relabelMol_refl_eq] at ha
  have hrhs : MolIso (comp (tensor f (tensor x y)) C) (appMol (appMol f y) x) := by
    refine (comp_assoc (tensor f (tensor x y)) _ _).symm.trans ?_
    refine (comp_congr ((tensor_comp f idWire (tensor x y) swapMol).symm.trans
      (tensor_congr (comp_id_right f) hsw)) (MolIso.refl _)).trans ?_
    refine (comp_congr hass (MolIso.refl _)).trans ?_
    refine (comp_assoc (@tensor α 0 2 0 1 (tensor f y) x) (tensor appNode idWire)
      appNode).symm.trans ?_
    exact comp_congr ((tensor_comp (tensor f y) appNode x idWire).symm.trans
      (tensor_congr (MolIso.refl _) (comp_id_right x))) (MolIso.refl appNode)
  exact (beta_abs_trace_three_betaReduces C f x y).congr_right hrhs

/-- Weak reduction law for `cMol`: `C f x y ↠ (f y) x` via `3 β⁺` moves. -/
theorem cMol_forwardReduces {α : Type u} (f x y : Mol α 0 1) :
    ForwardReduces (appMol (appMol (appMol cMol f) x) y) (appMol (appMol f y) x) :=
  (cMol_betaReduces f x y).toForwardReduces (Enzyme.isForward_plus .beta)

/-- Unmultiplied weak reduction law for `wPrimeMol`: `W' f x ↠ f (comp x dupApp)`. -/
theorem wPrimeMol_forwardReduces_dup {α : Type u} (f x : Mol α 0 1) :
    ForwardReduces (appMol (appMol wPrimeMol f) x) (appMol f (comp x dupApp)) := by
  let W := comp (tensor (idWire (α := α)) dupApp : Mol α 2 2) appNode
  have hrhs : MolIso (comp (tensor f x) W) (appMol f (comp x dupApp)) :=
    (comp_assoc (tensor f x) (tensor idWire dupApp) appNode).symm.trans
      (comp_congr ((tensor_comp f idWire x dupApp).symm.trans
        (tensor_congr (comp_id_right f) (MolIso.refl _))) (MolIso.refl appNode))
  exact (beta_abs_trace_two W f x).congr_right hrhs

/-- Weak reduction law for `wPrimeMol` on any multiplier `x`: `W' f x ↠ f (x x)` without `GARB`.
-/
theorem wPrimeMol_forwardReduces {α : Type u} {f x : Mol α 0 1} (hx : IsMultiplier x) :
    ForwardReduces (appMol (appMol wPrimeMol f) x) (appMol f (appMol x x)) :=
  (wPrimeMol_forwardReduces_dup f x).trans
    ((((hx.comp_left appNode).congr_left (comp_assoc x fanOutNode appNode).symm).tensor_right
      f).comp_left appNode)

/-- Weak reduction law for `kMol` retaining its `GARB` branch using only `β⁺` enzymes:
`K x y ↠ tensor x (comp y terminalNode)` via `2 β⁺` moves. -/
theorem kMol_betaReduces_garb {α : Type u} (x y : Mol α 0 1) :
    EnzymeReduces Enzyme.betaPlus
      (appMol (appMol kMol x) y) (tensor x (comp y terminalNode)) :=
  ((beta_abs_trace_zero_betaReduces absTerm x).appMol (EnzymeReduces.refl _ y)).trans
    (beta_absTerm_betaReduces x y)

/-- Weak reduction law for `kMol` retaining its `GARB` branch:
`K x y ↠ tensor x (comp y terminalNode)` via `2 β⁺` moves. -/
theorem kMol_forwardReduces_garb {α : Type u} (x y : Mol α 0 1) :
    ForwardReduces (appMol (appMol kMol x) y) (tensor x (comp y terminalNode)) :=
  (kMol_betaReduces_garb x y).toForwardReduces (Enzyme.isForward_plus .beta)

/-- Weak reduction law for `kMol`: `K x y ↠ x` in `ForwardGarbReduces`. -/
theorem kMol_forwardGarbReduces {α : Type u} (x y : Mol α 0 1) :
    ForwardGarbReduces (appMol (appMol kMol x) y) x :=
  (ForwardGarbReduces.of_forwardReduces (kMol_forwardReduces_garb x y)).trans
    (ForwardGarbReduces.shedGarb x (comp y terminalNode))

/-- Weak reduction law for `falseMol` retaining its `GARB` branch using only `β⁺` enzymes:
`FALSE x y ↠ tensor y (comp x terminalNode)` via `2 β⁺` moves. -/
theorem falseMol_betaReduces_garb {α : Type u} (x y : Mol α 0 1) :
    EnzymeReduces Enzyme.betaPlus
      (appMol (appMol falseMol x) y) (tensor y (comp x terminalNode)) := by
  have h1 : EnzymeReduces Enzyme.betaPlus (appMol (appMol falseMol x) y)
      (appMol (tensor (trace 1 absNode) (comp x terminalNode)) y) :=
    (beta_absTerm_betaReduces (trace 1 absNode) x).appMol (EnzymeReduces.refl _ y)
  have hl : MolIso (appMol (tensor (trace 1 (absNode (α := α))) (comp x terminalNode)) y)
      (tensor (appMol (trace 1 absNode) y) (comp x terminalNode)) :=
    (comp_congr (tensor_garb_swap_right (trace 1 absNode) (comp x terminalNode) y)
      (MolIso.refl appNode)).trans (comp_garb_left (tensor (trace 1 absNode) y) _ appNode)
  have h2 : EnzymeReduces Enzyme.betaPlus (appMol (trace 1 (absNode (α := α))) y) y :=
    (beta_abs_trace_zero_betaReduces idWire y).congr_left
      (appMol_congr (trace_congr 1 (comp_id_left absNode).symm) (MolIso.refl y))
      |>.congr_right (comp_id_right y)
  exact h1.trans ((h2.tensor_left (comp x terminalNode)).congr_left hl)

/-- Weak reduction law for `falseMol` retaining its `GARB` branch:
`FALSE x y ↠ tensor y (comp x terminalNode)` via `2 β⁺` moves. -/
theorem falseMol_forwardReduces_garb {α : Type u} (x y : Mol α 0 1) :
    ForwardReduces (appMol (appMol falseMol x) y) (tensor y (comp x terminalNode)) :=
  (falseMol_betaReduces_garb x y).toForwardReduces (Enzyme.isForward_plus .beta)

/-- Weak reduction law for `falseMol`: `FALSE x y ↠ y` in `ForwardGarbReduces`. -/
theorem falseMol_forwardGarbReduces {α : Type u} (x y : Mol α 0 1) :
    ForwardGarbReduces (appMol (appMol falseMol x) y) y :=
  (ForwardGarbReduces.of_forwardReduces (falseMol_forwardReduces_garb x y)).trans
    (ForwardGarbReduces.shedGarb y (comp x terminalNode))

/-- Weak reduction law for `iMol`: `I x ↠ x` in `ForwardGarbReduces`. -/
theorem iMol_forwardGarbReduces {α : Type u} (x : Mol α 0 1) :
    ForwardGarbReduces (appMol iMol x) x :=
  (ForwardGarbReduces.of_forwardReduces (cMol_forwardReduces kMol kMol x)).trans
    (kMol_forwardGarbReduces x kMol)

/-- Weak reduction law for Curry's derived duplicator `wMol` on any multiplier `x`:
`W f x ↠ (f x) x` in `ForwardGarbReduces`. -/
theorem wMol_forwardGarbReduces {α : Type u} {f x : Mol α 0 1} (hx : IsMultiplier x) :
    ForwardGarbReduces (appMol (appMol wMol f) x) (appMol (appMol f x) x) := by
  let mul : Mol α 0 1 → Mol α 0 1 → Mol α 0 1 := appMol
  let hB : ∀ a d z : Mol α 0 1,
      ForwardGarbReduces (mul (mul (mul bMol a) d) z) (mul a (mul d z)) := fun a d z ↦
    ForwardGarbReduces.of_forwardReduces (bMol_forwardReduces a d z)
  let hC : ∀ a d z : Mol α 0 1,
      ForwardGarbReduces (mul (mul (mul cMol a) d) z) (mul (mul a z) d) := fun a d z ↦
    ForwardGarbReduces.of_forwardReduces (cMol_forwardReduces a d z)
  let hK : ∀ a d : Mol α 0 1, ForwardGarbReduces (mul (mul kMol a) d) a :=
    kMol_forwardGarbReduces
  let CC : Mol α 0 1 := mul cMol cMol
  let CBCC : Mol α 0 1 := mul (mul cMol bMol) CC
  let K₂ : Mol α 0 1 := mul cMol (mul (mul cMol kMol) kMol)
  let U : Mol α 0 1 := mul (mul bMol wPrimeMol) K₂
  have hx' : IsMultiplier (mul CC x) := (cMol_isMultiplier.appMol cMol_isMultiplier).appMol hx
  have h1 : ForwardGarbReduces (mul (mul wMol f) x) (mul (mul CBCC (mul U f)) x) :=
    (hB CBCC U f).appMol (.refl x)
  have h2 : ForwardGarbReduces (mul (mul CBCC (mul U f)) x) (mul (mul (mul bMol (mul U f)) CC) x) :=
    (hC bMol CC (mul U f)).appMol (.refl x)
  have h3 : ForwardGarbReduces (mul (mul (mul bMol (mul U f)) CC) x) (mul (mul U f) (mul CC x)) :=
    hB (mul U f) CC x
  have h4 : ForwardGarbReduces (mul (mul U f) (mul CC x))
      (mul (mul wPrimeMol (mul K₂ f)) (mul CC x)) :=
    (hB wPrimeMol K₂ f).appMol (.refl (mul CC x))
  have h5 : ForwardGarbReduces (mul (mul wPrimeMol (mul K₂ f)) (mul CC x))
      (mul (mul K₂ f) (mul (mul CC x) (mul CC x))) :=
    ForwardGarbReduces.of_forwardReduces (wPrimeMol_forwardReduces hx')
  have h6 : ForwardGarbReduces (mul (mul K₂ f) (mul (mul CC x) (mul CC x)))
      (mul (mul (mul (mul cMol kMol) kMol) (mul (mul CC x) (mul CC x))) f) :=
    hC (mul (mul cMol kMol) kMol) f (mul (mul CC x) (mul CC x))
  have h7 : ForwardGarbReduces
      (mul (mul (mul (mul cMol kMol) kMol) (mul (mul CC x) (mul CC x))) f)
      (mul (mul (mul kMol (mul (mul CC x) (mul CC x))) kMol) f) :=
    (hC kMol kMol (mul (mul CC x) (mul CC x))).appMol (.refl f)
  have h8 : ForwardGarbReduces (mul (mul (mul kMol (mul (mul CC x) (mul CC x))) kMol) f)
      (mul (mul (mul CC x) (mul CC x)) f) :=
    (hK (mul (mul CC x) (mul CC x)) kMol).appMol (.refl f)
  have h9 : ForwardGarbReduces (mul (mul (mul CC x) (mul CC x)) f)
      (mul (mul (mul cMol (mul CC x)) x) f) :=
    (hC cMol x (mul CC x)).appMol (.refl f)
  have h10 : ForwardGarbReduces (mul (mul (mul cMol (mul CC x)) x) f) (mul (mul (mul CC x) f) x) :=
    hC (mul CC x) x f
  have h11 : ForwardGarbReduces (mul (mul (mul CC x) f) x) (mul (mul (mul cMol f) x) x) :=
    (hC cMol x f).appMol (.refl x)
  have h12 : ForwardGarbReduces (mul (mul (mul cMol f) x) x) (mul (mul f x) x) := hC f x x
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans
    (h8.trans (h9.trans (h10.trans (h11.trans h12))))))))))

/-- `ifThenElseMol` evaluates any triple `IFTHENELSE c A B` to `(c A) B` in `3 β⁺` moves
(using only `β⁺` enzymes). -/
theorem ifThenElse_eval_betaReduces {α : Type u} (c A B : Mol α 0 1) :
    EnzymeReduces Enzyme.betaPlus
      (appMol (appMol (appMol ifThenElseMol c) A) B) (appMol (appMol c A) B) := by
  let M := comp (tensor (appNode (α := α)) idWire : Mol α 3 2) appNode
  have hrhs : MolIso (comp (tensor c (tensor A B)) M) (appMol (appMol c A) B) := by
    have hass : MolIso (tensor c (tensor A B)) (@tensor α 0 2 0 1 (tensor c A) B) := by
      have ha := (tensor_assoc c A B).symm
      rwa [equiv_eq_refl (finAddAssocEquiv 0 0 0) (finAddAssocEquiv_val 0 0 0),
        equiv_eq_refl (finAddAssocEquiv 1 1 1) (finAddAssocEquiv_val 1 1 1),
        relabelMol_refl_eq] at ha
    exact (comp_congr hass (MolIso.refl M)).trans
      ((comp_assoc (@tensor α 0 2 0 1 (tensor c A) B) (tensor appNode idWire) appNode).symm.trans
        (comp_congr ((tensor_comp (tensor c A) appNode B idWire).symm.trans
          (tensor_congr (MolIso.refl _) (comp_id_right B))) (MolIso.refl appNode)))
  exact (beta_abs_trace_three_betaReduces M c A B).congr_right hrhs

/-- `ifThenElseMol` evaluates any triple `IFTHENELSE c A B` to `(c A) B` in `3 β⁺` moves. -/
theorem ifThenElse_eval_forwardReduces {α : Type u} (c A B : Mol α 0 1) :
    ForwardReduces (appMol (appMol (appMol ifThenElseMol c) A) B) (appMol (appMol c A) B) :=
  (ifThenElse_eval_betaReduces c A B).toForwardReduces (Enzyme.isForward_plus .beta)

/-- Church conditional `IFTHENELSE TRUE A B` (`bckw_112.jpg`, `concrete_machine.tex:735`)
reduces using only `β⁺` enzymes (`5 β⁺` moves, without `GARB` shedding) to
`tensor A (comp B terminalNode)`. -/
theorem ifThenElse_true_betaReduces {α : Type u} (A B : Mol α 0 1) :
    EnzymeReduces Enzyme.betaPlus (appMol (appMol (appMol ifThenElseMol trueMol) A) B)
      (tensor A (comp B terminalNode)) :=
  (ifThenElse_eval_betaReduces trueMol A B).trans (kMol_betaReduces_garb A B)

/-- Church conditional `IFTHENELSE TRUE A B` (`bckw_112.jpg`) reduces via `5 β⁺` moves
(without `GARB` shedding) to `tensor A (comp B terminalNode)`. -/
theorem ifThenElse_true_forwardReduces {α : Type u} (A B : Mol α 0 1) :
    ForwardReduces (appMol (appMol (appMol ifThenElseMol trueMol) A) B)
      (tensor A (comp B terminalNode)) :=
  (ifThenElse_true_betaReduces A B).toForwardReduces (Enzyme.isForward_plus .beta)

/-- Church conditional `IFTHENELSE TRUE A B` reduces via `ForwardGarbReduces` to `A`. -/
theorem ifThenElse_true_forwardGarbReduces {α : Type u} (A B : Mol α 0 1) :
    ForwardGarbReduces (appMol (appMol (appMol ifThenElseMol trueMol) A) B) A :=
  (ForwardGarbReduces.of_forwardReduces (ifThenElse_true_forwardReduces A B)).trans
    (ForwardGarbReduces.shedGarb A (comp B terminalNode))

/-- Church conditional `IFTHENELSE FALSE A B` (`bck_113.jpg`, `concrete_machine.tex:745`)
reduces using only `β⁺` enzymes (`5 β⁺` moves, without `GARB` shedding) to
`tensor B (comp A terminalNode)`. -/
theorem ifThenElse_false_betaReduces {α : Type u} (A B : Mol α 0 1) :
    EnzymeReduces Enzyme.betaPlus (appMol (appMol (appMol ifThenElseMol falseMol) A) B)
      (tensor B (comp A terminalNode)) :=
  (ifThenElse_eval_betaReduces falseMol A B).trans (falseMol_betaReduces_garb A B)

/-- Church conditional `IFTHENELSE FALSE A B` (`bck_113.jpg`) reduces via `5 β⁺` moves
(without `GARB` shedding) to `tensor B (comp A terminalNode)`. -/
theorem ifThenElse_false_forwardReduces {α : Type u} (A B : Mol α 0 1) :
    ForwardReduces (appMol (appMol (appMol ifThenElseMol falseMol) A) B)
      (tensor B (comp A terminalNode)) :=
  (ifThenElse_false_betaReduces A B).toForwardReduces (Enzyme.isForward_plus .beta)

/-- Church conditional `IFTHENELSE FALSE A B` reduces via `ForwardGarbReduces` to `B`. -/
theorem ifThenElse_false_forwardGarbReduces {α : Type u} (A B : Mol α 0 1) :
    ForwardGarbReduces (appMol (appMol (appMol ifThenElseMol falseMol) A) B) B :=
  (ForwardGarbReduces.of_forwardReduces (ifThenElse_false_forwardReduces A B)).trans
    (ForwardGarbReduces.shedGarb B (comp A terminalNode))

end CombinatorReductionLaws

end

end Papers.arxiv_1309_6914
