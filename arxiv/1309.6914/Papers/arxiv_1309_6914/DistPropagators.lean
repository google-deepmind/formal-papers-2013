module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.TracedMonoidal
public import Papers.arxiv_1309_6914.ZipperRedex

import Mathlib.Tactic.FinCases

/-!
# Abstraction Beta Reduction and Multi-Wire Distributivity Propagators

This module develops multi-wire distributivity propagators (`IsDistPropagator`) and traced
abstraction `β⁺` reduction (`beta_abs_trace`) for Marius Buliga, *Chemical concrete machine*
(`arXiv:1309.6914v1`), under standard Lean axioms:

1. **Application and traced abstraction `β⁺` reduction (`appMol`, `beta_abs_trace`,
   `beta_abs_trace_zero`)**:
   Contracts `appMol` applied to a traced `(1 + k) → (1 + k)` body wrapped in `absNode ⊗ idMol k`.
2. **Parallel fan-out/fan-in ladders (`swapFanIn`, `dupSplit`, `fanInZip`, `absLadder`,
   `absLadder_dist`)**:
   Inductive `k`-wire `δ₂⁺` distributivity across nested `absLadder` gates and `φ⁺` cancellation
   of `fanInZip` against `dupSplit`.
3. **Multi-wire distributivity propagators (`IsDistPropagator`, `appNode_isDistPropagator`,
   `absTerm_isPropagator`, `trace_absLadder_isMultiplier`, `IsMultiplier.appMol`)**:
   Closure of `IsDistPropagator` under `MolIso`, `comp`, and `tensor`, equivalence with
   `IsMultiplier` at `0 → 1` and `IsPropagator` at `1 → 1`, and universal multiplier construction
   `trace_absLadder_isMultiplier` (`bckw_3.jpg`, `bckw_6.jpg`, `ad_1.jpg`).

## Main declarations

- `Papers.«arxiv-1309.6914».appMol`, `Papers.«arxiv-1309.6914».beta_abs_trace`,
  `Papers.«arxiv-1309.6914».beta_abs_trace_zero`: molecular application and general traced `β⁺`.
- `Papers.«arxiv-1309.6914».dupSplit`, `Papers.«arxiv-1309.6914».fanInZip`,
  `Papers.«arxiv-1309.6914».absLadder`, `Papers.«arxiv-1309.6914».absLadder_dist`:
  `k`-wire parallel duplication/zipping and abstraction distributivity.
- `Papers.«arxiv-1309.6914».IsDistPropagator`, `Papers.«arxiv-1309.6914».absTerm_isPropagator`,
  `Papers.«arxiv-1309.6914».trace_absLadder_isMultiplier`,
  `Papers.«arxiv-1309.6914».IsMultiplier.appMol`:
  distributivity propagator algebra and universal traced-abstraction multiplier theorem.

## Source correspondence

- `concrete_machine.tex` (Section 4, `ad.jpg`, `ad_1.jpg`,
  `bckw_3.jpg`, `bckw_6.jpg`, Theorem 4.2): distributivity and multiplier proofs for
  abstraction-bound combinators (`arXiv:1309.6914v1`).
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section BetaPlusAndDistributivity

private lemma equiv_eq_refl {n : ℕ} (e : Fin n ≃ Fin n) (h : ∀ x, (e x).val = x.val) :
    e = Equiv.refl (Fin n) := Equiv.ext fun x ↦ Fin.ext (h x)

/-- Application of two `0 → 1` molecules via `appNode` (Definition 4.1, `ad.jpg`). -/
@[expose] def appMol {α : Type u} (A D : Mol α 0 1) : Mol α 0 1 := comp (tensor A D) appNode

@[simp] lemma appMol_isPure {α : Type u} {A D : Mol α 0 1}
    (hA : A.IsPure) (hD : D.IsPure) : (appMol A D).IsPure :=
  comp_isPure (tensor_isPure hA hD) appNode_isPure

/-- Congruence of `appMol` with respect to `MolIso`. -/
theorem appMol_congr {α : Type u} {A A' D D' : Mol α 0 1}
    (hA : MolIso A A') (hD : MolIso D D') : MolIso (appMol A D) (appMol A' D') :=
  comp_congr (tensor_congr hA hD) (MolIso.refl _)

/-- Congruence of `ForwardReduces` under `appMol`. -/
theorem ForwardReduces.appMol {α : Type u} {A A' D D' : Mol α 0 1}
    (hA : ForwardReduces A A') (hD : ForwardReduces D D') :
    ForwardReduces (appMol A D) (appMol A' D') := (hA.tensor_both hD).comp_left appNode

/-- Congruence of `ForwardGarbReduces` under `appMol`. -/
theorem ForwardGarbReduces.appMol {α : Type u} {A A' D D' : Mol α 0 1}
    (hA : ForwardGarbReduces A A') (hD : ForwardGarbReduces D D') :
    ForwardGarbReduces (appMol A D) (appMol A' D') := (hA.tensor_both hD).comp_left appNode

/-- Congruence of `EnzymeReduces e` under `appMol`. -/
theorem EnzymeReduces.appMol {α : Type u} {e : Enzyme} {A A' D D' : Mol α 0 1}
    (hA : EnzymeReduces e A A') (hD : EnzymeReduces e D D') :
    EnzymeReduces e (appMol A D) (appMol A' D') := (hA.tensor_both hD).comp_left appNode

private lemma betaPlus_plugArg_betaReduces {α : Type u} (Arg : Mol α 0 1) :
    EnzymeReduces Enzyme.betaPlus
      (comp absNode (tensor (comp (tensor idWire Arg) appNode) idWire))
      (tensor idWire Arg) := by
  have hswap : MolIso (tensor (tensor (idWire (α := α)) Arg) idWire)
      (relabelMol (Equiv.refl (Fin 2)) (relabelRight 1 (finAddCommEquiv 1 1))
        (@tensor α 2 2 0 1 (idMol 2) Arg)) := by
    have h1 := (molIso_relabel_symm (tensor_assoc (idWire (α := α)) Arg idWire).symm).symm
    have hc := (molIso_relabel_symm (tensor_comm Arg (idWire (α := α))).symm).symm
    have h2 := relabelMol_congr (finAddAssocEquiv 1 0 1).symm (finAddAssocEquiv 1 1 1).symm
      (tensor_congr (MolIso.refl (idWire (α := α))) hc)
    rw [tensor_relabel_right, relabelMol_relabelMol_eq] at h2
    let eI : Fin 2 ≃ Fin 2 :=
      (relabelRight 1 (finAddCommEquiv 0 1).symm).trans (finAddAssocEquiv 1 0 1).symm
    let eO : Fin 3 ≃ Fin 3 :=
      (relabelRight 1 (finAddCommEquiv 1 1).symm).trans (finAddAssocEquiv 1 1 1).symm
    have h3 := relabelMol_congr eI eO
      ((tensor_assoc (idWire (α := α)) idWire Arg).symm.trans
        (relabelMol_congr (finAddAssocEquiv 1 1 0) (finAddAssocEquiv 1 1 1)
          (tensor_congr (tensor_idMol 1 1) (MolIso.refl Arg))))
    rw [relabelMol_relabelMol_eq] at h3
    rw [equiv_eq_refl ((finAddAssocEquiv 1 1 0).trans eI) fun x ↦ by fin_cases x <;> rfl,
      show (finAddAssocEquiv 1 1 1).trans eO = relabelRight 1 (finAddCommEquiv 1 1) from
        Equiv.ext fun x ↦ by fin_cases x <;> rfl] at h3
    exact (h1.trans h2).trans h3
  have hpre := (comp_congr (MolIso.refl (absNode (α := α))) hswap).trans
    ((comp_relabel_right _ _ _).trans (relabelMol_congr _ _
      ((comp_congr (tensor_emptyMol_right absNode).symm (MolIso.refl _)).trans
        ((tensor_comp absNode (idMol 2) emptyMol Arg).symm.trans
          (tensor_congr (comp_id_right absNode) (comp_id_left Arg))))))
  have hmid := (relabelMol_congr (Equiv.refl (Fin 1)) (relabelRight 1 (finAddCommEquiv 1 1))
    ((tensor_comp (idWire (α := α)) absNode Arg idWire).symm.trans
      (tensor_congr (comp_id_left absNode) (comp_id_right Arg))).symm).trans
    (comp_relabel_right (tensor idWire Arg) (relabelRight 1 (finAddCommEquiv 1 1)) _).symm
  have hlhs : MolIso (comp absNode (tensor (comp (tensor idWire Arg) appNode) idWire))
      (comp (tensor idWire Arg) betaLHS) :=
    (comp_congr (MolIso.refl absNode) ((tensor_congr (MolIso.refl _)
      (comp_id_right idWire).symm).trans (tensor_comp _ appNode idWire idWire))).trans
      ((comp_assoc _ _ _).symm.trans ((comp_congr (hpre.trans hmid) (MolIso.refl _)).trans
        (comp_assoc _ _ _)))
  exact ((EnzymeReduces.single (enzymeStep_root Enzyme.betaPlus)).comp_right
    (tensor idWire Arg)).congr_left hlhs |>.congr_right (comp_id_right (tensor idWire Arg))

/-- General `β⁺`-only contraction on a traced `(1 + k) → (1 + k)` body wrapped in
`absNode ⊗ idMol k` and applied to `Arg : Mol α 0 1`. -/
theorem beta_abs_trace_betaReduces {α : Type u} (k : ℕ) (M : Mol α (1 + k) (1 + k))
    (Arg : Mol α 0 1) :
    EnzymeReduces Enzyme.betaPlus
      (appMol (trace (1 + k) (relabelMol (finCastEquiv (Nat.zero_add (1 + k)).symm)
        (finCastEquiv (Nat.add_assoc 1 1 k)) (comp M (tensor absNode (idMol k))))) Arg)
      (trace k (comp (tensor Arg (idMol k)) M)) := by
  let e₀ := finCastEquiv (Nat.zero_add (1 + k)).symm
  let e₁ := finCastEquiv (Nat.add_assoc 1 1 k)
  let B := comp (tensor (idWire (α := α)) Arg) appNode
  let M₀ := trace (1 + k) (relabelMol e₀ e₁ (comp M (tensor (absNode (α := α)) (idMol k))))
  have he₁ : finAddAssocEquiv 1 1 k = e₁ := Equiv.ext fun x ↦ Fin.ext (finAddAssocEquiv_val 1 1 k x)
  have happ : MolIso (appMol M₀ Arg) (trace (1 + k) (relabelMol e₀ e₁
      (comp M (tensor (comp absNode (tensor B idWire)) (idMol k))))) := by
    have h0 : MolIso (appMol M₀ Arg) (comp M₀ B) :=
      (comp_congr (tensor_congr (comp_id_right M₀).symm (comp_id_left Arg).symm)
        (MolIso.refl appNode)).trans ((comp_congr ((tensor_comp M₀ idWire emptyMol Arg).trans
          (comp_congr (tensor_emptyMol_right M₀) (MolIso.refl _))) (MolIso.refl appNode)).trans
          (comp_assoc M₀ (tensor idWire Arg) appNode))
    have h2 : MolIso (relabelMol e₁.symm (Equiv.refl (Fin (1 + (1 + k))))
          (tensor B (idMol (1 + k))))
        (relabelMol (Equiv.refl (Fin ((1 + 1) + k))) e₁ (tensor (tensor B idWire) (idMol k))) := by
      have ha := tensor_assoc B (idWire (α := α)) (idMol k); rw [he₁] at ha
      have hr := (relabelMol_congr e₁.symm (Equiv.refl _) ha).symm
      rw [relabelMol_relabelMol_eq, Equiv.self_trans_symm, Equiv.trans_refl] at hr
      exact (relabelMol_congr e₁.symm (Equiv.refl _)
        (tensor_congr (MolIso.refl B) (tensor_idMol 1 k).symm)).trans hr
    have h3 := (comp_congr (MolIso.refl (comp M (tensor absNode (idMol k)))) h2).trans
      ((comp_assoc _ _ _).trans ((comp_congr (MolIso.refl M) ((comp_relabel_right _ _ _).trans
        (relabelMol_congr _ _ ((tensor_comp absNode (tensor B idWire) (idMol k)
          (idMol k)).symm.trans (tensor_congr (MolIso.refl _) (comp_id_right _)))))).trans
        (comp_relabel_right M e₁ _)))
    refine h0.trans ((trace_comp_left _ B).trans (trace_congr (1 + k)
      ((comp_relabel_swap_mid e₀ e₁ _ _).trans ((relabelMol_congr _ _ h3).trans ?_))))
    rw [relabelMol_relabelMol_eq, Equiv.trans_refl, Equiv.refl_trans]; exact MolIso.refl _
  have hred := (EnzymeReduces.trace_wires (1 + k) (EnzymeReduces.relabel _ _
    (((betaPlus_plugArg_betaReduces Arg).tensor_left (idMol k)).comp_right M))).congr_left happ
  let P := tensor Arg (idMol (α := α) k)
  let ek := finCastEquiv (Nat.zero_add k)
  let P₀ : Mol α k (1 + k) := relabelMol ek (Equiv.refl (Fin (1 + k))) P
  let M' : Mol α (0 + (1 + k)) (1 + k) := relabelMol e₀ (Equiv.refl (Fin (1 + k))) M
  have hek : (finAddAssocEquiv 1 0 k).trans (relabelRight 1 ek) = Equiv.refl (Fin (1 + k)) :=
    equiv_eq_refl _ fun x ↦ by
      simp only [Equiv.trans_apply, relabelRight_val]
      split_ifs with hx
      · exact finAddAssocEquiv_val 1 0 k x
      · have h1 := finAddAssocEquiv_val 1 0 k x
        simp only [ek, finCastEquiv_val]; omega
  have hten : MolIso (relabelMol (Equiv.refl (Fin (1 + k))) e₁
      (tensor (tensor (idWire (α := α)) Arg) (idMol k))) (tensor (idMol 1) P₀) := by
    have ha := tensor_assoc (idWire (α := α)) Arg (idMol k); rw [he₁] at ha
    have hr := relabelMol_congr (relabelRight 1 ek) (Equiv.refl (Fin (1 + (1 + k)))) ha
    rw [relabelMol_relabelMol_eq, Equiv.trans_refl, hek, ← relabelRight_refl 1 (1 + k),
      ← tensor_relabel_right] at hr
    exact hr
  have hcomp1 : MolIso (trace (1 + k) (relabelMol e₀ e₁
      (comp M (tensor (tensor idWire Arg) (idMol k)))))
      (trace (1 + k) (comp M' (tensor (idMol 1) P₀))) := by
    have hcm := comp_relabel_left e₀ M
      (relabelMol (Equiv.refl _) e₁ (tensor (tensor idWire Arg) (idMol k)))
    have hcr := relabelMol_congr e₀ (Equiv.refl _) (comp_relabel_right M e₁
      (tensor (tensor (idWire (α := α)) Arg) (idMol k)))
    rw [relabelMol_relabelMol_eq, Equiv.refl_trans, Equiv.trans_refl] at hcr
    exact trace_congr (1 + k) ((hcm.trans hcr).symm.trans (comp_congr (MolIso.refl M') hten))
  have hP0 : MolIso (tensor (idMol (α := α) 0) P₀) (relabelMol (Equiv.refl _) e₀ P) := by
    have h := tensor_emptyMol_left P₀
    dsimp only [P₀] at h ⊢
    rw [relabelMol_relabelMol_eq, equiv_eq_refl (ek.trans (finCastEquiv (Nat.zero_add k).symm))
      fun _ ↦ rfl, Equiv.refl_trans] at h
    exact h
  exact hred.congr_right ((hcomp1.trans (trace_dinatural M' P₀)).trans
    (trace_congr k ((comp_congr hP0 (MolIso.refl M')).trans (comp_relabel_mid e₀ P M))))

/-- General `β⁺` contraction on a traced `(1 + k) → (1 + k)` body wrapped in `absNode ⊗ idMol k`
and applied to `Arg : Mol α 0 1`. -/
theorem beta_abs_trace {α : Type u} (k : ℕ) (M : Mol α (1 + k) (1 + k)) (Arg : Mol α 0 1) :
    ForwardReduces
      (appMol (trace (1 + k) (relabelMol (finCastEquiv (Nat.zero_add (1 + k)).symm)
        (finCastEquiv (Nat.add_assoc 1 1 k)) (comp M (tensor absNode (idMol k))))) Arg)
      (trace k (comp (tensor Arg (idMol k)) M)) :=
  (beta_abs_trace_betaReduces k M Arg).toForwardReduces (Enzyme.isForward_plus .beta)

/-- Base specialization of `beta_abs_trace_betaReduces` at `k = 0` (`β⁺`-only). -/
theorem beta_abs_trace_zero_betaReduces {α : Type u} (M : Mol α 1 1) (Arg : Mol α 0 1) :
    EnzymeReduces Enzyme.betaPlus (appMol (trace 1 (comp M absNode)) Arg) (comp Arg M) := by
  have hl : MolIso (trace 1 (relabelMol (finCastEquiv (Nat.zero_add (1 + 0)).symm)
      (finCastEquiv (Nat.add_assoc 1 1 0)) (comp M (tensor absNode (idMol 0)))))
      (trace 1 (comp M absNode)) := by
    rw [equiv_eq_refl (finCastEquiv (Nat.zero_add (1 + 0)).symm) fun x ↦ by fin_cases x; rfl,
      equiv_eq_refl (finCastEquiv (Nat.add_assoc 1 1 0)) fun x ↦ by fin_cases x <;> rfl,
      relabelMol_refl_eq]
    exact trace_congr 1 (comp_congr (MolIso.refl M) (tensor_emptyMol_right absNode))
  have hr : MolIso (trace 0 (comp (tensor Arg (idMol 0)) M)) (comp Arg M) :=
    (trace_zero _).trans (comp_congr (tensor_emptyMol_right Arg) (MolIso.refl M))
  exact ((beta_abs_trace_betaReduces 0 M Arg).congr_left
    (appMol_congr hl.symm (MolIso.refl Arg))).congr_right hr

/-- Base specialization of `beta_abs_trace` at `k = 0`. -/
theorem beta_abs_trace_zero {α : Type u} (M : Mol α 1 1) (Arg : Mol α 0 1) :
    ForwardReduces (appMol (trace 1 (comp M absNode)) Arg) (comp Arg M) :=
  (beta_abs_trace_zero_betaReduces M Arg).toForwardReduces (Enzyme.isForward_plus .beta)

/-- Crossed fan-in gadget `comp swapMol fanInNode` appearing on bound-variable wires in `δ₂⁺`. -/
@[expose] def swapFanIn {α : Type u} : Mol α 2 1 := comp swapMol fanInNode

@[simp] lemma swapFanIn_isPure {α : Type u} : (swapFanIn (α := α)).IsPure :=
  comp_isPure swapMol_isPure fanInNode_isPure

/-- Parallel `k`-wire binary splitter `dupSplit k : Mol α k (k + k)`. -/
@[expose] def dupSplit {α : Type u} : (k : ℕ) → Mol α k (k + k)
  | 0 => emptyMol
  | k + 1 => relabelMol (Equiv.refl (Fin (k + 1))) (swapMiddleEquiv k k 1 1)
      (tensor (dupSplit k) fanOutNode)

@[simp] lemma dupSplit_isPure {α : Type u} : (k : ℕ) → (dupSplit (α := α) k).IsPure
  | 0 => emptyMol_isPure
  | k + 1 => (relabelMol_isPure _ _ _).mpr (tensor_isPure (dupSplit_isPure k) fanOutNode_isPure)

/-- `dupSplit 1` is isomorphic to `fanOutNode`. -/
theorem dupSplit_one {α : Type u} : MolIso (dupSplit (α := α) 1) fanOutNode := by
  dsimp only [dupSplit]
  rw [equiv_eq_refl (swapMiddleEquiv 0 0 1 1) fun x ↦ by fin_cases x <;> rfl, relabelMol_refl_eq]
  have h := tensor_emptyMol_left (fanOutNode (α := α))
  rwa [equiv_eq_refl (finCastEquiv (Nat.zero_add 1).symm) fun x ↦ by fin_cases x; rfl,
    equiv_eq_refl (finCastEquiv (Nat.zero_add 2).symm) fun x ↦ by fin_cases x <;> rfl,
    relabelMol_refl_eq] at h

private lemma relabelLeft_val_lt {m₁ m₂ k : ℕ} (e : Fin m₁ ≃ Fin m₂) (x : Fin (m₁ + k))
    (h : x.val < m₁) : (relabelLeft k e x).val = (e ⟨x.val, h⟩).val := by
  rw [relabelLeft_val, dite_eq_left h]

private lemma relabelLeft_val_ge {m₁ m₂ k : ℕ} (e : Fin m₁ ≃ Fin m₂) (x : Fin (m₁ + k))
    (h : ¬ x.val < m₁) : (relabelLeft k e x).val = m₂ + (x.val - m₁) := by
  rw [relabelLeft_val, dite_eq_right h]

private lemma relabelRight_val_lt {m k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (x : Fin (m + k₁))
    (h : x.val < m) : (relabelRight m e x).val = x.val := by
  rw [relabelRight_val, dite_eq_left h]

private lemma relabelRight_val_ge {m k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (x : Fin (m + k₁))
    (h : ¬ x.val < m) : (relabelRight m e x).val = m + (e ⟨x.val - m, by omega⟩).val := by
  rw [relabelRight_val, dite_eq_right h]

private lemma swapMiddleEquiv_val_mk (a b c d n : ℕ) (hn : n < (a + b) + (c + d)) :
    (swapMiddleEquiv a b c d ⟨n, hn⟩).val =
      if n < a then n else if n < a + b then a + c + (n - a)
      else if n < a + b + c then a + (n - (a + b)) else n :=
  swapMiddleEquiv_val a b c d ⟨n, hn⟩

private lemma dupSplit_add_equiv (a b : ℕ) :
    (finAddAssocEquiv (a + a) (b + b) 2).symm.trans
      ((relabelLeft 2 (swapMiddleEquiv a a b b)).trans (swapMiddleEquiv (a + b) (a + b) 1 1)) =
    (relabelRight (a + a) (swapMiddleEquiv b b 1 1)).trans
      (swapMiddleEquiv a a (b + 1) (b + 1)) := by
  ext x
  simp only [Equiv.trans_apply]
  set l₁ := (finAddAssocEquiv (a + a) (b + b) 2).symm x
  set l₂ := relabelLeft 2 (swapMiddleEquiv a a b b) l₁
  set l₃ := swapMiddleEquiv (a + b) (a + b) 1 1 l₂
  set r₁ := relabelRight (a + a) (swapMiddleEquiv b b 1 1) x
  set r₂ := swapMiddleEquiv a a (b + 1) (b + 1) r₁
  have hl₁ : l₁.val = x.val := finAddAssocEquiv_symm_val (a + a) (b + b) 2 x
  have hl₃ : l₃.val = _ := swapMiddleEquiv_val (a + b) (a + b) 1 1 l₂
  have hr₂ : r₂.val = _ := swapMiddleEquiv_val a a (b + 1) (b + 1) r₁
  change l₃.val = r₂.val
  by_cases h1 : x.val < a
  · have c2 : l₂.val = x.val := by
      have hs := swapMiddleEquiv_val_mk a a b b l₁.val (by omega)
      change (relabelLeft 2 (swapMiddleEquiv a a b b) l₁).val = _
      rw [relabelLeft_val_lt _ _ (by omega), hs]; split_ifs <;> omega
    have d1 : r₁.val = x.val := relabelRight_val_lt _ _ (by omega)
    have c3 : l₃.val = x.val := by rw [c2] at hl₃; split_ifs at hl₃ <;> omega
    have d2 : r₂.val = x.val := by rw [d1] at hr₂; split_ifs at hr₂; omega
    omega
  · by_cases h2 : x.val < a + a
    · have c2 : l₂.val = a + b + (x.val - a) := by
        have hs := swapMiddleEquiv_val_mk a a b b l₁.val (by omega)
        change (relabelLeft 2 (swapMiddleEquiv a a b b) l₁).val = _
        rw [relabelLeft_val_lt _ _ (by omega), hs]; split_ifs <;> omega
      have d1 : r₁.val = x.val := relabelRight_val_lt _ _ h2
      have c3 : l₃.val = a + b + 1 + (x.val - a) := by
        rw [c2] at hl₃; split_ifs at hl₃ <;> omega
      have d2 : r₂.val = a + (b + 1) + (x.val - a) := by
        rw [d1] at hr₂; split_ifs at hr₂; omega
      omega
    · by_cases h3 : x.val < a + a + b
      · have c2 : l₂.val = a + (x.val - (a + a)) := by
          have hs := swapMiddleEquiv_val_mk a a b b l₁.val (by omega)
          change (relabelLeft 2 (swapMiddleEquiv a a b b) l₁).val = _
          rw [relabelLeft_val_lt _ _ (by omega), hs]; split_ifs <;> omega
        have d1 : r₁.val = x.val := by
          have hs := swapMiddleEquiv_val_mk b b 1 1 (x.val - (a + a)) (by omega)
          change (relabelRight (a + a) (swapMiddleEquiv b b 1 1) x).val = _
          rw [relabelRight_val_ge _ _ h2, hs]; split_ifs <;> omega
        have c3 : l₃.val = a + (x.val - (a + a)) := by
          rw [c2] at hl₃; split_ifs at hl₃ <;> omega
        have d2 : r₂.val = a + (x.val - (a + a)) := by
          rw [d1] at hr₂; split_ifs at hr₂ <;> omega
        omega
      · by_cases h4 : x.val < a + a + (b + b)
        · have c2 : l₂.val = x.val := by
            have hs := swapMiddleEquiv_val_mk a a b b l₁.val (by omega)
            change (relabelLeft 2 (swapMiddleEquiv a a b b) l₁).val = _
            rw [relabelLeft_val_lt _ _ (by omega), hs]; split_ifs <;> omega
          have d1 : r₁.val = x.val + 1 := by
            have hs := swapMiddleEquiv_val_mk b b 1 1 (x.val - (a + a)) (by omega)
            change (relabelRight (a + a) (swapMiddleEquiv b b 1 1) x).val = _
            rw [relabelRight_val_ge _ _ h2, hs]; split_ifs <;> omega
          have c3 : l₃.val = x.val + 1 := by rw [c2] at hl₃; split_ifs at hl₃ <;> omega
          have d2 : r₂.val = x.val + 1 := by rw [d1] at hr₂; split_ifs at hr₂ <;> omega
          omega
        · by_cases h5 : x.val < a + a + (b + b) + 1
          · have c2 : l₂.val = x.val := by
              change (relabelLeft 2 (swapMiddleEquiv a a b b) l₁).val = _
              rw [relabelLeft_val_ge _ _ (by omega)]; omega
            have d1 : r₁.val = a + a + b := by
              have hs := swapMiddleEquiv_val_mk b b 1 1 (x.val - (a + a)) (by omega)
              change (relabelRight (a + a) (swapMiddleEquiv b b 1 1) x).val = _
              rw [relabelRight_val_ge _ _ h2, hs]; split_ifs <;> omega
            have c3 : l₃.val = a + b := by rw [c2] at hl₃; split_ifs at hl₃ <;> omega
            have d2 : r₂.val = a + b := by rw [d1] at hr₂; split_ifs at hr₂ <;> omega
            omega
          · have c2 : l₂.val = x.val := by
              change (relabelLeft 2 (swapMiddleEquiv a a b b) l₁).val = _
              rw [relabelLeft_val_ge _ _ (by omega)]; omega
            have d1 : r₁.val = x.val := by
              have hs := swapMiddleEquiv_val_mk b b 1 1 (x.val - (a + a)) (by omega)
              change (relabelRight (a + a) (swapMiddleEquiv b b 1 1) x).val = _
              rw [relabelRight_val_ge _ _ h2, hs]; split_ifs <;> omega
            have c3 : l₃.val = x.val := by rw [c2] at hl₃; split_ifs at hl₃ <;> omega
            have d2 : r₂.val = x.val := by rw [d1] at hr₂; split_ifs at hr₂ <;> omega
            omega

/-- `dupSplit (a + b)` factors as `tensor (dupSplit a) (dupSplit b)` up to `swapMiddleEquiv`. -/
theorem dupSplit_add {α : Type u} (a b : ℕ) :
    MolIso (dupSplit (α := α) (a + b))
      (relabelMol (Equiv.refl (Fin (a + b))) (swapMiddleEquiv a a b b)
        (tensor (dupSplit a) (dupSplit b))) := by
  induction b with
  | zero =>
    rw [equiv_eq_refl (swapMiddleEquiv a a 0 0) fun x ↦ by
      simp only [swapMiddleEquiv_val]; split_ifs <;> omega]
    exact (tensor_emptyMol_right (dupSplit a)).symm.trans (relabelMol_refl _).symm
  | succ b ih =>
    have hass := (tensor_assoc (dupSplit (α := α) a) (dupSplit b) fanOutNode).symm
    have hstep := relabelMol_congr (Equiv.refl (Fin ((a + b) + 1)))
      (swapMiddleEquiv (a + b) (a + b) 1 1) (tensor_congr ih (MolIso.refl fanOutNode))
    have hten1 : tensor (relabelMol (Equiv.refl (Fin (a + b))) (swapMiddleEquiv a a b b)
          (tensor (dupSplit (α := α) a) (dupSplit b))) fanOutNode =
        relabelMol (Equiv.refl (Fin ((a + b) + 1))) (relabelLeft 2 (swapMiddleEquiv a a b b))
          (tensor (tensor (dupSplit (α := α) a) (dupSplit b)) fanOutNode) := by
      rw [tensor_relabel_left, relabelLeft_refl]
    have hten2 : tensor (dupSplit (α := α) a) (dupSplit (b + 1)) =
        relabelMol (Equiv.refl (Fin (a + (b + 1)))) (relabelRight (a + a) (swapMiddleEquiv b b 1 1))
          (tensor (dupSplit (α := α) a) (tensor (dupSplit b) fanOutNode)) := by
      dsimp only [dupSplit]; rw [tensor_relabel_right, relabelRight_refl]
    have heIn : (finAddAssocEquiv a b 1).symm.trans (Equiv.refl (Fin ((a + b) + 1))) =
        Equiv.refl (Fin (a + (b + 1))) :=
      Equiv.ext fun x ↦ Fin.ext (finAddAssocEquiv_symm_val a b 1 x)
    refine hstep.trans ?_; rw [hten1, relabelMol_relabelMol_eq, Equiv.refl_trans]
    refine (relabelMol_congr _ _ (molIso_relabel_symm hass).symm).trans ?_
    rw [relabelMol_relabelMol_eq, heIn, dupSplit_add_equiv a b, hten2, relabelMol_relabelMol_eq,
      Equiv.refl_trans]
    exact MolIso.refl _

/-- Parallel `k`-wire crossed fan-in zipper `fanInZip k : Mol α (k + k) k`. -/
@[expose] def fanInZip {α : Type u} : (k : ℕ) → Mol α (k + k) k
  | 0 => emptyMol
  | k + 1 => relabelMol (swapMiddleEquiv k k 1 1) (Equiv.refl (Fin (k + 1)))
      (tensor (fanInZip k) swapFanIn)

@[simp] lemma fanInZip_isPure {α : Type u} : (k : ℕ) → (fanInZip (α := α) k).IsPure
  | 0 => emptyMol_isPure
  | k + 1 => (relabelMol_isPure _ _ _).mpr (tensor_isPure (fanInZip_isPure k) swapFanIn_isPure)

/-- Canceling a `fanInZip k` against a `dupSplit k` via `k` applications of `φ⁺`. -/
theorem fanInZip_comp_dupSplit {α : Type u} (k : ℕ) :
    ForwardReduces (comp (fanInZip (α := α) k) (dupSplit k)) (idMol (k + k)) := by
  induction k with
  | zero => exact .iso (comp_id_left emptyMol)
  | succ k ih =>
    have h1 : MolIso (comp (fanInZip (α := α) (k + 1)) (dupSplit (k + 1)))
        (relabelMol (swapMiddleEquiv k k 1 1) (swapMiddleEquiv k k 1 1)
          (tensor (comp (fanInZip k) (dupSplit k)) (comp swapFanIn fanOutNode))) := by
      have ha := (comp_relabel_left (swapMiddleEquiv k k 1 1)
        (tensor (fanInZip (α := α) k) swapFanIn) (dupSplit (k + 1))).trans
        (relabelMol_congr (swapMiddleEquiv k k 1 1) (Equiv.refl _)
          (comp_relabel_right _ (swapMiddleEquiv k k 1 1) _))
      rw [relabelMol_relabelMol_eq, Equiv.trans_refl, Equiv.refl_trans] at ha
      exact ha.trans (relabelMol_congr _ _
        (tensor_comp (fanInZip k) (dupSplit k) swapFanIn fanOutNode).symm)
    have hred := ForwardReduces.relabel (swapMiddleEquiv k k 1 1) (swapMiddleEquiv k k 1 1)
      (ih.tensor_both (forwardReduces_swap_fanIn_fanOut (α := α)))
    have hiso : MolIso (relabelMol (swapMiddleEquiv k k 1 1) (swapMiddleEquiv k k 1 1)
        (tensor (idMol (α := α) (k + k)) (idMol 2))) (idMol ((k + 1) + (k + 1))) :=
      (relabelMol_congr _ _ (tensor_idMol (k + k) 2)).trans
        (by rw [relabelMol_idMol]; exact .refl _)
    exact (hred.congr_left h1).congr_right hiso

/-- Iterated abstraction ladder `absLadder k : Mol α 1 (1 + k)` binding `k` nested variables. -/
@[expose] def absLadder {α : Type u} : (k : ℕ) → Mol α 1 (1 + k)
  | 0 => idWire
  | k + 1 => comp absNode (tensor (absLadder k) idWire)

@[simp] lemma absLadder_isPure {α : Type u} : (k : ℕ) → (absLadder (α := α) k).IsPure
  | 0 => idWire_isPure
  | k + 1 => comp_isPure absNode_isPure (tensor_isPure (absLadder_isPure k) idWire_isPure)

private lemma tensor_permMol_id {α : Type u} {a b : ℕ} (e : Fin a ≃ Fin b) (m : ℕ) :
    MolIso (tensor (permMol (α := α) e) (idMol m)) (permMol (relabelLeft m e)) := by
  refine ⟨rfl, Equiv.refl (Fin 0), fun v ↦ Fin.elim0 v, fun x ↦ ?_⟩
  rcases x with idx | p
  · obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective idx <;>
      [rw [tensor_wire_inl_inl]; rw [tensor_wire_inl_inr]] <;>
      [exact congrArg Sum.inl (relabelLeft_inl m e i).symm;
       exact congrArg Sum.inl (relabelLeft_inr m e j).symm]
  · rcases (tensorOutEquiv (permMol (α := α) e) (idMol m)).surjective p with ⟨p₁ | p₂, rfl⟩ <;>
      exact Fin.elim0 (by first | exact p₁.1 | exact p₂.1)

private lemma absLadder_dist_equiv (k : ℕ) :
    ((swapMiddleEquiv (1 + k) 1 (1 + k) 1).trans
      (relabelLeft 2 (swapMiddleEquiv 1 k 1 k))).trans (finAddAssocEquiv 2 (k + k) 2) =
    (swapMiddleEquiv 1 (k + 1) 1 (k + 1)).trans (relabelRight 2 (swapMiddleEquiv k 1 k 1)) := by
  ext x
  simp only [Equiv.trans_apply]
  set l₁ := swapMiddleEquiv (1 + k) 1 (1 + k) 1 x
  set l₂ := relabelLeft 2 (swapMiddleEquiv 1 k 1 k) l₁
  set l₃ := finAddAssocEquiv 2 (k + k) 2 l₂
  set r₁ := swapMiddleEquiv 1 (k + 1) 1 (k + 1) x
  set r₂ := relabelRight 2 (swapMiddleEquiv k 1 k 1) r₁
  have hl₁ : l₁.val = _ := swapMiddleEquiv_val (1 + k) 1 (1 + k) 1 x
  have hrelL_lt (h : l₁.val < 1 + k + (1 + k)) :
      l₂.val = (swapMiddleEquiv 1 k 1 k ⟨l₁.val, h⟩).val := by
    change (relabelLeft 2 (swapMiddleEquiv 1 k 1 k) l₁).val = _
    rw [relabelLeft_val, dite_eq_left h]
  have hrelL_ge (h : ¬ l₁.val < 1 + k + (1 + k)) :
      l₂.val = 1 + 1 + (k + k) + (l₁.val - (1 + k + (1 + k))) := by
    change (relabelLeft 2 (swapMiddleEquiv 1 k 1 k) l₁).val = _
    rw [relabelLeft_val, dite_eq_right h]
  have hl₃ : l₃.val = l₂.val := finAddAssocEquiv_val 2 (k + k) 2 l₂
  have hr₁ : r₁.val = _ := swapMiddleEquiv_val 1 (k + 1) 1 (k + 1) x
  have hrelR_lt (h : r₁.val < 2) : r₂.val = r₁.val := by
    change (relabelRight 2 (swapMiddleEquiv k 1 k 1) r₁).val = _
    rw [relabelRight_val, dite_eq_left h]
  have hrelR_ge (h : ¬ r₁.val < 2) :
      r₂.val = 2 + (swapMiddleEquiv k 1 k 1 ⟨r₁.val - 2, by omega⟩).val := by
    change (relabelRight 2 (swapMiddleEquiv k 1 k 1) r₁).val = _
    rw [relabelRight_val, dite_eq_right h]
  change l₃.val = r₂.val
  by_cases h1 : x.val < 1
  · have c1 : l₁.val = x.val := by split_ifs at hl₁ <;> omega
    have c2 : l₂.val = x.val := by
      have hs := swapMiddleEquiv_val 1 k 1 k ⟨l₁.val, by omega⟩
      dsimp only at hs; rw [hrelL_lt (by omega), hs]; split_ifs <;> omega
    have d1 : r₁.val = x.val := by split_ifs at hr₁ <;> omega
    have d2 : r₂.val = r₁.val := hrelR_lt (by omega)
    omega
  · by_cases h2 : x.val < 1 + k
    · have c1 : l₁.val = x.val := by split_ifs at hl₁; omega
      have c2 : l₂.val = x.val + 1 := by
        have hs := swapMiddleEquiv_val 1 k 1 k ⟨l₁.val, by omega⟩
        dsimp only at hs; rw [hrelL_lt (by omega), hs]; split_ifs <;> omega
      have d1 : r₁.val = x.val + 1 := by split_ifs at hr₁ <;> omega
      have d2 : r₂.val = x.val + 1 := by
        have hs := swapMiddleEquiv_val k 1 k 1 ⟨r₁.val - 2, by omega⟩
        dsimp only at hs; rw [hrelR_ge (by omega), hs]; split_ifs <;> omega
      omega
    · by_cases h3 : x.val < 1 + k + 1
      · have c1 : l₁.val = 2 + k + k := by split_ifs at hl₁; omega
        have c2 : l₂.val = 2 + k + k := by rw [hrelL_ge (by omega)]; omega
        have d1 : r₁.val = 2 + k := by split_ifs at hr₁ <;> omega
        have d2 : r₂.val = 2 + k + k := by
          have hs := swapMiddleEquiv_val k 1 k 1 ⟨r₁.val - 2, by omega⟩
          dsimp only at hs; rw [hrelR_ge (by omega), hs]; split_ifs <;> omega
        omega
      · by_cases h4 : x.val < 1 + k + 1 + 1
        · have c1 : l₁.val = 1 + k := by split_ifs at hl₁ <;> omega
          have c2 : l₂.val = 1 := by
            have hs := swapMiddleEquiv_val 1 k 1 k ⟨l₁.val, by omega⟩
            dsimp only at hs; rw [hrelL_lt (by omega), hs]; split_ifs <;> omega
          have d1 : r₁.val = 1 := by split_ifs at hr₁ <;> omega
          have d2 : r₂.val = r₁.val := hrelR_lt (by omega)
          omega
        · by_cases h5 : x.val < 1 + k + 1 + (1 + k)
          · have c1 : l₁.val = x.val - 1 := by split_ifs at hl₁; omega
            have c2 : l₂.val = x.val - 1 := by
              have hs := swapMiddleEquiv_val 1 k 1 k ⟨l₁.val, by omega⟩
              dsimp only at hs; rw [hrelL_lt (by omega), hs]; split_ifs <;> omega
            have d1 : r₁.val = x.val := by split_ifs at hr₁ <;> omega
            have d2 : r₂.val = x.val - 1 := by
              have hs := swapMiddleEquiv_val k 1 k 1 ⟨r₁.val - 2, by omega⟩
              dsimp only at hs; rw [hrelR_ge (by omega), hs]; split_ifs <;> omega
            omega
          · have c1 : l₁.val = x.val := by split_ifs at hl₁; omega
            have c2 : l₂.val = x.val := by rw [hrelL_ge (by omega)]; omega
            have d1 : r₁.val = x.val := by split_ifs at hr₁ <;> omega
            have d2 : r₂.val = x.val := by
              have hs := swapMiddleEquiv_val k 1 k 1 ⟨r₁.val - 2, by omega⟩
              dsimp only at hs; rw [hrelR_ge (by omega), hs]; split_ifs <;> omega
            omega

/-- Distributivity of `fanOutNode` through `absLadder k` via `k` steps of `δ₂⁺` (`bckw_3.jpg`,
`bckw_6.jpg`). -/
theorem absLadder_dist {α : Type u} (k : ℕ) :
    ForwardReduces (comp (absLadder (α := α) k) (tensor fanOutNode (idMol k)))
      (comp fanOutNode (comp (tensor (absLadder k) (absLadder k))
        (comp (swapMiddleMol 1 k 1 k) (tensor (idMol 2) (fanInZip k))))) := by
  induction k with
  | zero =>
    have htail : MolIso (comp (swapMiddleMol (α := α) 1 0 1 0) (tensor (idMol 2) emptyMol))
        (idMol 2) := by
      change MolIso (comp (permMol (swapMiddleEquiv 1 0 1 0)) (tensor (idMol 2) emptyMol))
        (idMol 2)
      rw [equiv_eq_refl (swapMiddleEquiv 1 0 1 0) fun x ↦ by fin_cases x <;> rfl]
      exact (comp_id_left _).trans (tensor_emptyMol_right (idMol 2))
    exact .iso ((comp_id_left _).trans ((tensor_emptyMol_right fanOutNode).trans
      ((comp_id_right fanOutNode).symm.trans (comp_congr (MolIso.refl fanOutNode)
        ((comp_congr (tensor_idMol 1 1) htail).trans (comp_id_left (idMol 2))).symm))))
  | succ k ih =>
    let L := absLadder (α := α) k
    have he2k1 : finAddAssocEquiv 2 k 1 = Equiv.refl (Fin (2 + (k + 1))) :=
      equiv_eq_refl _ (finAddAssocEquiv_val 2 k 1)
    have hsplit : MolIso (comp (absLadder (α := α) (k + 1)) (tensor fanOutNode (idMol (k + 1))))
        (comp absNode (tensor (comp L (tensor fanOutNode (idMol k))) idWire)) := by
      have ha := (tensor_assoc (fanOutNode (α := α)) (idMol k) idWire).symm
      rw [equiv_eq_refl _ (finAddAssocEquiv_val 1 k 1), he2k1] at ha
      refine (comp_assoc _ _ _).trans (comp_congr (MolIso.refl absNode) ?_)
      exact (comp_congr (MolIso.refl _)
        ((tensor_congr (MolIso.refl _) (tensor_idMol k 1).symm).trans
        (ha.trans (relabelMol_refl _)))).trans ((tensor_comp L _ idWire idWire).symm.trans
          (tensor_congr (MolIso.refl _) (comp_id_right idWire)))
    let P := comp (swapMiddleMol (α := α) 1 k 1 k) (tensor (idMol 2) (fanInZip k))
    have hstep1 : MolIso (comp absNode (tensor (comp fanOutNode (comp (tensor L L) P)) idWire))
        (comp distAbsLHS (tensor (comp (tensor L L) P) idWire)) :=
      (comp_congr (MolIso.refl absNode) ((tensor_congr (MolIso.refl _)
        (comp_id_right idWire).symm).trans (tensor_comp fanOutNode _ idWire idWire))).trans
        (comp_assoc _ _ _).symm
    have hcomp_swap : MolIso
        (comp (tensor (idMol 2) swapFanIn) (tensor (comp (tensor L L) P) idWire))
        (comp (tensor (tensor L L) (tensor idWire idWire)) (tensor P swapFanIn)) :=
      ((tensor_comp (idMol 2) (comp (tensor L L) P) swapFanIn idWire).symm.trans
        (tensor_congr (comp_id_left _) (comp_id_right swapFanIn))).trans
        (((tensor_comp (tensor L L) P (idMol 2) swapFanIn).symm.trans
          (tensor_congr (MolIso.refl _) (comp_id_left swapFanIn))).symm.trans
          (comp_congr (tensor_congr (MolIso.refl _) (tensor_idMol 1 1).symm) (MolIso.refl _)))
    have hinter : MolIso (comp swapMiddleFour (tensor (tensor L L) (tensor idWire idWire)))
        (comp (tensor (tensor L idWire) (tensor L idWire))
          (permMol (swapMiddleEquiv (1 + k) 1 (1 + k) 1))) := by
      have hfour' := relabelMol_congr (swapMiddleEquiv 1 1 1 1) (Equiv.refl _)
        (tensor_four_interchange L (idWire (α := α)) L idWire)
      rw [relabelMol_relabelMol_eq, equiv_eq_refl ((swapMiddleEquiv 1 1 1 1).trans _)
        fun x ↦ by fin_cases x <;> rfl, Equiv.trans_refl] at hfour'
      refine (comp_permMol_left (swapMiddleEquiv 1 1 1 1) _).trans ?_; rw [swapMiddleEquiv_symm]
      exact hfour'.symm.trans (comp_permMol_right _ (swapMiddleEquiv (1 + k) 1 (1 + k) 1)).symm
    let tailR : Mol α ((1 + k + 1) + (1 + k + 1)) (2 + (k + 1)) :=
      comp (swapMiddleMol 1 (k + 1) 1 (k + 1)) (tensor (idMol 2) (fanInZip (α := α) (k + 1)))
    have hperm_tail : MolIso
        (comp (permMol (swapMiddleEquiv (1 + k) 1 (1 + k) 1)) (tensor P swapFanIn)) tailR := by
      have hP : MolIso (tensor P swapFanIn)
          (comp (permMol (relabelLeft 2 (swapMiddleEquiv 1 k 1 k)))
            (relabelMol (finAddAssocEquiv 2 (k + k) 2).symm (Equiv.refl (Fin (2 + (k + 1))))
              (tensor (idMol 2) (tensor (fanInZip k) swapFanIn)))) := by
        have ht := (((tensor_comp (swapMiddleMol (α := α) 1 k 1 k) (tensor (idMol 2) (fanInZip k))
          (idMol 2) swapFanIn).symm.trans (tensor_congr (MolIso.refl _)
          (comp_id_left swapFanIn))).symm).trans
          (comp_congr (tensor_permMol_id (swapMiddleEquiv 1 k 1 k) 2) (MolIso.refl _))
        have hass := tensor_assoc (idMol (α := α) 2) (fanInZip k) swapFanIn; rw [he2k1] at hass
        exact ht.trans (comp_congr (MolIso.refl _) (molIso_relabel_symm hass.symm).symm)
      have hten : tensor (idMol (α := α) 2) (fanInZip (k + 1)) =
          relabelMol (relabelRight 2 (swapMiddleEquiv k k 1 1)) (Equiv.refl (Fin (2 + (k + 1))))
            (tensor (idMol 2) (tensor (fanInZip k) swapFanIn)) := by
        dsimp only [fanInZip]; rw [tensor_relabel_right, relabelRight_refl]
      refine (comp_congr (MolIso.refl _) hP).trans ((comp_assoc _ _ _).symm.trans
        ((comp_congr (permMol_comp _ _) (MolIso.refl _)).trans ((comp_permMol_left _ _).trans ?_)))
      rw [relabelMol_relabelMol_eq, Equiv.refl_trans, ← Equiv.symm_trans, absLadder_dist_equiv k,
        Equiv.symm_trans, relabelRight_symm, swapMiddleEquiv_symm]
      refine MolIso.trans ?_ (comp_permMol_left (swapMiddleEquiv 1 (k + 1) 1 (k + 1)) _).symm
      rw [hten, relabelMol_relabelMol_eq, Equiv.refl_trans]; exact MolIso.refl _
    have hfinal : MolIso (comp distAbsRHS (tensor (comp (tensor L L) P) idWire))
        (comp fanOutNode (comp (tensor (absLadder (k + 1)) (absLadder (k + 1))) tailR)) := by
      let A₂ := tensor (absNode (α := α)) absNode
      have hmid₁ := (comp_congr (MolIso.refl A₂) (comp_congr (MolIso.refl swapMiddleFour)
        hcomp_swap)).trans ((comp_congr (MolIso.refl A₂) (comp_assoc swapMiddleFour _ _).symm).trans
          (comp_assoc A₂ _ (tensor P swapFanIn)).symm)
      have hmid₂ := (comp_congr ((comp_congr (MolIso.refl A₂) hinter).trans
        (comp_assoc A₂ _ _).symm) (MolIso.refl _)).trans ((comp_assoc _ _ _).trans (comp_congr
          (tensor_comp absNode (tensor L idWire) absNode (tensor L idWire)).symm hperm_tail))
      exact (comp_assoc fanOutNode _ _).trans (comp_congr (MolIso.refl fanOutNode)
        ((comp_assoc A₂ _ _).trans ((comp_congr (MolIso.refl A₂)
          (comp_assoc swapMiddleFour _ _)).trans (hmid₁.trans hmid₂))))
    have hdelta :=
      (ForwardReduces.single (forwardMove_root (Enzyme.isForward_plus .distAbs))).comp_left
        (tensor (comp (tensor L L) P) idWire)
    exact ((((ih.tensor_left idWire).comp_right absNode).congr_left hsplit).trans
      (hdelta.congr_left hstep1)).congr_right hfinal

/-- A general `a → b` molecule `P` is a multi-wire distributivity propagator if composing `P` with
`dupSplit b` reduces forward to composing `dupSplit a` with `tensor P P`. -/
@[expose] def IsDistPropagator {α : Type u} {a b : ℕ} (P : Mol α a b) : Prop :=
  ForwardReduces (comp P (dupSplit b)) (comp (dupSplit a) (tensor P P))

/-- Invariance of `IsDistPropagator` under `MolIso`. -/
theorem IsDistPropagator.of_molIso {α : Type u} {a b : ℕ} {P₁ P₂ : Mol α a b}
    (h : IsDistPropagator P₁) (hiso : MolIso P₁ P₂) : IsDistPropagator P₂ :=
  (ForwardReduces.congr_left (comp_congr hiso.symm (MolIso.refl _)) h).congr_right
    (comp_congr (MolIso.refl _) (tensor_congr hiso hiso))

/-- Sequential composition of `IsDistPropagator` molecules is an `IsDistPropagator`. -/
theorem IsDistPropagator.comp {α : Type u} {a b c : ℕ} {P : Mol α a b} {Q : Mol α b c}
    (hP : IsDistPropagator P) (hQ : IsDistPropagator Q) :
    IsDistPropagator (arxiv_1309_6914.comp P Q) :=
  (ForwardReduces.iso (comp_assoc P Q (dupSplit c))).trans
    ((ForwardReduces.comp_right P hQ).trans
      ((ForwardReduces.iso (comp_assoc P (dupSplit b) (tensor Q Q)).symm).trans
        ((ForwardReduces.comp_left (tensor Q Q) hP).trans
          (ForwardReduces.iso ((comp_assoc (dupSplit a) (tensor P P) (tensor Q Q)).trans
            (comp_congr (MolIso.refl _) (tensor_comp P Q P Q).symm))))))

/-- Parallel tensor product of `IsDistPropagator` molecules is an `IsDistPropagator`. -/
theorem IsDistPropagator.tensor {α : Type u} {a₁ b₁ a₂ b₂ : ℕ}
    {P : Mol α a₁ b₁} {Q : Mol α a₂ b₂}
    (hP : IsDistPropagator P) (hQ : IsDistPropagator Q) :
    IsDistPropagator (arxiv_1309_6914.tensor P Q) := by
  have hl := (comp_congr (MolIso.refl (arxiv_1309_6914.tensor P Q)) (dupSplit_add b₁ b₂)).trans
    ((comp_relabel_right _ _ _).trans (relabelMol_congr _ _
      (tensor_comp P (dupSplit b₁) Q (dupSplit b₂)).symm))
  have hm : MolIso (relabelMol (Equiv.refl (Fin (a₁ + a₂))) (swapMiddleEquiv b₁ b₁ b₂ b₂)
        (arxiv_1309_6914.tensor (arxiv_1309_6914.comp (dupSplit a₁)
          (arxiv_1309_6914.tensor P P))
          (arxiv_1309_6914.comp (dupSplit a₂) (arxiv_1309_6914.tensor Q Q))))
      (arxiv_1309_6914.comp (dupSplit (a₁ + a₂)) (arxiv_1309_6914.tensor
        (arxiv_1309_6914.tensor P Q) (arxiv_1309_6914.tensor P Q))) := by
    let D := arxiv_1309_6914.tensor (dupSplit (α := α) a₁) (dupSplit a₂)
    have hfour := (molIso_relabel_symm (tensor_four_interchange P Q P Q).symm).symm
    rw [swapMiddleEquiv_symm, swapMiddleEquiv_symm] at hfour
    have hR : relabelMol (swapMiddleEquiv a₁ a₁ a₂ a₂) (swapMiddleEquiv b₁ b₁ b₂ b₂)
          (arxiv_1309_6914.tensor (arxiv_1309_6914.tensor P P)
            (arxiv_1309_6914.tensor Q Q)) =
        relabelMol (swapMiddleEquiv a₁ a₁ a₂ a₂) (Equiv.refl _)
          (relabelMol (Equiv.refl _) (swapMiddleEquiv b₁ b₁ b₂ b₂)
            (arxiv_1309_6914.tensor (arxiv_1309_6914.tensor P P)
              (arxiv_1309_6914.tensor Q Q))) := by
      rw [relabelMol_relabelMol_eq, Equiv.refl_trans, Equiv.trans_refl]
    rw [hR] at hfour
    exact (relabelMol_congr _ _ (tensor_comp (dupSplit a₁) (arxiv_1309_6914.tensor P P)
      (dupSplit a₂) (arxiv_1309_6914.tensor Q Q))).trans
      (((comp_congr (dupSplit_add a₁ a₂) hfour).trans
        (comp_relabel_mid (swapMiddleEquiv a₁ a₁ a₂ a₂) D _)).trans
        (comp_relabel_right D (swapMiddleEquiv b₁ b₁ b₂ b₂) _)).symm
  exact ((ForwardReduces.relabel (Equiv.refl (Fin (a₁ + a₂))) (swapMiddleEquiv b₁ b₁ b₂ b₂)
    (ForwardReduces.tensor_both hP hQ)).congr_left hl).congr_right hm

/-- Every `1 → 1` `IsPropagator` is an `IsDistPropagator`. -/
theorem IsPropagator.isDistPropagator {α : Type u} {P : Mol α 1 1} (hP : IsPropagator P) :
    IsDistPropagator P :=
  (ForwardReduces.congr_left (comp_congr (MolIso.refl P) dupSplit_one) hP).congr_right
    (comp_congr dupSplit_one.symm (MolIso.refl _))

/-- Every `0 → 1` `IsDistPropagator` is a `1 → 0`-less `IsMultiplier`. -/
theorem IsDistPropagator.isMultiplier {α : Type u} {A : Mol α 0 1} (hA : IsDistPropagator A) :
    IsMultiplier A :=
  (ForwardReduces.congr_left (comp_congr (MolIso.refl A) dupSplit_one.symm) hA).congr_right
    (comp_id_left (arxiv_1309_6914.tensor A A))

/-- Every `0 → 1` `IsMultiplier` is an `IsDistPropagator`. -/
theorem IsMultiplier.isDistPropagator {α : Type u} {A : Mol α 0 1} (hA : IsMultiplier A) :
    IsDistPropagator A :=
  (ForwardReduces.congr_left (comp_congr (MolIso.refl A) dupSplit_one) hA).congr_right
    (comp_id_left (arxiv_1309_6914.tensor A A)).symm

/-- `idWire` is an `IsDistPropagator`. -/
theorem idWire_isDistPropagator {α : Type u} : IsDistPropagator (idWire (α := α)) :=
  idWire_isPropagator.isDistPropagator

/-- `idMol m` is an `IsDistPropagator` for every `m : ℕ`. -/
theorem idMol_isDistPropagator {α : Type u} (m : ℕ) : IsDistPropagator (idMol (α := α) m) := by
  induction m with
  | zero => exact .iso ((comp_id_left emptyMol).trans (tensor_emptyMol_right emptyMol).symm
      |>.trans (comp_id_left _).symm)
  | succ m ih => exact (ih.tensor idWire_isDistPropagator).of_molIso (tensor_idMol m 1)

/-- `swapMol` is an `IsDistPropagator`. -/
theorem swapMol_isDistPropagator {α : Type u} : IsDistPropagator (swapMol (α := α)) := by
  have hdup := (dupSplit_add (α := α) 1 1).trans
    (relabelMol_congr _ _ (tensor_congr dupSplit_one dupSplit_one))
  have hsw : swapMol (α := α) = permMol (finAddCommEquiv 1 1) :=
    congrArg permMol (Equiv.ext fun x ↦ by fin_cases x <;> rfl)
  have hss : MolIso (tensor (swapMol (α := α)) swapMol)
      (permMol (finSumCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1))) := by
    refine ⟨rfl, Equiv.refl (Fin 0), fun v ↦ Fin.elim0 v, fun x ↦ ?_⟩
    rcases x with idx | p
    · obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective idx <;>
        [rw [tensor_wire_inl_inl]; rw [tensor_wire_inl_inr]] <;>
        [exact congrArg Sum.inl (finSumCongr_inl _ _ i).symm;
         exact congrArg Sum.inl (finSumCongr_inr _ _ j).symm]
    · rcases (tensorOutEquiv (swapMol (α := α)) swapMol).surjective p with ⟨p₁ | p₂, rfl⟩ <;>
        exact Fin.elim0 (by first | exact p₁.1 | exact p₂.1)
  have hl : MolIso (comp (swapMol (α := α)) (dupSplit 2))
      (relabelMol (Equiv.refl (Fin 2)) ((finAddCommEquiv 2 2).trans (swapMiddleEquiv 1 1 1 1))
        (tensor fanOutNode fanOutNode)) := by
    rw [hsw]
    have h1 := ((comp_congr (MolIso.refl _) hdup).trans (comp_relabel_right _ _ _)).trans
      (relabelMol_congr _ _ (comp_permMol_left (finAddCommEquiv 1 1)
        (tensor (fanOutNode (α := α)) fanOutNode)))
    rw [relabelMol_relabelMol_eq, Equiv.refl_trans, finAddCommEquiv_symm] at h1
    have hc := (molIso_relabel_symm (tensor_comm (fanOutNode (α := α)) fanOutNode).symm).symm
    rw [finAddCommEquiv_symm, finAddCommEquiv_symm] at hc
    have h2 := relabelMol_congr (finAddCommEquiv 1 1) (swapMiddleEquiv 1 1 1 1) hc
    rw [relabelMol_relabelMol_eq, equiv_eq_refl ((finAddCommEquiv 1 1).trans _)
      fun x ↦ by fin_cases x <;> rfl] at h2
    exact h1.trans h2
  have hr : MolIso (comp (dupSplit (α := α) 2) (tensor swapMol swapMol))
      (relabelMol (Equiv.refl (Fin 2))
        ((swapMiddleEquiv 1 1 1 1).trans (finSumCongr (Equiv.swap 0 1) (Equiv.swap 0 1)))
        (tensor fanOutNode fanOutNode)) := by
    refine (comp_congr hdup hss).trans ((comp_permMol_right _ _).trans ?_)
    rw [relabelMol_relabelMol_eq, Equiv.refl_trans]; exact MolIso.refl _
  rw [show (finAddCommEquiv 2 2).trans (swapMiddleEquiv 1 1 1 1) =
      (swapMiddleEquiv 1 1 1 1).trans (finSumCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.swap 0 1)) from
    Equiv.ext fun x ↦ by fin_cases x <;> rfl] at hl
  exact .iso (hl.trans hr.symm)

/-- `appNode` is an `IsDistPropagator` via `δ₁⁺`. -/
theorem appNode_isDistPropagator {α : Type u} : IsDistPropagator (appNode (α := α)) := by
  have hdup := ((dupSplit_add (α := α) 1 1).trans (relabelMol_congr _ _
    (tensor_congr dupSplit_one dupSplit_one))).trans
    (comp_permMol_right (tensor fanOutNode fanOutNode) (swapMiddleEquiv 1 1 1 1)).symm
  refine ((ForwardReduces.single (forwardMove_root (Enzyme.isForward_plus .distApp))).congr_left
    (comp_congr (MolIso.refl appNode) dupSplit_one)).congr_right ?_
  change MolIso
    (comp (tensor fanOutNode fanOutNode) (comp swapMiddleFour (tensor appNode appNode))) _
  exact (comp_assoc _ _ _).symm.trans (comp_congr hdup.symm (MolIso.refl _))

/-- Application of two multipliers is a multiplier (`ad_1.jpg`). -/
theorem IsMultiplier.appMol {α : Type u} {A D : Mol α 0 1}
    (hA : IsMultiplier A) (hD : IsMultiplier D) : IsMultiplier (appMol A D) :=
  ((hA.isDistPropagator.tensor hD.isDistPropagator).comp appNode_isDistPropagator).isMultiplier

/-- Abstraction with terminated bound variable (`λx. ...`, `var` sent to `terminalNode`). -/
@[expose] def absTerm {α : Type u} : Mol α 1 1 := comp absNode (tensor idWire terminalNode)

@[simp] lemma absTerm_isPure {α : Type u} : (absTerm (α := α)).IsPure :=
  comp_isPure absNode_isPure (tensor_isPure idWire_isPure terminalNode_isPure)

/-- `absTerm` is a `1 → 1` propagator via `δ₂⁺` and `π₂⁺` (`bckw_6.jpg`). -/
theorem absTerm_isPropagator {α : Type u} : IsPropagator (absTerm (α := α)) := by
  have hlhs : MolIso (comp (absTerm (α := α)) fanOutNode)
      (comp distAbsLHS (tensor (idMol 2) terminalNode)) :=
    (comp_assoc _ _ _).trans ((comp_congr (MolIso.refl _)
      (((comp_congr (MolIso.refl _) (tensor_emptyMol_right fanOutNode).symm).trans
        ((tensor_comp idWire fanOutNode terminalNode emptyMol).symm.trans
          (tensor_congr (comp_id_left fanOutNode) (comp_id_right terminalNode)))).trans
        ((tensor_comp fanOutNode (idMol 2) idWire terminalNode).symm.trans
          (tensor_congr (comp_id_right fanOutNode) (comp_id_left terminalNode))).symm)).trans
      (comp_assoc _ _ _).symm)
  have ht2 : MolIso (comp swapMiddleFour (tensor (idMol (α := α) 2)
        (tensor terminalNode terminalNode)))
      (tensor (tensor idWire terminalNode) (tensor idWire terminalNode)) := by
    have hfour := relabelMol_congr (swapMiddleEquiv 1 1 1 1) (Equiv.refl (Fin 2))
      (tensor_four_interchange (idWire (α := α)) terminalNode idWire terminalNode).symm
    rw [equiv_eq_refl (swapMiddleEquiv 1 0 1 0) fun x ↦ by fin_cases x <;> rfl,
      relabelMol_relabelMol_eq, equiv_eq_refl ((swapMiddleEquiv 1 1 1 1).trans _)
      fun x ↦ by fin_cases x <;> rfl] at hfour
    refine (comp_permMol_left (swapMiddleEquiv 1 1 1 1) _).trans ?_; rw [swapMiddleEquiv_symm]
    exact (relabelMol_congr (swapMiddleEquiv 1 1 1 1) (Equiv.refl (Fin 2))
      (tensor_congr (tensor_idMol 1 1).symm (MolIso.refl _))).trans
      (hfour.trans (relabelMol_refl _))
  have hpre : MolIso (comp distAbsRHS (tensor (idMol (α := α) 2) terminalNode))
      (comp fanOutNode (comp (tensor absNode absNode) (comp swapMiddleFour
        (tensor (idMol 2) (comp (comp swapMol fanInNode) terminalNode))))) :=
    (comp_assoc fanOutNode _ _).trans (comp_congr (MolIso.refl fanOutNode)
      ((comp_assoc _ _ _).trans (comp_congr (MolIso.refl _) ((comp_assoc _ _ _).trans
        (comp_congr (MolIso.refl _) ((tensor_comp (idMol (α := α) 2) (idMol 2)
          (comp swapMol fanInNode) terminalNode).symm.trans
          (tensor_congr (comp_id_left (idMol 2)) (MolIso.refl _))))))))
  have hpost := comp_congr (MolIso.refl fanOutNode) ((comp_congr (MolIso.refl _) ht2).trans
    (tensor_comp absNode (tensor idWire terminalNode) absNode (tensor idWire terminalNode)).symm)
  have h1 := (ForwardReduces.single (forwardMove_root (Enzyme.isForward_plus .distAbs))).comp_left
    (tensor (idMol (α := α) 2) terminalNode)
  have h2 := (((terminalNode_isCoMultiplier.comp_swapMol.tensor_right (idMol (α := α) 2)).comp_right
    swapMiddleFour |>.comp_right (tensor absNode absNode) |>.comp_right fanOutNode).congr_left
    hpre).congr_right hpost
  exact (h1.congr_left hlhs).trans h2

/-- Any `IsDistPropagator` `B : Mol α k 1` wrapped in `absLadder k` and traced along `k` feedback
wires is a `0 → 1` multiplier (`bckw_3.jpg`, `bckw_6.jpg`). -/
theorem trace_absLadder_isMultiplier {α : Type u} {k : ℕ} (B : Mol α k 1)
    (hB : IsDistPropagator B) :
    IsMultiplier (trace k (relabelMol (finCastEquiv (Nat.zero_add k).symm)
      (Equiv.refl (Fin (1 + k))) (comp B (absLadder k)))) := by
  let e₀ := finCastEquiv (Nat.zero_add k).symm
  let L := comp B (absLadder k)
  let M := trace k (relabelMol e₀ (Equiv.refl (Fin (1 + k))) L)
  let tail := comp (swapMiddleMol (α := α) 1 k 1 k) (tensor (idMol 2) (fanInZip k))
  have h1 : ForwardReduces (comp M fanOutNode) (trace k (relabelMol e₀ (Equiv.refl (Fin (2 + k)))
      (comp (dupSplit k) (comp (tensor L L) tail)))) := by
    have hla := (trace_comp_left _ fanOutNode).trans (trace_congr k
      ((comp_relabel_left e₀ L _).trans (relabelMol_congr _ _ (comp_assoc B (absLadder k) _))))
    have hdist := ForwardReduces.trace_wires k (ForwardReduces.relabel e₀ (Equiv.refl (Fin (2 + k)))
      ((absLadder_dist (α := α) k).comp_right B))
    have hmid : MolIso (comp B (comp fanOutNode (comp (tensor (absLadder k) (absLadder k)) tail)))
        (comp (comp B (dupSplit 1)) (comp (tensor (absLadder k) (absLadder k)) tail)) :=
      (comp_assoc B fanOutNode _).symm.trans (comp_congr (comp_congr (MolIso.refl B)
        dupSplit_one.symm) (MolIso.refl _))
    have hprop := ForwardReduces.trace_wires k (ForwardReduces.relabel e₀ (Equiv.refl (Fin (2 + k)))
      (ForwardReduces.comp_left (comp (tensor (absLadder k) (absLadder k)) tail) hB))
    have hreassoc : MolIso (comp (comp (dupSplit k) (tensor B B))
          (comp (tensor (absLadder k) (absLadder k)) tail))
        (comp (dupSplit k) (comp (tensor L L) tail)) :=
      (comp_assoc (dupSplit k) (tensor B B) _).trans (comp_congr (MolIso.refl _)
        ((comp_assoc _ _ _).symm.trans (comp_congr
          (tensor_comp B (absLadder k) B (absLadder k)).symm (MolIso.refl _))))
    exact (hdist.congr_left hla).trans ((hprop.congr_left (trace_congr k
      (relabelMol_congr _ _ hmid))).congr_right (trace_congr k (relabelMol_congr _ _ hreassoc)))
  let N := comp (tensor L L) (swapMiddleMol 1 k 1 k)
  let D := relabelMol e₀ (Equiv.refl (Fin (k + k))) (dupSplit (α := α) k)
  have hdinat : MolIso (trace k (relabelMol e₀ (Equiv.refl (Fin (2 + k)))
        (comp (dupSplit k) (comp (tensor L L) tail))))
      (trace (k + k) (relabelMol (finCastEquiv (Nat.zero_add (k + k)).symm)
        (Equiv.refl (Fin (2 + (k + k)))) (comp (comp (fanInZip k) (dupSplit k)) N))) := by
    have hp1 : MolIso (relabelMol e₀ (Equiv.refl (Fin (2 + k)))
          (comp (dupSplit k) (comp (tensor L L) tail)))
        (comp (comp D N) (tensor (idMol 2) (fanInZip k))) :=
      (comp_relabel_left e₀ (dupSplit k) _).symm.trans
        ((comp_congr (MolIso.refl D) (comp_assoc _ _ _).symm).trans (comp_assoc _ _ _).symm)
    have hD : relabelMol e₀.symm (Equiv.refl (Fin (k + k))) D = dupSplit (α := α) k := by
      dsimp only [D]; rw [relabelMol_relabelMol_eq, Equiv.self_trans_symm, Equiv.refl_trans,
        relabelMol_refl_eq]
    have hp2 : MolIso (comp (tensor (idMol 0) (fanInZip k)) (comp D N))
        (relabelMol (finCastEquiv (Nat.zero_add (k + k)).symm) (Equiv.refl (Fin (2 + (k + k))))
          (comp (comp (fanInZip k) (dupSplit k)) N)) := by
      refine (comp_congr (tensor_emptyMol_left (fanInZip k)) (MolIso.refl _)).trans
        ((comp_relabel_swap_mid (finCastEquiv (Nat.zero_add (k + k)).symm) e₀ (fanInZip k)
          (comp D N)).trans (relabelMol_congr _ _ ((comp_congr (MolIso.refl _)
          ((comp_relabel_left e₀.symm D N).symm.trans ?_)).trans (comp_assoc _ _ N).symm)))
      rw [hD]; exact MolIso.refl _
    exact (trace_congr k hp1).trans ((trace_dinatural (comp D N) (fanInZip k)).trans
      (trace_congr (k + k) hp2))
  have hcancel : ForwardReduces
      (trace (k + k) (relabelMol (finCastEquiv (Nat.zero_add (k + k)).symm)
        (Equiv.refl (Fin (2 + (k + k)))) (comp (comp (fanInZip k) (dupSplit k)) N)))
      (trace (k + k) (relabelMol (finCastEquiv (Nat.zero_add (k + k)).symm)
        (swapMiddleEquiv 1 k 1 k) (tensor L L))) :=
    (ForwardReduces.trace_wires (k + k) (ForwardReduces.relabel _ _
      ((fanInZip_comp_dupSplit k).comp_left N))).congr_right (trace_congr (k + k)
        ((relabelMol_congr _ _ ((comp_id_left N).trans (comp_permMol_right (tensor L L)
          (swapMiddleEquiv 1 k 1 k)))).trans (by
            rw [relabelMol_relabelMol_eq, Equiv.trans_refl, Equiv.refl_trans]
            exact MolIso.refl _)))
  have hfinal : MolIso (trace (k + k) (relabelMol (finCastEquiv (Nat.zero_add (k + k)).symm)
        (swapMiddleEquiv 1 k 1 k) (tensor L L))) (tensor M M) := by
    let L' := relabelMol e₀ (Equiv.refl (Fin (1 + k))) L
    have htr : MolIso (tensor (trace k L') (trace k L'))
        (trace (k + k) (relabelMol
          (((finAddAssocEquiv (0 + k) 0 k).symm.trans
            (relabelLeft k (pullRightFeedbackEquiv 0 0 k))).trans (finAddAssocEquiv 0 k k))
          (((finAddAssocEquiv (1 + k) 1 k).symm.trans
            (relabelLeft k (pullRightFeedbackEquiv 1 1 k))).trans (finAddAssocEquiv (1 + 1) k k))
          (tensor L' L'))) := by
      have h1 := (trace_tensor_right L' (trace k L')).symm
      have h2 := (trace_congr k (relabelMol_congr (pullRightFeedbackEquiv 0 0 k)
        (pullRightFeedbackEquiv 1 1 k) (trace_tensor_left L' L').symm)).trans
        (trace_congr k (trace_relabel_ext (pullRightFeedbackEquiv 0 0 k)
          (pullRightFeedbackEquiv 1 1 k) k _).symm)
      have h3 := trace_add (relabelMol (relabelLeft k (pullRightFeedbackEquiv 0 0 k))
        (relabelLeft k (pullRightFeedbackEquiv 1 1 k))
        (relabelMol (finAddAssocEquiv (0 + k) 0 k).symm (finAddAssocEquiv (1 + k) 1 k).symm
          (tensor L' L')))
      refine h1.trans (h2.trans (h3.trans ?_))
      rw [relabelMol_relabelMol_eq, relabelMol_relabelMol_eq]; exact MolIso.refl _
    have hten : tensor L' L' = relabelMol (finSumCongr e₀ e₀) (Equiv.refl (Fin ((1 + k) + (1 + k))))
        (tensor L L) := by
      have h := tensor_relabelMol_eq e₀ (Equiv.refl (Fin (1 + k))) e₀ (Equiv.refl (Fin (1 + k))) L L
      rwa [finSumCongr_refl] at h
    rw [hten, relabelMol_relabelMol_eq] at htr
    have heIn : (finSumCongr e₀ e₀).trans (((finAddAssocEquiv (0 + k) 0 k).symm.trans
          (relabelLeft k (pullRightFeedbackEquiv 0 0 k))).trans (finAddAssocEquiv 0 k k)) =
        finCastEquiv (Nat.zero_add (k + k)).symm := by
      ext x; simp only [e₀, Equiv.trans_apply, finSumCongr_val, finCastEquiv_val,
        finAddAssocEquiv_symm_val, relabelLeft_val, pullRightFeedbackEquiv_val,
        finAddAssocEquiv_val]; split_ifs <;> omega
    have heOut : (Equiv.refl (Fin ((1 + k) + (1 + k)))).trans
          (((finAddAssocEquiv (1 + k) 1 k).symm.trans
            (relabelLeft k (pullRightFeedbackEquiv 1 1 k))).trans (finAddAssocEquiv (1 + 1) k k)) =
        swapMiddleEquiv 1 k 1 k := by
      ext x; simp only [Equiv.trans_apply, Equiv.refl_apply, finAddAssocEquiv_val,
        finAddAssocEquiv_symm_val, relabelLeft_val, pullRightFeedbackEquiv_val,
        swapMiddleEquiv_val]; split_ifs <;> omega
    rw [heIn, heOut] at htr; exact htr.symm
  exact (h1.trans (hcancel.congr_left hdinat)).congr_right hfinal

end BetaPlusAndDistributivity

end

end Papers.arxiv_1309_6914
