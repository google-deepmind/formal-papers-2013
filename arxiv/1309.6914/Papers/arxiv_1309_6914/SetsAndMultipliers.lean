module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.ZippersAndLocks

import Mathlib.Tactic.FinCases

/-!
# Parallel Sets, Pair Switch, and Zipper Multipliers

Formalizes parallel sets (`betaSet`, `phiSet`, `mixedSet`), the dual-enzyme pair switch
(`phiPair`, `betaPair`, `pairSwitch`), and the inductive zipper multiplier construction
(`zipBetaLayer_isPropagator`, `betaZipperSpine_isPropagator`, `betaZipper_isMultiplier`) from
Section 3 (`concrete_machine.tex:520-580`, `zip_list_2.jpg`, `zip_list_201.jpg`,
`zip_list_5.jpg`, `zip_split_1.jpg`–`zip_split_5.jpg`) of Marius Buliga, *Chemical concrete
machine* (`arXiv:1309.6914v1`), under standard Lean axioms.

## Formalization notes

In `concrete_machine.tex:553` (`zip_list_5.jpg` prose), "couple $A$ with $D$ and $C$ with $D$" is a
typographical slip for `(C, B)_φ` and `(A, D)_φ` shown in `zip_list_5.jpg`, formalized in
`pairSwitch_beta_reduces`.
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section SetsAndPairs

/-- Sequential chain of `1 → 1` modules (`zip_list_2.jpg`). -/
@[expose] def chainSpine {α : Type u} : List (Mol α 1 1) → Mol α 1 1
  | [] => idWire | m :: ms => comp m (chainSpine ms)

@[simp] lemma chainSpine_nil {α : Type u} : (chainSpine (α := α) []) = idWire := rfl
@[simp] lemma chainSpine_cons {α : Type u} (m : Mol α 1 1) (ms : List (Mol α 1 1)) :
    chainSpine (m :: ms) = comp m (chainSpine ms) := rfl

/-- Single `β`-set cell releasing `(A, A')` via `β⁺` (`zip_list_2.jpg` top). -/
@[expose] def betaSetCell {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) : Mol α 1 1 :=
  comp (tensor idWire A) (comp betaLHS (tensor idWire A'))

/-- Single `φ`-set cell releasing `(A, A')` via `φ⁺` (`zip_list_2.jpg` middle). -/
@[expose] def phiSetCell {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) : Mol α 1 1 :=
  comp (tensor A idWire) (comp phiLHS (tensor idWire A'))

/-- Parallel `β`-set of `(A, A')` pairs between `E` and `E'` (`zip_list_2.jpg` top). -/
@[expose] def betaSet {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E' : Mol α 1 0) : Mol α 0 0 :=
  comp E (comp (chainSpine (xs.map fun p ↦ betaSetCell p.1 p.2)) E')

/-- Parallel `φ`-set of `(A, A')` pairs between `E` and `E'` (`zip_list_2.jpg` middle). -/
@[expose] def phiSet {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E' : Mol α 1 0) : Mol α 0 0 :=
  comp E (comp (chainSpine (xs.map fun p ↦ phiSetCell p.1 p.2)) E')

/-- Parallel mixed set (`zip_list_2.jpg` bottom): `.inl (A, A')` reacts under `β⁺`, `.inr (A, A')`
reacts under `φ⁺`. -/
@[expose] def mixedSet {α : Type u} (E : Mol α 0 1)
    (xs : List ((Mol α 0 1 × Mol α 1 0) ⊕ (Mol α 0 1 × Mol α 1 0))) (E' : Mol α 1 0) :
    Mol α 0 0 :=
  comp E (comp (chainSpine (xs.map
    (Sum.elim (fun p ↦ betaSetCell p.1 p.2) (fun p ↦ phiSetCell p.1 p.2)))) E')

private lemma betaSetCell_betaStep {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) :
    EnzymeStep Enzyme.betaPlus (betaSetCell A A') (tensor idWire (comp A A')) :=
  (((enzymeStep_root Enzyme.betaPlus).comp_left (tensor idWire A')).comp_right
    (tensor idWire A)).congr (.refl _) ((comp_congr (.refl _) (comp_id_left _)).trans
      ((tensor_comp idWire idWire A A').symm.trans (tensor_congr (comp_id_left idWire) (.refl _))))

private lemma phiSetCell_phiStep {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) :
    EnzymeStep Enzyme.phiPlus (phiSetCell A A') (tensor idWire (comp A A')) :=
  (((enzymeStep_root Enzyme.phiPlus).comp_left (tensor idWire A')).comp_right
    (tensor A idWire)).congr (.refl _) ((comp_assoc (tensor A idWire) swapMol _).symm.trans
      ((comp_congr (comp_tensorA_swap A) (.refl _)).trans
        ((tensor_comp idWire idWire A A').symm.trans
          (tensor_congr (comp_id_left idWire) (.refl _)))))

private lemma chain_ends_step_at {α : Type u} {e : Enzyme} {m : Mol α 1 1} {G : Mol α 0 0}
    (hs : EnzymeStep e m (tensor idWire G)) (E : Mol α 0 1) (pre post : List (Mol α 1 1))
    (E' : Mol α 1 0) :
    EnzymeStep e (comp E (comp (chainSpine (pre ++ m :: post)) E'))
      (tensor (comp E (comp (chainSpine (pre ++ post)) E')) G) := by
  have hsp : EnzymeStep e (chainSpine (pre ++ m :: post))
      (tensor (chainSpine (pre ++ post)) G) := by
    induction pre with
    | nil =>
      exact (hs.comp_left (chainSpine post)).congr (.refl _)
        ((comp_garb_left idWire G _).trans (tensor_congr (comp_id_left _) (.refl _)))
    | cons x _ ih => exact (ih.comp_right x).congr (.refl _) (comp_garb_right x _ G)
  exact ((hsp.comp_left E').comp_right E).congr (.refl _)
    (comp_ends_garb E (chainSpine (pre ++ post)) E' G)

private lemma list_split_eq {T : Type*} (xs : List T) (k : ℕ) (hk : k < xs.length) :
    xs = xs.take k ++ xs[k] :: xs.drop (k + 1) := by
  have h := List.take_append_drop (k + 1) xs
  rw [← List.take_append_getElem hk, List.append_assoc, List.singleton_append] at h; exact h.symm

private lemma chain_ends_step_getElem {α : Type u} {e : Enzyme}
    (cell : Mol α 0 1 × Mol α 1 0 → Mol α 1 1)
    (hcell : ∀ p, EnzymeStep e (cell p) (tensor idWire (comp p.1 p.2))) (E : Mol α 0 1)
    (xs : List (Mol α 0 1 × Mol α 1 0)) (E' : Mol α 1 0) (k : ℕ) (hk : k < xs.length) :
    EnzymeStep e (comp E (comp (chainSpine (xs.map cell)) E'))
      (tensor (comp E (comp (chainSpine ((xs.eraseIdx k).map cell)) E'))
        (comp xs[k].1 xs[k].2)) := by
  have hm : xs.map cell = (xs.take k).map cell ++ cell xs[k] :: (xs.drop (k + 1)).map cell := by
    rw [← List.map_cons, ← List.map_append, ← list_split_eq xs k hk]
  rw [hm, List.eraseIdx_eq_take_drop_succ, List.map_append]
  exact chain_ends_step_at (hcell xs[k]) E _ _ E'

/-- Parallel readiness in `betaSet`: any `k`-th cell fires via `β⁺` (`zip_list_2.jpg`). -/
theorem betaSet_step_getElem {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E2 : Mol α 1 0) (k : ℕ) (hk : k < xs.length) :
    EnzymeStep Enzyme.betaPlus (betaSet E xs E2)
      (tensor (betaSet E (xs.eraseIdx k) E2) (comp xs[k].1 xs[k].2)) :=
  chain_ends_step_getElem (fun p ↦ betaSetCell p.1 p.2)
    (fun p ↦ betaSetCell_betaStep p.1 p.2) E xs E2 k hk

/-- All elements of a `β`-set reduce under `β⁺` to `comp p.1 p.2` (`zip_list_201.jpg`). -/
theorem betaSet_reduces {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E2 : Mol α 1 0) : EnzymeReduces Enzyme.betaPlus (betaSet E xs E2)
      (tensor (comp E E2) (molTensorList (xs.map fun p ↦ comp p.1 p.2))) :=
  chain_ends_reduces betaSet
    (fun E p _ E2 ↦ chain_ends_step_at (betaSetCell_betaStep p.1 p.2) E [] _ E2)
    chain_nil_iso E xs E2

/-- Lifts `betaSet_reduces` to `ForwardReduces`. -/
theorem betaSet_forwardReduces {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E2 : Mol α 1 0) : ForwardReduces (betaSet E xs E2)
      (tensor (comp E E2) (molTensorList (xs.map fun p ↦ comp p.1 p.2))) :=
  (betaSet_reduces E xs E2).toForwardReduces (Enzyme.isForward_plus .beta)

/-- Parallel readiness in `phiSet`: any `k`-th cell fires via `φ⁺` (`zip_list_2.jpg`). -/
theorem phiSet_step_getElem {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E2 : Mol α 1 0) (k : ℕ) (hk : k < xs.length) :
    EnzymeStep Enzyme.phiPlus (phiSet E xs E2)
      (tensor (phiSet E (xs.eraseIdx k) E2) (comp xs[k].1 xs[k].2)) :=
  chain_ends_step_getElem (fun p ↦ phiSetCell p.1 p.2)
    (fun p ↦ phiSetCell_phiStep p.1 p.2) E xs E2 k hk

/-- All elements of a `φ`-set reduce under `φ⁺` to `comp p.1 p.2` (`zip_list_2.jpg`). -/
theorem phiSet_reduces {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E2 : Mol α 1 0) : EnzymeReduces Enzyme.phiPlus (phiSet E xs E2)
      (tensor (comp E E2) (molTensorList (xs.map fun p ↦ comp p.1 p.2))) :=
  chain_ends_reduces phiSet
    (fun E p _ E2 ↦ chain_ends_step_at (phiSetCell_phiStep p.1 p.2) E [] _ E2)
    chain_nil_iso E xs E2

/-- Lifts `phiSet_reduces` to `ForwardReduces`. -/
theorem phiSet_forwardReduces {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E2 : Mol α 1 0) : ForwardReduces (phiSet E xs E2)
      (tensor (comp E E2) (molTensorList (xs.map fun p ↦ comp p.1 p.2))) :=
  (phiSet_reduces E xs E2).toForwardReduces (Enzyme.isForward_plus .phi)

/-- Parallel readiness in `mixedSet`: any `k`-th cell fires immediately via `β⁺` or `φ⁺`
(`zip_list_2.jpg` bottom). -/
theorem mixedSet_step_getElem {α : Type u} (E : Mol α 0 1)
    (xs : List ((Mol α 0 1 × Mol α 1 0) ⊕ (Mol α 0 1 × Mol α 1 0))) (E' : Mol α 1 0)
    (k : ℕ) (hk : k < xs.length) : ForwardMove (mixedSet E xs E')
      (tensor (mixedSet E (xs.eraseIdx k) E')
        (Sum.elim (fun p ↦ comp p.1 p.2) (fun p ↦ comp p.1 p.2) xs[k])) := by
  let f : (Mol α 0 1 × Mol α 1 0) ⊕ (Mol α 0 1 × Mol α 1 0) → Mol α 1 1 :=
    Sum.elim (fun p ↦ betaSetCell p.1 p.2) (fun p ↦ phiSetCell p.1 p.2)
  have hm : xs.map f = (xs.take k).map f ++ f xs[k] :: (xs.drop (k + 1)).map f := by
    rw [← List.map_cons, ← List.map_append, ← list_split_eq xs k hk]
  rw [mixedSet, mixedSet, hm, List.eraseIdx_eq_take_drop_succ, List.map_append]
  cases hx : xs[k] with
  | inl p => exact ⟨.betaPlus, Enzyme.isForward_plus .beta,
      chain_ends_step_at (betaSetCell_betaStep p.1 p.2) E _ _ E'⟩
  | inr p => exact ⟨.phiPlus, Enzyme.isForward_plus .phi,
      chain_ends_step_at (phiSetCell_phiStep p.1 p.2) E _ _ E'⟩

/-- A mixed set releases `.inl` cells via `β⁺` and `.inr` cells via `φ⁺`, reducing in
`ForwardReduces` to `comp E E2` and all pairs (`zip_list_2.jpg` bottom). -/
theorem mixedSet_reduces {α : Type u} (E : Mol α 0 1)
    (xs : List ((Mol α 0 1 × Mol α 1 0) ⊕ (Mol α 0 1 × Mol α 1 0))) (E2 : Mol α 1 0) :
    ForwardReduces (mixedSet E xs E2) (tensor (comp E E2) (molTensorList (xs.map
      (Sum.elim (fun p ↦ comp p.1 p.2) (fun p ↦ comp p.1 p.2))))) := by
  induction xs with
  | nil => exact .iso (chain_nil_iso E E2)
  | cons x _ ih =>
    exact .step (mixedSet_step_getElem E (x :: _) E2 0 (by simp))
      ((ih.tensor_left _).congr_right (tensor_garb_cons ..))

/-- `φ`-pair `(A, B)_φ` (`zip_list_5.jpg` top): `phiLHS` feeding `B` (top) and `A` (bottom). -/
@[expose] def phiPair {α : Type u} (A B : Mol α 1 0) : Mol α 2 0 := comp phiLHS (tensor B A)

/-- `β`-pair `(A, B)_β` (`zip_list_5.jpg` second row): `betaLHS` feeding `A` and `B`. -/
@[expose] def betaPair {α : Type u} (A B : Mol α 1 0) : Mol α 2 0 := comp betaLHS (tensor A B)

/-- Dual-enzyme pair switch molecule (`zip_list_5.jpg` bottom octagon). -/
@[expose] def pairSwitch {α : Type u} (A B C D : Mol α 1 0) : Mol α 4 0 :=
  comp (tensor idWire (tensor betaLHS idWire) : Mol α 4 4) (comp (swapMiddleMol 1 1 1 1)
    (comp (tensor phiLHS phiLHS) (comp (tensor idWire (tensor betaLHS idWire) : Mol α 4 4)
      (tensor B (tensor (tensor C D) A)))))

/-- Input relabeling `(0↦1, 1↦2, 2↦0, 3↦3)` matching the `2 φ⁺` pairing of `pairSwitch`. -/
@[expose] def pairPhiInputEquiv : Fin 4 ≃ Fin 4 where
  toFun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3
  invFun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `pairSwitch A B C D` reduces via `2 β⁺` to `tensor (phiPair C B) (phiPair A D)` up to
`swapMiddleEquiv 1 1 1 1` input pairing (`zip_list_5.jpg` left). -/
theorem pairSwitch_beta_reduces {α : Type u} (A B C D : Mol α 1 0) :
    EnzymeReduces Enzyme.betaPlus (pairSwitch A B C D)
      (relabelMol (swapMiddleEquiv 1 1 1 1) (.refl (Fin 0))
        (tensor (phiPair C B) (phiPair A D))) := by
  let midB : Mol α 4 4 := tensor idWire (tensor betaLHS idWire)
  let vecABCD : Mol α 4 0 := tensor B (tensor (tensor C D) A)
  have h4 : MolIso (tensor (idWire (α := α)) (tensor (idMol 2) idWire)) (idMol 4) :=
    ⟨rfl, .refl _, fun v ↦ Fin.elim0 v,
      fun x ↦ by rcases x with i | p <;> [fin_cases i <;> rfl; exact Fin.elim0 p.1]⟩
  have hB : EnzymeStep Enzyme.betaPlus midB (idMol 4) :=
    (((enzymeStep_root Enzyme.betaPlus).tensor_left idWire).tensor_right idWire).congr (.refl _) h4
  have h1 := (hB.comp_left (comp (swapMiddleMol 1 1 1 1)
    (comp (tensor phiLHS phiLHS) (comp midB vecABCD)))).congr (.refl _) (comp_id_left _)
  have h2 := (((hB.comp_left vecABCD).comp_right (tensor phiLHS phiLHS)).comp_right
    (swapMiddleMol 1 1 1 1)).congr (.refl _)
    (comp_congr (.refl _) (comp_congr (.refl _) (comp_id_left _)))
  have hsw : MolIso (comp (swapMiddleMol (α := α) 1 1 1 1) (tensor (phiPair C B) (phiPair A D)))
      (relabelMol (swapMiddleEquiv 1 1 1 1) (.refl (Fin 0))
        (tensor (phiPair C B) (phiPair A D))) := by
    have hc := comp_permMol_left (swapMiddleEquiv 1 1 1 1) (tensor (phiPair C B) (phiPair A D))
    rwa [swapMiddleEquiv_symm] at hc
  exact .step h1 (.step h2 (.iso ((comp_congr (.refl _) ((comp_congr (.refl _)
    ((tensor_congr (.refl B) (molIso_tensor_assoc C D A rfl rfl)).trans
      (molIso_tensor_assoc B C (tensor D A) rfl rfl).symm)).trans
    (tensor_comp phiLHS (tensor B C) phiLHS (tensor D A)).symm)).trans hsw)))

private lemma comp_relabel_four {α : Type u} (e₁ e₂ : Fin 4 ≃ Fin 4) (M₁ : Mol α 4 4)
    (M₂ : Mol α 4 0) :
    MolIso (comp (relabelMol e₁ e₂ M₁) (relabelMol e₂ (.refl (Fin 0)) M₂))
      (relabelMol e₁ (.refl (Fin 0)) (comp M₁ M₂)) :=
  (comp_congr (relabelMol_relabelMol (.refl (Fin 4)) e₂ e₁ (.refl (Fin 4)) M₁).symm
    (.refl _)).trans ((comp_relabel_left e₁ _ _).trans
      (relabelMol_congr e₁ (.refl (Fin 0)) (comp_relabel_mid e₂ M₁ M₂)))

/-- `pairSwitch A B C D` reduces via `2 φ⁺` to `tensor (betaPair A B) (betaPair C D)` up to
`pairPhiInputEquiv` input pairing (`zip_list_5.jpg` right). -/
theorem pairSwitch_phi_reduces {α : Type u} (A B C D : Mol α 1 0) :
    EnzymeReduces Enzyme.phiPlus (pairSwitch A B C D)
      (relabelMol pairPhiInputEquiv (.refl (Fin 0)) (tensor (betaPair A B) (betaPair C D))) := by
  let midB : Mol α 4 4 := tensor idWire (tensor betaLHS idWire)
  let rest : Mol α 4 0 := comp midB (tensor B (tensor (tensor C D) A))
  let eMid : Fin 4 ≃ Fin 4 := ⟨fun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2,
    fun | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1,
    fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have h1 := (((enzymeStep_root Enzyme.phiPlus).tensor_left phiLHS |>.comp_left rest).comp_right
    (swapMiddleMol 1 1 1 1)).comp_right midB
  have h2 := (((enzymeStep_root Enzyme.phiPlus).tensor_right swapMol |>.comp_left rest).comp_right
    (swapMiddleMol 1 1 1 1)).comp_right midB
  have hmid : MolIso (comp (swapMiddleMol (α := α) 1 1 1 1) (tensor swapMol swapMol))
      (permMol eMid) := ⟨rfl, .refl _, fun v ↦ Fin.elim0 v,
        fun x ↦ by rcases x with i | p <;> [fin_cases i <;> rfl; exact Fin.elim0 p.1]⟩
  let betaId2 : Mol α (2 + 2) (2 + 2) := tensor betaLHS (idMol 2)
  let id2beta : Mol α (2 + 2) (2 + 2) := tensor (idMol 2) betaLHS
  have hL : MolIso midB (relabelMol pairPhiInputEquiv pairPhiInputEquiv betaId2) := by
    have htc := tensor_congr (tensor_comm (idWire (α := α)) betaLHS).symm (.refl (idWire (α := α)))
    have htq : tensor (relabelMol (finAddCommEquiv 1 2) (finAddCommEquiv 1 2)
          (tensor (idWire (α := α)) betaLHS)) idWire =
        relabelMol pairPhiInputEquiv.symm pairPhiInputEquiv.symm
          (tensor (tensor idWire betaLHS) idWire) := by
      conv_lhs => rw [← relabelMol_refl_eq (idWire (α := α))]
      rw [tensor_relabelMol_eq, relabelMol_refl_eq, show finSumCongr (finAddCommEquiv 1 2)
        (.refl (Fin 1)) = pairPhiInputEquiv.symm by ext x; fin_cases x <;> rfl]
    rw [htq] at htc
    exact (molIso_tensor_assoc idWire betaLHS idWire rfl rfl).symm.trans
      ((molIso_relabel_symm htc).symm.trans (relabelMol_congr _ _
        ((molIso_tensor_assoc betaLHS idWire idWire rfl rfl).trans
          (tensor_congr (.refl betaLHS) molIso_idMol_two_tensor.symm))))
  have hR : MolIso (relabelMol (finAddCommEquiv 3 1) (finAddCommEquiv 3 1) midB) id2beta :=
    (relabelMol_congr _ _ (molIso_tensor_assoc idWire betaLHS idWire rfl rfl).symm).trans
      ((tensor_comm _ idWire).trans ((molIso_tensor_assoc idWire idWire betaLHS rfl rfl).symm.trans
        (tensor_congr molIso_idMol_two_tensor.symm (.refl betaLHS))))
  have hABCD : MolIso (relabelMol (finAddCommEquiv 3 1) (.refl (Fin 0))
        (tensor B (tensor (tensor C D) A))) (tensor (tensor A B) (tensor C D)) := by
    have htc := tensor_comm (tensor B (tensor C D)) A
    rw [show finAddCommEquiv 0 0 = .refl (Fin 0) by ext x; exact Fin.elim0 x] at htc
    exact (relabelMol_congr _ _ (molIso_tensor_assoc B (tensor C D) A rfl rfl).symm).trans
      (htc.trans (molIso_tensor_assoc A B (tensor C D) rfl rfl).symm)
  have hstep1 : MolIso (comp midB (permMol eMid))
      (relabelMol pairPhiInputEquiv (finAddCommEquiv 1 3) betaId2) := by
    refine (comp_congr hL (.refl _)).trans ((comp_permMol_right _ eMid).trans ?_)
    rw [relabelMol_relabelMol_eq, Equiv.trans_refl,
      show pairPhiInputEquiv.trans eMid = finAddCommEquiv 1 3 by ext x; fin_cases x <;> rfl]
    exact .refl _
  have hR_rel : MolIso rest (relabelMol (finAddCommEquiv 1 3) (.refl (Fin 0))
      (comp id2beta (tensor (tensor A B) (tensor C D)))) := by
    have h0 := (comp_relabel_four (finAddCommEquiv 3 1) (finAddCommEquiv 3 1) midB
      (tensor B (tensor (tensor C D) A))).symm.trans (comp_congr hR hABCD)
    have hc := relabelMol_congr (finAddCommEquiv 1 3) (.refl (Fin 0)) h0.symm
    rw [relabelMol_relabelMol_eq, show (finAddCommEquiv 3 1).trans (finAddCommEquiv 1 3) =
      .refl (Fin 4) by ext x; fin_cases x <;> rfl, Equiv.trans_refl, relabelMol_refl_eq] at hc
    exact hc.symm
  have hinner : MolIso (comp betaId2 (comp id2beta (tensor (tensor A B) (tensor C D))))
      (tensor (betaPair A B) (betaPair C D)) :=
    (comp_congr (.refl _) (tensor_comp (idMol 2) (tensor A B) betaLHS (tensor C D)).symm).trans
      ((comp_congr (.refl _) (tensor_congr (comp_id_left _) (.refl _))).trans
        ((tensor_comp betaLHS (tensor A B) (idMol 2) (comp betaLHS (tensor C D))).symm.trans
          (tensor_congr (.refl _) (comp_id_left _))))
  exact .step h1 (.step h2 (.iso ((comp_congr (.refl _)
    ((comp_assoc (swapMiddleMol 1 1 1 1) (tensor swapMol swapMol) rest).symm.trans
      (comp_congr hmid (.refl rest)))).trans ((comp_assoc midB (permMol eMid) rest).symm.trans
        ((comp_congr hstep1 hR_rel).trans ((comp_relabel_four pairPhiInputEquiv
          (finAddCommEquiv 1 3) betaId2 _).trans (relabelMol_congr _ _ hinner)))))))

end SetsAndPairs

section ZipperMultipliers

/-- A `β`-zipper layer over a multiplier `A`, co-multiplier `A'`, and propagator `inner` is a
propagator (`zip_split_1.jpg`–`zip_split_4.jpg`). -/
theorem zipBetaLayer_isPropagator {α : Type u} {A : Mol α 0 1} {A' : Mol α 1 0}
    {inner : Mol α 1 1} (hA : IsMultiplier A) (hA' : IsCoMultiplier A') (hi : IsPropagator inner) :
    IsPropagator (zipBetaLayer A A' inner) := by
  let L : Mol α 1 1 := comp absNode (tensor inner A'); let T : Mol α 1 2 := tensor idWire A
  let R : Mol α 1 1 := comp T appNode; let F2 : Mol α 2 4 := tensor fanOutNode fanOutNode
  let App2 : Mol α 4 2 := tensor appNode appNode
  have hR : IsPropagator R := by
    have h1 : ForwardMove (comp T (comp appNode fanOutNode)) (comp T distAppRHS) :=
      ⟨.distAppPlus, Enzyme.isForward_plus .distApp, (enzymeStep_root .distAppPlus).comp_right T⟩
    have h2 : ForwardReduces (comp T F2) (tensor fanOutNode (tensor A A)) :=
      (hA.tensor_right fanOutNode).congr_left
        ((tensor_comp idWire fanOutNode A fanOutNode).symm.trans
          (tensor_congr (comp_id_left fanOutNode) (.refl (comp A fanOutNode))))
    have hti : MolIso (comp (tensor (idMol (α := α) 2) (tensor A A)) swapMiddleFour)
        (tensor T T) := by
      refine (comp_congr (tensor_congr molIso_idMol_two_tensor (.refl _)) (.refl _)).trans ?_
      have hc := comp_permMol_right (tensor (tensor (idWire (α := α)) idWire) (tensor A A))
        (swapMiddleEquiv 1 1 1 1)
      have hr : (.refl (Fin (1 + 1 + (0 + 0))) : Fin 2 ≃ Fin 2) = swapMiddleEquiv 1 1 0 0 := by
        ext x; fin_cases x <;> rfl
      rw [hr] at hc
      exact hc.trans (tensor_four_interchange idWire idWire A A)
    have hfa : MolIso (tensor (fanOutNode (α := α)) (tensor A A))
        (comp fanOutNode (tensor (idMol 2) (tensor A A))) :=
      (tensor_congr (comp_id_right fanOutNode).symm (comp_id_left (tensor A A)).symm).trans
        ((tensor_comp fanOutNode (idMol 2) emptyMol (tensor A A)).trans
          (comp_congr (tensor_emptyMol_right fanOutNode) (.refl _)))
    exact .congr_left (comp_assoc T appNode fanOutNode) (.step h1
      (((h2.comp_left (comp swapMiddleFour App2)).congr_left (comp_assoc T F2 _).symm).congr_right
        ((comp_assoc (tensor fanOutNode (tensor A A)) swapMiddleFour App2).symm.trans
          ((comp_congr ((comp_congr hfa (.refl swapMiddleFour)).trans
            ((comp_assoc fanOutNode _ swapMiddleFour).trans (comp_congr (.refl _) hti)))
            (.refl App2)).trans ((comp_assoc fanOutNode (tensor T T) App2).trans
              (comp_congr (.refl fanOutNode) (tensor_comp T appNode T appNode).symm))))))
  have hL : IsPropagator L := by
    let T2 : Mol α 2 2 := tensor inner inner; let Abs2 : Mol α 2 4 := tensor absNode absNode
    let SwF : Mol α 2 1 := comp swapMol fanInNode; let Mid : Mol α 4 3 := tensor (idMol 2) SwF
    let TiiA : Mol α 3 2 := tensor T2 A'
    have h1 : MolIso (comp (tensor inner A') (fanOutNode (α := α)))
        (tensor (comp inner fanOutNode) A') :=
      (comp_congr (.refl _) (tensor_emptyMol_right fanOutNode).symm).trans
        ((tensor_comp inner fanOutNode A' emptyMol).symm.trans
          (tensor_congr (.refl _) (comp_id_right A')))
    have h2 : MolIso (tensor (comp (fanOutNode (α := α)) T2) A')
        (comp (tensor fanOutNode idWire) TiiA) :=
      (tensor_congr (.refl _) (comp_id_left A').symm).trans (tensor_comp fanOutNode T2 idWire A')
    have h3 : ForwardMove (comp absNode (comp (tensor (fanOutNode (α := α)) idWire) TiiA))
        (comp distAbsRHS TiiA) := ⟨.distAbsPlus, Enzyme.isForward_plus .distAbs,
      ((enzymeStep_root Enzyme.distAbsPlus).comp_left TiiA).congr
        (comp_assoc absNode (tensor fanOutNode idWire) TiiA).symm (.refl _)⟩
    have h4 : ForwardReduces (comp Mid TiiA) (tensor T2 (tensor A' A')) :=
      (hA'.comp_swapMol.tensor_right T2).congr_left ((tensor_comp (idMol 2) T2 SwF A').symm.trans
        (tensor_congr (comp_id_left T2) (.refl (comp SwF A'))))
    have hsw : MolIso (comp (swapMiddleFour (α := α)) (tensor T2 (tensor A' A')))
        (tensor (tensor inner A') (tensor inner A')) := by
      have hc := comp_permMol_left (swapMiddleEquiv 1 1 1 1) (tensor T2 (tensor A' A'))
      have hr : (.refl (Fin (2 + (0 + 0))) : Fin 2 ≃ Fin 2) = swapMiddleEquiv 1 1 0 0 := by
        ext x; fin_cases x <;> rfl
      rw [swapMiddleEquiv_symm, hr] at hc
      exact hc.trans (tensor_four_interchange inner inner A' A')
    have h4s : ForwardReduces (comp fanOutNode (comp Abs2 (comp swapMiddleFour (comp Mid TiiA))))
        (comp fanOutNode (tensor L L)) :=
      ((h4.comp_right swapMiddleFour).comp_right Abs2 |>.comp_right fanOutNode).congr_right
        (comp_congr (.refl fanOutNode) ((comp_congr (.refl Abs2) hsw).trans
          (tensor_comp absNode (tensor inner A') absNode (tensor inner A')).symm))
    exact .congr_left (comp_assoc absNode (tensor inner A') fanOutNode)
      ((((hi.tensor_left A').congr_left h1).congr_right h2).comp_right absNode |>.trans (.step h3
        (h4s.congr_left ((comp_assoc fanOutNode (comp Abs2 (comp swapMiddleFour Mid)) TiiA).trans
          (comp_congr (.refl fanOutNode) ((comp_assoc Abs2 (comp swapMiddleFour Mid) TiiA).trans
            (comp_congr (.refl Abs2) (comp_assoc swapMiddleFour Mid TiiA))))))))
  exact hL.comp hR

/-- Wrapping a propagator `inner` in `β`-layers of multipliers and co-multipliers yields a
propagator (`zip_split_1.jpg`–`zip_split_4.jpg`). -/
theorem betaZipperWith_isPropagator {α : Type u} {inner : Mol α 1 1} (hi : IsPropagator inner)
    {xs : List (Mol α 0 1 × Mol α 1 0)} (hxs : ∀ p ∈ xs, IsMultiplier p.1 ∧ IsCoMultiplier p.2) :
    IsPropagator (betaZipperWith inner xs) := by
  induction xs generalizing inner with
  | nil => exact hi
  | cons p xs ih =>
    have hp := hxs p (by simp)
    exact ih (zipBetaLayer_isPropagator hp.1 hp.2 hi) (fun q hq ↦ hxs q (by simp [hq]))

/-- A `β`-zipper spine of multipliers and co-multipliers is a propagator (`zip_split_1.jpg`–
`zip_split_4.jpg`). -/
theorem betaZipperSpine_isPropagator {α : Type u} {xs : List (Mol α 0 1 × Mol α 1 0)}
    (hxs : ∀ p ∈ xs, IsMultiplier p.1 ∧ IsCoMultiplier p.2) : IsPropagator (betaZipperSpine xs) :=
  betaZipperWith_isPropagator idWire_isPropagator hxs

/-- A `β`-zipper head `comp E (betaZipperSpine xs)` whose `E` and `Aᵢ` are multipliers and whose
`Aᵢ'` are co-multipliers is itself a multiplier (`zip_split_4.jpg`). -/
theorem betaZipper_isMultiplier {α : Type u} {E : Mol α 0 1} (hE : IsMultiplier E)
    {xs : List (Mol α 0 1 × Mol α 1 0)} (hxs : ∀ p ∈ xs, IsMultiplier p.1 ∧ IsCoMultiplier p.2) :
    IsMultiplier (comp E (betaZipperSpine xs)) :=
  hE.comp_propagator (betaZipperSpine_isPropagator hxs)

end ZipperMultipliers

end

end Papers.arxiv_1309_6914
