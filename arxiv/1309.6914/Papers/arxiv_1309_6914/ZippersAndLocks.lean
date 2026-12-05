module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.ZipperRedex

import Mathlib.Tactic.FinCases

/-!
# Sequential Zippers and Enzyme Locks of the Chemical Concrete Machine

Formalizes sequential lists (`β`-zippers, `φ`-zippers, mixed zippers) and enzyme locks (`phiLock`,
`betaLock`, `lockedBetaZipper`, `lockedArrow`) from Section 3 (`concrete_machine.tex:458-519`,
`zip_list_1.jpg`, `zip_list_101.jpg`, `zip_list_3.jpg`, `zip_list_301.jpg`, `zip_list_4.jpg`,
`zip_list_401.jpg`) of Marius Buliga, *Chemical concrete machine* (`arXiv:1309.6914v1`), under
standard Lean axioms:

1. **Sequential zippers and reaction-site uniqueness**: `zipBetaLayer`, `zipPhiLayer`, `betaZipper`,
   `phiZipper`, `mixedZipper`, sequential single-enzyme unwinding, and `UniqueBetaRedex` /
   `¬ EnzymeStep .betaPlus` obstructions.
2. **Locked `β`-zipper and locked arrow**: `phiLock`, `betaLock`, `lockedBetaZipper`,
   `lockedArrow`, `β⁺`-inertness prior to `φ⁺` unlocking, order-independent dual-enzyme unlocking,
   and single-enzyme impossibility (`lockedArrow_no_betaOnly`, `lockedArrow_no_phiOnly`).

## Source correspondence

- `concrete_machine.tex` (Section 3, lines 458–519,
  `zip_list_1.jpg`–`zip_list_401.jpg`): sequential lists and single/dual enzyme locks
  (`arXiv:1309.6914v1`).
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section BetaRedexAndZippers

private def BetaShielded {α : Type u} (M : Mol α 1 1) : Prop :=
  (∃ q : NodeInPort M.node, M.wire (.inl 0) = .inr q ∧ M.node q.1 ≠ .app) ∧
  (∀ p : NodeOutPort M.node, M.wire (.inr p) = .inl 0 → M.node p.1 ≠ .abs)

/-- Single `β`-zipper layer (`zip_list_1.jpg` top). -/
@[expose] def zipBetaLayer {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) (inner : Mol α 1 1) :
    Mol α 1 1 := comp (comp absNode (tensor inner A')) (comp (tensor idWire A) appNode)

/-- Single `φ`-zipper layer (`zip_list_1.jpg` middle). -/
@[expose] def zipPhiLayer {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) (inner : Mol α 1 1) :
    Mol α 1 1 :=
  comp (comp (tensor A idWire) fanInNode) (comp inner (comp fanOutNode (tensor idWire A')))

/-- Generic layer-folding zipper spine helper around `inner`. -/
@[expose] def layerZipperWith {α : Type u}
    (layer : Mol α 0 1 → Mol α 1 0 → Mol α 1 1 → Mol α 1 1)
    (inner : Mol α 1 1) : List (Mol α 0 1 × Mol α 1 0) → Mol α 1 1
  | [] => inner | p :: xs => layerZipperWith layer (layer p.1 p.2 inner) xs

/-- Recursive spine wrapping `xs` (head at inner end) around `inner` via `zipBetaLayer`. -/
@[expose] def betaZipperWith {α : Type u} (inner : Mol α 1 1)
    (xs : List (Mol α 0 1 × Mol α 1 0)) : Mol α 1 1 :=
  layerZipperWith zipBetaLayer inner xs

/-- Recursive `β`-zipper spine (`zip_list_1.jpg` top), releasing `xs` head to tail. -/
@[expose] def betaZipperSpine {α : Type u} (xs : List (Mol α 0 1 × Mol α 1 0)) : Mol α 1 1 :=
  betaZipperWith idWire xs

/-- Closed `β`-zipper (`zip_list_1.jpg` top) headed by `E` and terminated by `E'`. -/
@[expose] def betaZipper {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E' : Mol α 1 0) : Mol α 0 0 := comp E (comp (betaZipperSpine xs) E')

/-- Recursive `φ`-zipper spine helper wrapping `xs` around `inner`. -/
@[expose] def phiZipperWith {α : Type u} (inner : Mol α 1 1)
    (xs : List (Mol α 0 1 × Mol α 1 0)) : Mol α 1 1 :=
  layerZipperWith zipPhiLayer inner xs

/-- Recursive `φ`-zipper spine (`zip_list_1.jpg` middle), releasing `xs` head to tail. -/
@[expose] def phiZipperSpine {α : Type u} (xs : List (Mol α 0 1 × Mol α 1 0)) : Mol α 1 1 :=
  phiZipperWith idWire xs

/-- Closed `φ`-zipper (`zip_list_1.jpg` middle) headed by `E` and terminated by `E'`. -/
@[expose] def phiZipper {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E' : Mol α 1 0) : Mol α 0 0 := comp E (comp (phiZipperSpine xs) E')

/-- Closed mixed zipper (`zip_list_1.jpg` bottom): innermost `φ`-layer `(D, D')` wrapped by
`β`-layers `xs` between `E` and `E'`. -/
@[expose] def mixedZipper {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (D : Mol α 0 1) (D' : Mol α 1 0) (E' : Mol α 1 0) : Mol α 0 0 :=
  comp E (comp (betaZipperWith (zipPhiLayer D D' idWire) xs) E')

private lemma rightZipBranch_no_abs {α : Type u} {A : Mol α 0 1} (hA : A.IsBetaInert)
    (w : Fin (comp (tensor idWire A) appNode).numNodes) :
    (comp (tensor idWire A) appNode).node w ≠ .abs := by
  obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective w
  · obtain ⟨u₁₁ | u₁₂, rfl⟩ := finSumFinEquiv.surjective u₁
    · exact Fin.elim0 u₁₁
    · exact fun h ↦ (hA u₁₂).1
        (((tensorNode_inl _ _ _).trans (tensorNode_inr idWire A u₁₂)).symm.trans h)
  · rintro he; cases (tensorNode_inr (tensor idWire A) appNode u₂).symm.trans he

private lemma zipBetaLayer_betaShielded {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0)
    (inner : Mol α 1 1) : BetaShielded (zipBetaLayer A A' inner) := by
  let L := comp (absNode (α := α)) (tensor inner A')
  let R := comp (tensor (idWire (α := α)) A) appNode
  let q₀ : NodeInPort L.node := tensorInEquiv absNode (tensor inner A')
    (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩)
  have hL : L.wire (.inl 0) = .inr q₀ := comp_wire_raw absNode (tensor inner A') (.inl 0)
  have hR : R.wire (.inl 0) = .inr (tensorInEquiv (tensor idWire A) appNode
      (.inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩)) :=
    (comp_wire_raw (tensor idWire A) appNode (.inl 0)).trans rfl
  refine ⟨⟨tensorInEquiv L R (.inl q₀),
    (comp_wire_raw L R (.inl 0)).trans (by rw [hL]; rfl), ?_⟩, ?_⟩
  · change tensorNode L R (finSumFinEquiv (.inl q₀.1)) ≠ .app; rw [tensorNode_inl]
    change tensorNode absNode (tensor inner A') (finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)) ≠ .app
    rw [tensorNode_inl]; rintro ⟨⟩
  · intro p hp; obtain ⟨pL | pR, rfl⟩ := (tensorOutEquiv L R).surjective p
    · have hraw := comp_wire_raw L R (.inr pL)
      cases hLw : L.wire (.inr pL) with
      | inr _ => rw [hLw] at hraw; cases hraw.symm.trans hp
      | inl l =>
        obtain rfl := Fin.eq_zero l; rw [hLw, Sum.elim_inl, hR] at hraw; cases hraw.symm.trans hp
    · cases hRw : R.wire (.inr pR) with
      | inr _ => cases (comp_wire_inr_inr_eq L R pR hRw).symm.trans hp
      | inl _ =>
        obtain ⟨p₁ | p₂, rfl⟩ := (tensorOutEquiv (tensor idWire A) appNode).surjective pR
        · obtain ⟨p₁₁ | p₁₂, rfl⟩ := (tensorOutEquiv idWire A).surjective p₁
          · exact Fin.elim0 p₁₁.1
          · have hraw := comp_wire_raw (tensor idWire A) appNode
              (.inr (tensorOutEquiv _ _ (.inr p₁₂)))
            cases hA : A.wire (.inr p₁₂) with
            | inr _ => rw [tensor_wire_inr_inr, hA] at hraw; cases hraw.symm.trans hRw
            | inl o =>
              obtain rfl := Fin.eq_zero o; rw [tensor_wire_inr_inr, hA, Sum.elim_inl] at hraw
              have h2 : (appNode (α := α)).wire (.inl (finSumFinEquiv (m := 1) (n := 1) (.inr 0))) =
                .inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩ := rfl
              rw [h2] at hraw; cases hraw.symm.trans hRw
        · exact fun he ↦ by cases ((tensorNode_inr L R _).trans
            (tensorNode_inr (tensor idWire A) appNode p₂.1)).symm.trans he

private lemma zipPhiLayer_isBetaInert {α : Type u} {A : Mol α 0 1} {A' : Mol α 1 0}
    {inner : Mol α 1 1} (hA : A.IsBetaInert) (hA' : A'.IsBetaInert) (hi : inner.IsBetaInert) :
    (zipPhiLayer A A' inner).IsBetaInert :=
  comp_isBetaInert (comp_isBetaInert (tensor_isBetaInert hA (isBetaInert_of_zero_nodes rfl))
    fanInNode_isBetaInert) (comp_isBetaInert hi (comp_isBetaInert fanOutNode_isBetaInert
    (tensor_isBetaInert (isBetaInert_of_zero_nodes rfl) hA')))

private lemma zipPhiLayer_betaShielded {α : Type u} {A : Mol α 0 1} {A' : Mol α 1 0}
    {inner : Mol α 1 1} (hA : A.IsBetaInert) (hA' : A'.IsBetaInert) (hi : inner.IsBetaInert) :
    BetaShielded (zipPhiLayer A A' inner) := by
  let L := comp (tensor A (idWire (α := α))) fanInNode
  let R := comp inner (comp fanOutNode (tensor idWire A'))
  let q₀ : NodeInPort L.node := tensorInEquiv (tensor A (idWire (α := α))) fanInNode
    (.inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩)
  have hL : L.wire (.inl 0) = .inr q₀ := by
    have h0 : (tensor A (idWire (α := α))).wire (.inl 0) = .inl (finSumFinEquiv (.inr 0)) :=
      (tensor_wire_inl_inr A idWire 0).trans rfl
    exact (comp_wire_raw (tensor A idWire) fanInNode (.inl 0)).trans (by rw [h0]; rfl)
  refine ⟨⟨tensorInEquiv L R (.inl q₀), (comp_wire_raw L R (.inl 0)).trans (by rw [hL]; rfl), ?_⟩,
    fun p _ ↦ (zipPhiLayer_isBetaInert hA hA' hi p.1).1⟩
  change tensorNode L R (finSumFinEquiv (.inl q₀.1)) ≠ .app; rw [tensorNode_inl]
  exact ((comp_isBetaInert (tensor_isBetaInert hA (isBetaInert_of_zero_nodes rfl))
    fanInNode_isBetaInert) _).2

private lemma isBetaRedexAt_zipBetaLayer_of_shielded {α : Type u}
    {A : Mol α 0 1} {A' : Mol α 1 0} {inner : Mol α 1 1}
    (hA : A.IsBetaInert) (hA' : A'.IsBetaInert) (hsh : BetaShielded inner)
    {u v : Fin (zipBetaLayer A A' inner).numNodes}
    (huv : IsBetaRedexAt (zipBetaLayer A A' inner) u v) :
    ∃ uI vI, u = finSumFinEquiv (.inl (finSumFinEquiv (.inr (finSumFinEquiv (.inl uI))))) ∧
      v = finSumFinEquiv (.inl (finSumFinEquiv (.inr (finSumFinEquiv (.inl vI))))) ∧
      IsBetaRedexAt inner uI vI := by
  rcases hsh.1 with ⟨qI, hqI, hna⟩
  have hAbs : (absNode (α := α)).wire
      (.inr ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩) = .inl 0 := rfl
  have hIn : (tensor inner A').wire (.inl 0) = .inr (tensorInEquiv inner A' (.inl qI)) :=
    (tensor_wire_inl_inl inner A' 0).trans (by rw [hqI])
  rcases isBetaRedexAt_comp_elim huv with
    ⟨uL, vL, rfl, rfl, hL⟩ | ⟨uR, _, rfl, rfl, huR, _⟩ | ⟨uL, _, huL, _, l, rfl, rfl, hwL, _⟩
  · rcases isBetaRedexAt_comp_elim hL with
      ⟨_, _, _, _, _, hv₁, _⟩ | ⟨_, _, rfl, rfl, h2⟩ | ⟨u₁, v₂, _, hv₂, l, rfl, rfl, hw₁, hw₂⟩
    · cases hv₁
    · rcases isBetaRedexAt_tensor_inl_elim hA' h2 with ⟨uI, vI, rfl, rfl, hI⟩
      exact ⟨uI, vI, rfl, rfl, hI⟩
    · exfalso; obtain rfl := Fin.eq_zero u₁
      have hw₁' := (congrArg (absNode (α := α)).wire
        (congrArg Sum.inr (sigma_fin_ext rfl rfl))).trans hw₁
      obtain rfl : l = 0 := Sum.inl.inj (hw₁'.symm.trans hAbs)
      obtain ⟨vI | vA', rfl⟩ := finSumFinEquiv.surjective v₂
      · rw [hIn] at hw₂
        exact hna ((Sum.inl.inj (finSumFinEquiv.injective
          (congrArg Sigma.fst (Sum.inr.inj hw₂)))) ▸ ((tensorNode_inl inner A' vI).symm.trans hv₂))
      · exact (hA' vA').2 ((tensorNode_inr inner A' vA').symm.trans hv₂)
  · exact absurd huR (rightZipBranch_no_abs hA uR)
  · exfalso; obtain rfl := Fin.eq_zero l; obtain ⟨u₁ | u₂, rfl⟩ := finSumFinEquiv.surjective uL
    · obtain rfl := Fin.eq_zero u₁
      let p0 : NodeOutPort (absNode (α := α)).node :=
        ⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_two⟩⟩
      have h0 := (congrArg (fun x ↦ (comp (absNode (α := α)) (tensor inner A')).wire (.inr x))
        (sigma_fin_ext rfl rfl : ⟨finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩), _⟩ =
          tensorOutEquiv absNode (tensor inner A') (.inl p0))).symm.trans hwL
      have h1 := (comp_wire_raw absNode (tensor inner A') (.inr p0)).symm.trans h0
      rw [hAbs, Sum.elim_inl, hIn] at h1; cases h1
    · obtain ⟨uI | uA', rfl⟩ := finSumFinEquiv.surjective u₂
      · have huI : inner.node uI = .abs :=
          ((tensorNode_inr _ _ _).trans (tensorNode_inl inner A' uI)).symm.trans huL
        cases hi : inner.wire (.inr ⟨uI, ⟨0, by simp [huI]⟩⟩) with
        | inl o => obtain rfl := Fin.eq_zero o; exact hsh.2 _ hi huI
        | inr q =>
          let pI : NodeOutPort inner.node := ⟨uI, ⟨0, by simp [huI]⟩⟩
          have h0 := (congrArg (fun x ↦ (comp (absNode (α := α)) (tensor inner A')).wire (.inr x))
            (sigma_fin_ext rfl rfl : ⟨finSumFinEquiv (.inr (finSumFinEquiv (.inl uI))), _⟩ =
              tensorOutEquiv absNode (tensor inner A')
                (.inr (tensorOutEquiv inner A' (.inl pI))))).symm.trans hwL
          have hwt : (tensor inner A').wire (.inr (tensorOutEquiv inner A' (.inl pI))) =
              .inr (tensorInEquiv inner A' (.inl q)) :=
            (tensor_wire_inr_inl inner A' _).trans (by rw [hi])
          cases (comp_wire_inr_inr_eq absNode (tensor inner A') _ hwt).symm.trans h0
      · exact (hA' uA').1
          (((tensorNode_inr _ _ _).trans (tensorNode_inr inner A' uA')).symm.trans huL)

private lemma zipBetaLayer_idWire_iso {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) :
    MolIso (zipBetaLayer A A' idWire)
      (comp (tensor idWire A) (comp betaLHS (tensor idWire A'))) := by
  have hAI : MolIso (tensor A (idWire (α := α)))
      (relabelMol (.refl (Fin 1)) (finAddCommEquiv 1 1) (tensor idWire A)) := by
    have h1 := tensor_comm (idWire (α := α)) A
    rw [show finAddCommEquiv 1 0 = .refl (Fin 1) by ext x; fin_cases x; rfl] at h1
    exact h1.symm
  have hIAI : MolIso (tensor (tensor (idWire (α := α)) A) idWire)
      (relabelMol (.refl (Fin 2)) (relabelRight 1 (finAddCommEquiv 1 1))
        (tensor idWire (tensor idWire A))) := by
    have ht : tensor (idWire (α := α)) (relabelMol (.refl (Fin 1)) (finAddCommEquiv 1 1)
          (tensor idWire A)) = relabelMol (.refl (Fin 2)) (relabelRight 1 (finAddCommEquiv 1 1))
            (tensor idWire (tensor idWire A)) := by
      conv_lhs => rw [← relabelMol_refl_eq (idWire (α := α))]
      rw [tensor_relabelMol_eq, show finSumCongr (.refl (Fin 1)) (.refl (Fin 1)) = .refl (Fin 2)
        by ext x; fin_cases x <;> rfl, relabelMol_refl_eq]
      rfl
    exact (molIso_tensor_assoc (idWire (α := α)) A idWire rfl rfl).trans
      (by
        have htr := tensor_congr (MolIso.refl (idWire (α := α))) hAI
        rw [ht] at htr
        exact htr)
  have hL : MolIso (comp absNode (tensor (tensor (idWire (α := α)) A) idWire))
      (comp (tensor idWire A) (relabelMol (.refl (Fin 2))
        (relabelRight 1 (finAddCommEquiv 1 1)) (tensor absNode idWire))) := by
    have hA : MolIso (comp (tensor (idWire (α := α)) A) (tensor absNode idWire))
        (tensor absNode A) :=
      (tensor_comp idWire absNode A idWire).symm.trans
        (tensor_congr (comp_id_left _) (comp_id_right _))
    have hA2 : MolIso (comp (absNode (α := α)) (tensor idWire (tensor idWire A)))
        (tensor absNode A) :=
      (comp_congr (.refl absNode) ((molIso_tensor_assoc idWire idWire A rfl rfl).symm.trans
        (tensor_congr molIso_idMol_two_tensor.symm (.refl A)))).trans
        ((comp_congr (tensor_emptyMol_right absNode).symm (.refl _)).trans
          ((tensor_comp absNode (idMol 2) emptyMol A).symm.trans
            (tensor_congr (comp_id_right _) (comp_id_left _))))
    exact ((comp_congr (.refl absNode) hIAI).trans (comp_relabel_right absNode _ _)).trans
      ((relabelMol_congr _ _ (hA2.trans hA.symm)).trans
        (comp_relabel_right (tensor idWire A) _ (tensor absNode idWire)).symm)
  have hR : MolIso (comp (tensor appNode (idWire (α := α))) (tensor idWire A'))
      (tensor appNode A') :=
    (tensor_comp appNode idWire idWire A').symm.trans
      (tensor_congr (comp_id_right _) (comp_id_left _))
  have hMid : MolIso (comp (tensor (idWire (α := α)) A') (comp (tensor idWire A) appNode))
      (comp (tensor (tensor idWire A) idWire) (tensor appNode A')) :=
    ((comp_congr (.refl _) (tensor_emptyMol_right _).symm).trans
      ((tensor_comp idWire (comp (tensor idWire A) appNode) A' emptyMol).symm.trans
        (tensor_congr (comp_id_left _) (comp_id_right A')))).trans
      ((tensor_comp (tensor idWire A) appNode idWire A').symm.trans
        (tensor_congr (.refl _) (comp_id_left A'))).symm
  exact (comp_assoc absNode (tensor idWire A') _).trans ((comp_congr (.refl _) hMid).trans
    ((comp_assoc absNode _ _).symm.trans ((comp_congr hL hR.symm).trans
      ((comp_assoc (tensor idWire A) _ _).trans (comp_congr (.refl _)
        (comp_assoc _ (tensor appNode idWire) (tensor idWire A')).symm)))))

private lemma betaZipperWith_map_redex {α : Type u} {inner : Mol α 1 1} (hsh : BetaShielded inner)
    {xs : List (Mol α 0 1 × Mol α 1 0)} (hxs : ∀ q ∈ xs, q.1.IsBetaInert ∧ q.2.IsBetaInert) :
    ∃ f : Fin inner.numNodes → Fin (betaZipperWith inner xs).numNodes,
      (∀ u v, IsBetaRedexAt inner u v → IsBetaRedexAt (betaZipperWith inner xs) (f u) (f v)) ∧
      (∀ u v, IsBetaRedexAt (betaZipperWith inner xs) u v →
        ∃ uI vI, u = f uI ∧ v = f vI ∧ IsBetaRedexAt inner uI vI) := by
  induction xs generalizing inner with
  | nil => exact ⟨id, fun _ _ h ↦ h, fun u v h ↦ ⟨u, v, rfl, rfl, h⟩⟩
  | cons p xs ih =>
    have hp := hxs p (by simp)
    rcases ih (zipBetaLayer_betaShielded p.1 p.2 inner) (fun q hq ↦ hxs q (by simp [hq])) with
      ⟨f, hf₁, hf₂⟩
    refine ⟨f ∘ fun w ↦ finSumFinEquiv (.inl (finSumFinEquiv (.inr (finSumFinEquiv (.inl w))))),
      fun u v h ↦ hf₁ _ _ (isBetaRedexAt_comp_inl _ _ (isBetaRedexAt_comp_inr _ _
        (isBetaRedexAt_tensor_inl _ _ h))), fun u v huv ↦ ?_⟩
    rcases hf₂ u v huv with ⟨uL, vL, rfl, rfl, hL⟩
    rcases isBetaRedexAt_zipBetaLayer_of_shielded hp.1 hp.2 hsh hL with ⟨uI, vI, rfl, rfl, hI⟩
    exact ⟨uI, vI, rfl, rfl, hI⟩

/-- A nonempty `β`-zipper spine of `β`-inert elements has a unique `(abs, app)` reaction site. -/
theorem betaZipperSpine_uniqueBetaRedex {α : Type u} {p : Mol α 0 1 × Mol α 1 0}
    {xs : List (Mol α 0 1 × Mol α 1 0)} (hp : p.1.IsBetaInert ∧ p.2.IsBetaInert)
    (hxs : ∀ q ∈ xs, q.1.IsBetaInert ∧ q.2.IsBetaInert) :
    UniqueBetaRedex (betaZipperSpine (p :: xs)) := by
  have h1 : UniqueBetaRedex (zipBetaLayer p.1 p.2 idWire) :=
    (uniqueBetaRedex_comp_inert_ends (tensor_isBetaInert (isBetaInert_of_zero_nodes rfl) hp.1)
      (tensor_isBetaInert (isBetaInert_of_zero_nodes rfl) hp.2) uniqueBetaRedex_betaLHS).of_molIso
      (zipBetaLayer_idWire_iso p.1 p.2).symm
  rcases h1 with ⟨⟨u₀, v₀⟩, hred₀, huniq⟩
  rcases betaZipperWith_map_redex (zipBetaLayer_betaShielded p.1 p.2 idWire) hxs with ⟨f, hf₁, hf₂⟩
  refine ⟨(f u₀, f v₀), hf₁ u₀ v₀ hred₀, fun ⟨u, v⟩ huv ↦ ?_⟩
  rcases hf₂ u v huv with ⟨uI, vI, rfl, rfl, hI⟩; have he := huniq (uI, vI) hI
  exact Prod.ext (congrArg f (congrArg Prod.fst he)) (congrArg f (congrArg Prod.snd he))

/-- A nonempty `β`-zipper `betaZipper E (p :: xs) E'` of `β`-inert elements has a unique
`(abs.out 0 → app.in 0)` reaction site (`zip_list_101.jpg`). -/
theorem betaZipper_uniqueBetaRedex {α : Type u} {E : Mol α 0 1} {p : Mol α 0 1 × Mol α 1 0}
    {xs : List (Mol α 0 1 × Mol α 1 0)} {E' : Mol α 1 0} (hE : E.IsBetaInert)
    (hE' : E'.IsBetaInert) (hp : p.1.IsBetaInert ∧ p.2.IsBetaInert)
    (hxs : ∀ q ∈ xs, q.1.IsBetaInert ∧ q.2.IsBetaInert) :
    UniqueBetaRedex (betaZipper E (p :: xs) E') :=
  uniqueBetaRedex_comp_inert_ends hE hE' (betaZipperSpine_uniqueBetaRedex hp hxs)

/-- An empty `β`-zipper `betaZipper E [] E'` of `β`-inert elements has no `β⁺` redex. -/
theorem betaZipper_nil_no_betaStep {α : Type u} {E : Mol α 0 1} {E' : Mol α 1 0}
    (hE : E.IsBetaInert) (hE' : E'.IsBetaInert) (M' : Mol α 0 0) :
    ¬ EnzymeStep Enzyme.betaPlus (betaZipper E [] E') M' :=
  no_enzymeStep_betaPlus_of_not_hasBetaRedex (not_hasBetaRedex_of_isBetaInert
    (comp_isBetaInert hE (comp_isBetaInert (isBetaInert_of_zero_nodes (by rfl :
      (betaZipperSpine (α := α) []).numNodes = 0)) hE'))) M'

/-- Any `φ`-zipper of `β`-inert elements is `β`-inert (`zip_list_1.jpg` middle). -/
theorem phiZipper_isBetaInert {α : Type u} {E : Mol α 0 1} {xs : List (Mol α 0 1 × Mol α 1 0)}
    {E' : Mol α 1 0} (hE : E.IsBetaInert) (hE' : E'.IsBetaInert)
    (hxs : ∀ q ∈ xs, q.1.IsBetaInert ∧ q.2.IsBetaInert) : (phiZipper E xs E').IsBetaInert := by
  have haux : ∀ (inner : Mol α 1 1) (ys : List (Mol α 0 1 × Mol α 1 0)), inner.IsBetaInert →
      (∀ q ∈ ys, q.1.IsBetaInert ∧ q.2.IsBetaInert) → (phiZipperWith inner ys).IsBetaInert := by
    intro inner ys hi hys; induction ys generalizing inner with
    | nil => exact hi
    | cons q ys ih =>
      have hq := hys q (by simp)
      exact ih _ (zipPhiLayer_isBetaInert hq.1 hq.2 hi) (fun r hr ↦ hys r (by simp [hr]))
  exact comp_isBetaInert hE
    (comp_isBetaInert (haux idWire xs (isBetaInert_of_zero_nodes rfl) hxs) hE')

/-- A `φ`-zipper of `β`-inert elements admits no `β⁺` step (`zip_list_1.jpg` middle). -/
theorem phiZipper_no_betaStep {α : Type u} {E : Mol α 0 1} {xs : List (Mol α 0 1 × Mol α 1 0)}
    {E' : Mol α 1 0} (hE : E.IsBetaInert) (hE' : E'.IsBetaInert)
    (hxs : ∀ q ∈ xs, q.1.IsBetaInert ∧ q.2.IsBetaInert) (M' : Mol α 0 0) :
    ¬ EnzymeStep Enzyme.betaPlus (phiZipper E xs E') M' :=
  no_enzymeStep_betaPlus_of_not_hasBetaRedex
    (not_hasBetaRedex_of_isBetaInert (phiZipper_isBetaInert hE hE' hxs)) M'

private lemma betaZipperWith_no_betaStep {α : Type u} {E : Mol α 0 1} {E' : Mol α 1 0}
    {inner : Mol α 1 1} {xs : List (Mol α 0 1 × Mol α 1 0)} (hE : E.IsBetaInert)
    (hE' : E'.IsBetaInert) (hsh : BetaShielded inner) (hi : inner.IsBetaInert)
    (hxs : ∀ q ∈ xs, q.1.IsBetaInert ∧ q.2.IsBetaInert) (M' : Mol α 0 0) :
    ¬ EnzymeStep Enzyme.betaPlus (comp E (comp (betaZipperWith inner xs) E')) M' := by
  refine no_enzymeStep_betaPlus_of_not_hasBetaRedex (not_hasBetaRedex_comp_inert_ends hE hE' ?_) M'
  rintro ⟨u, v, hu, hv, hw⟩; obtain ⟨_, _, hf₂⟩ := betaZipperWith_map_redex hsh hxs
  rcases hf₂ u v ⟨hu, hv, hw⟩ with ⟨uI, vI, _, _, huI, hvI, hwI⟩
  exact not_hasBetaRedex_of_isBetaInert hi ⟨uI, vI, huI, hvI, hwI⟩

/-- A mixed zipper of `β`-inert elements admits no `β⁺` step before its innermost `φ`-layer
fires (`zip_list_1.jpg` bottom). -/
theorem mixedZipper_no_betaStep {α : Type u} {E : Mol α 0 1} {xs : List (Mol α 0 1 × Mol α 1 0)}
    {D : Mol α 0 1} {D' E' : Mol α 1 0} (hE : E.IsBetaInert) (hE' : E'.IsBetaInert)
    (hD : D.IsBetaInert) (hD' : D'.IsBetaInert)
    (hxs : ∀ q ∈ xs, q.1.IsBetaInert ∧ q.2.IsBetaInert) (M' : Mol α 0 0) :
    ¬ EnzymeStep Enzyme.betaPlus (mixedZipper E xs D D' E') M' :=
  betaZipperWith_no_betaStep hE hE'
    (zipPhiLayer_betaShielded hD hD' (isBetaInert_of_zero_nodes rfl))
    (zipPhiLayer_isBetaInert hD hD' (isBetaInert_of_zero_nodes rfl)) hxs M'

private lemma zipBetaLayer_idWire_betaStep {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) :
    EnzymeStep Enzyme.betaPlus (zipBetaLayer A A' idWire) (tensor idWire (comp A A')) :=
  (((enzymeStep_root Enzyme.betaPlus).comp_left (tensor idWire A')).comp_right
    (tensor idWire A)).congr (zipBetaLayer_idWire_iso A A') ((comp_congr (.refl _)
      (comp_id_left _)).trans ((tensor_comp idWire idWire A A').symm.trans
        (tensor_congr (comp_id_left idWire) (.refl _))))

private lemma zipPhiLayer_idWire_phiStep {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) :
    EnzymeStep Enzyme.phiPlus (zipPhiLayer A A' idWire) (tensor idWire (comp A A')) :=
  (((enzymeStep_root Enzyme.phiPlus).comp_left (tensor idWire A')).comp_right
    (tensor A idWire)).congr ((comp_congr (.refl _) (comp_id_left _)).trans
      ((comp_assoc (tensor A idWire) fanInNode _).trans (comp_congr (.refl _)
        (comp_assoc fanInNode fanOutNode (tensor idWire A')).symm)))
    ((comp_assoc (tensor A idWire) swapMol (tensor idWire A')).symm.trans
      ((comp_congr (comp_tensorA_swap A) (.refl _)).trans
        ((tensor_comp idWire idWire A A').symm.trans
          (tensor_congr (comp_id_left idWire) (.refl _)))))

private lemma layerZipperWith_step {α : Type u}
    (layer : Mol α 0 1 → Mol α 1 0 → Mol α 1 1 → Mol α 1 1)
    (hcongr : ∀ A A' {a b : Mol α 1 1}, MolIso a b → MolIso (layer A A' a) (layer A A' b))
    (hgarb : ∀ A A' (inner : Mol α 1 1) (G : Mol α 0 0),
      MolIso (layer A A' (tensor inner G)) (tensor (layer A A' inner) G))
    {e : Enzyme}
    (hstep : ∀ A A' {a b : Mol α 1 1},
      EnzymeStep e a b → EnzymeStep e (layer A A' a) (layer A A' b))
    {i₁ : Mol α 1 1} {G : Mol α 0 0} (h : EnzymeStep e i₁ (tensor idWire G))
    (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0)) (E' : Mol α 1 0) :
    EnzymeStep e (comp E (comp (layerZipperWith layer i₁ xs) E'))
      (tensor (comp E (comp (layerZipperWith layer idWire xs) E')) G) := by
  have hc : ∀ (ys : List (Mol α 0 1 × Mol α 1 0)) {a b : Mol α 1 1}, MolIso a b →
      MolIso (layerZipperWith layer a ys) (layerZipperWith layer b ys) := fun ys ↦ by
    induction ys with
    | nil => exact fun hab ↦ hab
    | cons _ _ ih => exact fun hab ↦ ih (hcongr _ _ hab)
  have hg : ∀ (ys : List (Mol α 0 1 × Mol α 1 0)) (inner : Mol α 1 1),
      MolIso (layerZipperWith layer (tensor inner G) ys)
        (tensor (layerZipperWith layer inner ys) G) := fun ys ↦ by
    induction ys with
    | nil => exact fun _ ↦ .refl _
    | cons p _ ih => exact fun inner ↦ (hc _ (hgarb p.1 p.2 inner G)).trans (ih _)
  have hs : ∀ (ys : List (Mol α 0 1 × Mol α 1 0)) {a b : Mol α 1 1},
      EnzymeStep e a b → EnzymeStep e (layerZipperWith layer a ys) (layerZipperWith layer b ys) :=
    fun ys ↦ by
      induction ys with
      | nil => exact fun hab ↦ hab
      | cons p _ ih => exact fun hab ↦ ih (hstep p.1 p.2 hab)
  exact ((hs xs h).comp_left E').comp_right E |>.congr (.refl _)
    ((comp_congr (.refl E) (comp_congr (hg xs idWire) (.refl E'))).trans
      (comp_ends_garb E (layerZipperWith layer idWire xs) E' G))

private lemma zipBetaLayer_garb {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) (i : Mol α 1 1)
    (G : Mol α 0 0) : MolIso (zipBetaLayer A A' (tensor i G)) (tensor (zipBetaLayer A A' i) G) :=
  (comp_congr (comp_congr (.refl _) (tensor_garb_swap_right i G A')) (.refl _)).trans
    ((comp_congr (comp_garb_right absNode _ G) (.refl _)).trans (comp_garb_left _ G _))

private lemma zipPhiLayer_garb {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) (i : Mol α 1 1)
    (G : Mol α 0 0) : MolIso (zipPhiLayer A A' (tensor i G)) (tensor (zipPhiLayer A A' i) G) :=
  (comp_congr (.refl _) (comp_garb_left i G _)).trans
    (comp_garb_right (comp (tensor A idWire) fanInNode) _ G)

/-- One `β⁺` step pops the head `(A, A')` of a `β`-zipper as `comp A A'` (`zip_list_101.jpg`). -/
theorem betaZipper_step {α : Type u} (E : Mol α 0 1) (A : Mol α 0 1) (A' : Mol α 1 0)
    (xs : List (Mol α 0 1 × Mol α 1 0)) (E' : Mol α 1 0) :
    EnzymeStep Enzyme.betaPlus (betaZipper E ((A, A') :: xs) E')
      (tensor (betaZipper E xs E') (comp A A')) :=
  layerZipperWith_step zipBetaLayer (fun _ _ _ _ h ↦ comp_congr (comp_congr (.refl _)
    (tensor_congr h (.refl _))) (.refl _)) zipBetaLayer_garb
    (fun _ _ _ _ h ↦ ((h.tensor_left _).comp_right absNode).comp_left _)
    (zipBetaLayer_idWire_betaStep A A') E xs E'

/-- A `β`-zipper reduces sequentially under `β⁺` to `comp E E'` and the ordered list of released
`comp p.1 p.2` molecules (`zip_list_101.jpg`). -/
theorem betaZipper_reduces {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E' : Mol α 1 0) : EnzymeReduces Enzyme.betaPlus (betaZipper E xs E')
      (tensor (comp E E') (molTensorList (xs.map fun p ↦ comp p.1 p.2))) :=
  chain_ends_reduces betaZipper (fun E p xs E' ↦ betaZipper_step E p.1 p.2 xs E')
    (fun E E' ↦ chain_nil_iso E E') E xs E'

/-- Lifts `betaZipper_reduces` to `ForwardReduces`. -/
theorem betaZipper_forwardReduces {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E' : Mol α 1 0) : ForwardReduces (betaZipper E xs E')
      (tensor (comp E E') (molTensorList (xs.map fun p ↦ comp p.1 p.2))) :=
  (betaZipper_reduces E xs E').toForwardReduces (Enzyme.isForward_plus .beta)

/-- One `φ⁺` step pops the head `(A, A')` of a `φ`-zipper as `comp A A'` (`zip_list_1.jpg`). -/
theorem phiZipper_step {α : Type u} (E : Mol α 0 1) (A : Mol α 0 1) (A' : Mol α 1 0)
    (xs : List (Mol α 0 1 × Mol α 1 0)) (E' : Mol α 1 0) :
    EnzymeStep Enzyme.phiPlus (phiZipper E ((A, A') :: xs) E')
      (tensor (phiZipper E xs E') (comp A A')) :=
  layerZipperWith_step zipPhiLayer (fun _ _ _ _ h ↦ comp_congr (.refl _) (comp_congr h (.refl _)))
    zipPhiLayer_garb (fun _ _ _ _ h ↦ (h.comp_left _).comp_right _)
    (zipPhiLayer_idWire_phiStep A A') E xs E'

/-- A `φ`-zipper reduces sequentially under `φ⁺` to `comp E E'` and the ordered list of released
`comp p.1 p.2` molecules (`zip_list_1.jpg` middle). -/
theorem phiZipper_reduces {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E' : Mol α 1 0) : EnzymeReduces Enzyme.phiPlus (phiZipper E xs E')
      (tensor (comp E E') (molTensorList (xs.map fun p ↦ comp p.1 p.2))) :=
  chain_ends_reduces phiZipper (fun E p xs E' ↦ phiZipper_step E p.1 p.2 xs E')
    (fun E E' ↦ chain_nil_iso E E') E xs E'

/-- Lifts `phiZipper_reduces` to `ForwardReduces`. -/
theorem phiZipper_forwardReduces {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E' : Mol α 1 0) : ForwardReduces (phiZipper E xs E')
      (tensor (comp E E') (molTensorList (xs.map fun p ↦ comp p.1 p.2))) :=
  (phiZipper_reduces E xs E').toForwardReduces (Enzyme.isForward_plus .phi)

/-- One `φ⁺` step unlocks the innermost layer `(D, D')` of a mixed zipper (`zip_list_1.jpg`). -/
theorem mixedZipper_phi_unlock {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (D : Mol α 0 1) (D' E' : Mol α 1 0) : EnzymeStep Enzyme.phiPlus (mixedZipper E xs D D' E')
      (tensor (betaZipper E xs E') (comp D D')) :=
  layerZipperWith_step zipBetaLayer (fun _ _ _ _ h ↦ comp_congr (comp_congr (.refl _)
    (tensor_congr h (.refl _))) (.refl _)) zipBetaLayer_garb
    (fun _ _ _ _ h ↦ ((h.tensor_left _).comp_right absNode).comp_left _)
    (zipPhiLayer_idWire_phiStep D D') E xs E'

/-- A mixed zipper first unlocks via `φ⁺` and then unwinds its `β`-zipper (`zip_list_1.jpg`). -/
theorem mixedZipper_reduces {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (D : Mol α 0 1) (D' E' : Mol α 1 0) : ForwardReduces (mixedZipper E xs D D' E')
      (tensor (comp E E') (molTensorList (((D, D') :: xs).map fun p ↦ comp p.1 p.2))) :=
  ForwardReduces.step ⟨.phiPlus, Enzyme.isForward_plus .phi, mixedZipper_phi_unlock E xs D D' E'⟩
    (((betaZipper_forwardReduces E xs E').tensor_left _).congr_right (tensor_garb_cons ..))

end BetaRedexAndZippers

section Locks

/-- Locked `φ`-gate `1 → 1` (`zip_list_4.jpg`, `zip_list_3.jpg`): `phiLHS` with swapped inputs and
second wire traced back. -/
@[expose] def phiLock {α : Type u} : Mol α 1 1 :=
  trace 1 (relabelMol (Equiv.swap (0 : Fin 2) 1) (.refl (Fin 2)) phiLHS)

/-- Locked `β`-gate `1 → 1` (`zip_list_3.jpg`): `betaLHS` with its second wire traced back. -/
@[expose] def betaLock {α : Type u} : Mol α 1 1 := trace 1 betaLHS

/-- Locked `β`-zipper (`zip_list_4.jpg`): `β`-zipper spine built over `phiLock`. -/
@[expose] def lockedBetaZipper {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E' : Mol α 1 0) : Mol α 0 0 := comp E (comp (betaZipperWith phiLock xs) E')

/-- Locked arrow (`zip_list_3.jpg`): `A ≫ (betaLock ≫ phiLock) ≫ A'`. -/
@[expose] def lockedArrow {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) : Mol α 0 0 :=
  comp A (comp (comp betaLock phiLock) A')

/-- `phiLock` unlocks in one `φ⁺` step to `tensor idWire loopMol` (`zip_list_401.jpg`). -/
theorem phiLock_phiStep {α : Type u} :
    EnzymeStep Enzyme.phiPlus (phiLock (α := α)) (tensor idWire loopMol) := by
  have hswap : relabelMol (Equiv.swap (0 : Fin 2) 1) (.refl (Fin 2)) (swapMol (α := α)) =
      idMol 2 := mol_eq_of_parts rfl
    fun x ↦ by rcases x with i | p <;> [fin_cases i <;> rfl; exact Fin.elim0 p.1]
  have hs := ((enzymeStep_root (α := α) Enzyme.phiPlus).relabel (Equiv.swap (0 : Fin 2) 1)
    (.refl (Fin 2))).trace_wires 1
  rw [show (Enzyme.phiPlus.lhs (α := α)) = phiLHS from rfl,
    show (Enzyme.phiPlus.rhs (α := α)) = swapMol from rfl, hswap] at hs
  exact hs.congr (.refl _) molIso_trace_idMol_two

/-- `betaLock` unlocks in one `β⁺` step to `tensor idWire loopMol` (`zip_list_301.jpg`). -/
theorem betaLock_betaStep {α : Type u} :
    EnzymeStep Enzyme.betaPlus (betaLock (α := α)) (tensor idWire loopMol) :=
  ((enzymeStep_root Enzyme.betaPlus).trace_wires 1).congr (.refl _) molIso_trace_idMol_two

/-- `phiLock` contains only `fanIn` and `fanOut` nodes, hence is `β`-inert. -/
theorem phiLock_isBetaInert {α : Type u} : (phiLock (α := α)).IsBetaInert :=
  comp_isBetaInert fanInNode_isBetaInert fanOutNode_isBetaInert

private lemma phiLock_betaShielded {α : Type u} : BetaShielded (phiLock (α := α)) := by
  let N := relabelMol (Equiv.swap (0 : Fin 2) 1) (.refl (Fin 2)) (phiLHS (α := α))
  let q₀ : NodeInPort N.node :=
    tensorInEquiv fanInNode fanOutNode (.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, Nat.one_lt_two⟩⟩)
  have hw0 : (phiLock (α := α)).wire (.inl 0) = .inr q₀ := by
    change traceEquiv (traceRawWire 1 N) (.inl 0) = .inr q₀
    rw [traceEquiv_apply_eq_iff]; refine .base ?_
    have hphi : (phiLHS (α := α)).wire (.inl 1) = .inr q₀ :=
      (comp_wire_raw fanInNode fanOutNode (.inl 1)).trans rfl
    change tracePortEquiv 1 1 (((Equiv.refl (Fin 2)).sumCongr (.refl _))
      ((phiLHS (α := α)).wire (.inl 1))) = .inl (.inr q₀); rw [hphi]; rfl
  exact ⟨⟨q₀, hw0, (phiLock_isBetaInert q₀.1).2⟩, fun p _ ↦ (phiLock_isBetaInert p.1).1⟩

/-- A locked `β`-zipper of `β`-inert elements admits no `β⁺` step (`zip_list_4.jpg`). -/
theorem lockedBetaZipper_no_betaStep {α : Type u} {E : Mol α 0 1}
    {xs : List (Mol α 0 1 × Mol α 1 0)} {E' : Mol α 1 0} (hE : E.IsBetaInert)
    (hE' : E'.IsBetaInert) (hxs : ∀ q ∈ xs, q.1.IsBetaInert ∧ q.2.IsBetaInert) (M' : Mol α 0 0) :
    ¬ EnzymeStep Enzyme.betaPlus (lockedBetaZipper E xs E') M' :=
  betaZipperWith_no_betaStep hE hE' phiLock_betaShielded phiLock_isBetaInert hxs M'

/-- One `φ⁺` step unlocks a locked `β`-zipper, releasing `loopMol` and `betaZipper E xs E'`. -/
theorem lockedBetaZipper_unlock {α : Type u} (E : Mol α 0 1) (xs : List (Mol α 0 1 × Mol α 1 0))
    (E' : Mol α 1 0) :
    EnzymeStep Enzyme.phiPlus (lockedBetaZipper E xs E') (tensor (betaZipper E xs E') loopMol) :=
  layerZipperWith_step zipBetaLayer (fun _ _ _ _ h ↦ comp_congr (comp_congr (.refl _)
    (tensor_congr h (.refl _))) (.refl _)) zipBetaLayer_garb
    (fun _ _ _ _ h ↦ ((h.tensor_left _).comp_right absNode).comp_left _) phiLock_phiStep E xs E'

/-- A locked `β`-zipper reduces via `φ⁺` unlocking followed by sequential `β⁺` unwinding. -/
theorem lockedBetaZipper_forwardReduces {α : Type u} (E : Mol α 0 1)
    (xs : List (Mol α 0 1 × Mol α 1 0)) (E' : Mol α 1 0) :
    ForwardReduces (lockedBetaZipper E xs E')
      (tensor (comp E E') (molTensorList (loopMol :: xs.map fun p ↦ comp p.1 p.2))) :=
  .step ⟨.phiPlus, Enzyme.isForward_plus .phi, lockedBetaZipper_unlock E xs E'⟩
    (((betaZipper_forwardReduces E xs E').tensor_left _).congr_right (tensor_garb_cons ..))

private lemma lockedArrow_two_steps {α : Type u} {e₁ e₂ : Enzyme} {M₁ M₂ : Mol α 1 1}
    (h₁ : EnzymeStep e₁ M₁ (tensor idWire loopMol))
    (h₂ : EnzymeStep e₂ M₂ (tensor idWire loopMol)) (A : Mol α 0 1) (A' : Mol α 1 0)
    (hm : MolIso (comp betaLock phiLock) (comp M₁ M₂) ∨
      MolIso (comp betaLock phiLock) (comp M₂ M₁)) :
    ∃ M, EnzymeStep e₁ (lockedArrow A A') M ∧
      EnzymeStep e₂ M (tensor (comp A A') (loopsMol 2)) := by
  have hc : EnzymeStep e₁ (comp betaLock phiLock) (tensor M₂ loopMol) := by
    rcases hm with hl | hr
    · exact (h₁.comp_left M₂).congr hl
        ((comp_garb_left idWire loopMol M₂).trans (tensor_congr (comp_id_left M₂) (.refl _)))
    · exact (h₁.comp_right M₂).congr hr
        ((comp_garb_right M₂ idWire loopMol).trans (tensor_congr (comp_id_right M₂) (.refl _)))
  refine ⟨tensor (comp A (comp M₂ A')) loopMol,
    (hc.comp_left A').comp_right A |>.congr (.refl _) (comp_ends_garb A M₂ A' loopMol),
    ((((h₂.comp_left A').comp_right A).congr (.refl _) ((comp_ends_garb A idWire A' loopMol).trans
      (tensor_congr (comp_congr (.refl A) (comp_id_left A')) (.refl _)))).tensor_left
        loopMol).congr (.refl _) ((tensor_garb_assoc (comp A A') loopMol loopMol).trans
          (tensor_congr (.refl _) (molIso_loops_tensor_loops 1 1)))⟩

/-- Unlocking `lockedArrow A A'` via `β⁺` first and then `φ⁺` (`zip_list_301.jpg`). -/
theorem lockedArrow_beta_then_phi {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) :
    ∃ M, EnzymeStep Enzyme.betaPlus (lockedArrow A A') M ∧
      EnzymeStep Enzyme.phiPlus M (tensor (comp A A') (loopsMol 2)) :=
  lockedArrow_two_steps betaLock_betaStep phiLock_phiStep A A' (.inl (.refl _))

/-- Unlocking `lockedArrow A A'` via `φ⁺` first and then `β⁺` (`zip_list_301.jpg`). -/
theorem lockedArrow_phi_then_beta {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) :
    ∃ M, EnzymeStep Enzyme.phiPlus (lockedArrow A A') M ∧
      EnzymeStep Enzyme.betaPlus M (tensor (comp A A') (loopsMol 2)) :=
  lockedArrow_two_steps phiLock_phiStep betaLock_betaStep A A' (.inr (.refl _))

/-- `lockedArrow A A'` unlocks in `ForwardReduces` (`zip_list_301.jpg`). -/
theorem lockedArrow_forwardReduces {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) :
    ForwardReduces (lockedArrow A A') (tensor (comp A A') (loopsMol 2)) :=
  let ⟨_, h₁, h₂⟩ := lockedArrow_beta_then_phi A A'
  .step ⟨.betaPlus, Enzyme.isForward_plus .beta, h₁⟩
    (.single ⟨.phiPlus, Enzyme.isForward_plus .phi, h₂⟩)

private lemma countNodes_betaLHS {α : Type u} (pred : NodeKind α → Bool) :
    (betaLHS (α := α)).countNodes pred =
      (if pred .abs then 1 else 0) + (if pred .app then 1 else 0) := by
  change (tensor (relabelMol _ _ (tensor absNode idWire)) (tensor appNode idWire)).countNodes _ = _
  rw [countNodes_tensor, show (relabelMol (.refl (Fin 2)) (relabelRight 1 (finAddCommEquiv 1 1))
      (tensor (absNode (α := α)) idWire)).countNodes pred =
      (tensor (absNode (α := α)) idWire).countNodes pred from rfl,
    countNodes_tensor, countNodes_tensor,
    countNodes_single pred (rfl : (absNode (α := α)).numNodes = 1) .abs rfl,
    countNodes_single pred (rfl : (appNode (α := α)).numNodes = 1) .app rfl,
    countNodes_zero pred (rfl : (idWire (α := α)).numNodes = 0)]; omega

private lemma countNodes_phiLHS {α : Type u} (pred : NodeKind α → Bool) :
    (phiLHS (α := α)).countNodes pred =
      (if pred .fanIn then 1 else 0) + (if pred .fanOut then 1 else 0) := by
  change (tensor (fanInNode (α := α)) fanOutNode).countNodes pred = _
  rw [countNodes_tensor,
    countNodes_single pred (rfl : (fanInNode (α := α)).numNodes = 1) .fanIn rfl,
    countNodes_single pred (rfl : (fanOutNode (α := α)).numNodes = 1) .fanOut rfl]

private lemma lockedArrow_no_enzyme {α : Type u} {e : Enzyme} (pred : NodeKind α → Bool)
    (hl : (e.lhs (α := α)).countNodes pred = (e.rhs (α := α)).countNodes pred)
    (hpos : 0 < (if pred .abs then 1 else 0) + (if pred .app then 1 else 0) +
      ((if pred .fanIn then 1 else 0) + (if pred .fanOut then 1 else 0)))
    (A : Mol α 0 1) (A' : Mol α 1 0) :
    ¬ EnzymeReduces e (lockedArrow A A') (tensor (comp A A') (loopsMol 2)) := by
  intro h; have hc := countNodes_preserved_of_enzymeReduces pred hl h
  have hc1 : (comp (betaLock (α := α)) phiLock).countNodes pred =
      (betaLHS (α := α)).countNodes pred + (phiLHS (α := α)).countNodes pred :=
    countNodes_tensor pred betaLock phiLock
  have hc2 : (comp (comp (betaLock (α := α)) phiLock) A').countNodes pred =
      (comp (betaLock (α := α)) phiLock).countNodes pred + A'.countNodes pred :=
    countNodes_tensor pred (comp betaLock phiLock) A'
  have hc3 : (lockedArrow A A').countNodes pred =
      A.countNodes pred + (comp (comp (betaLock (α := α)) phiLock) A').countNodes pred :=
    countNodes_tensor pred A (comp (comp betaLock phiLock) A')
  have hR1 : (comp A A').countNodes pred = A.countNodes pred + A'.countNodes pred :=
    countNodes_tensor pred A A'
  have hR2 : (tensor (comp A A') (loopsMol 2)).countNodes pred =
      (comp A A').countNodes pred + (loopsMol (α := α) 2).countNodes pred :=
    countNodes_tensor pred (comp A A') (loopsMol 2)
  have hR0 : (loopsMol (α := α) 2).countNodes pred = 0 := countNodes_zero pred rfl
  rw [countNodes_betaLHS, countNodes_phiLHS] at hc1; omega

/-- No sequence of `β⁺`-only moves can unlock `lockedArrow A A'` (`zip_list_3.jpg`). -/
theorem lockedArrow_no_betaOnly {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) :
    ¬ EnzymeReduces Enzyme.betaPlus (lockedArrow A A') (tensor (comp A A') (loopsMol 2)) :=
  lockedArrow_no_enzyme isFanInKind (by
    change (betaLHS (α := α)).countNodes isFanInKind = (idMol (α := α) 2).countNodes isFanInKind
    rw [countNodes_betaLHS, countNodes_zero _ (rfl : (idMol (α := α) 2).numNodes = 0)]
    simp) (by simp) A A'

/-- No sequence of `φ⁺`-only moves can unlock `lockedArrow A A'` (`zip_list_3.jpg`). -/
theorem lockedArrow_no_phiOnly {α : Type u} (A : Mol α 0 1) (A' : Mol α 1 0) :
    ¬ EnzymeReduces Enzyme.phiPlus (lockedArrow A A') (tensor (comp A A') (loopsMol 2)) :=
  lockedArrow_no_enzyme isAbsKind (by
    change (phiLHS (α := α)).countNodes isAbsKind = (swapMol (α := α)).countNodes isAbsKind
    rw [countNodes_phiLHS, countNodes_zero _ (rfl : (swapMol (α := α)).numNodes = 0)]
    simp) (by simp) A A'

end Locks

end

end Papers.arxiv_1309_6914
