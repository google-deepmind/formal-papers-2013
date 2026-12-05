module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Rupel, David I. Spivak, "The operad
   of temporal wiring diagrams: formalizing a graphical language for discrete-time processes",
   arXiv:1307.6894v1, https://arxiv.org/abs/1307.6894v1. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1307_6894.OperadBackground
public import Papers.arxiv_1307_6894.WiringPushout

import Mathlib.Logic.Equiv.Sum

/-!
# The Operad of Temporal Wiring Diagrams

This module proves that temporal wiring diagrams form a coordinate-free symmetric multicategory
(operad) `SymmetricMulticategory.{u + 1, u + 1} BlackBox.{u}`, formalizing §2.4 of Rupel and Spivak
(`arXiv:1307.6894v1`).

## Main declarations

- `isIso_pushoutG_id`, `isIso_pushoutF_id`, `isoSupRightId`, `isIso_pushoutE_id`,
  `isIso_pushoutH_id`, `isoSupLeftId`: categorical pushout-isomorphism proofs for left and right
  identity composition.
- `WiringDiagram.id_comp`, `WiringDiagram.comp_id`: left and right identity laws on quotient
  wiring diagrams.
- `compTensorRep_assoc`, `pushoutE_compTensorRep_left`, `pushoutG_compTensorRep_right`,
  `pushout_paste_horiz`, `pushout_paste_vert`, `pushoutPasteIso`, `pushoutPasteIso_hom_eq`,
  `WiringDiagram.comp_assoc`: representative-level associativity, pushout-pasting verification,
  unique pushout isomorphism, and quotient associativity.
- `WiringDiagram.reindex_comp`, `WiringDiagram.comp_reindex`,
  `instSymmetricMulticategoryBlackBox`: equivariance laws and the canonical
  `CategoryTheory.SymmetricMulticategory.{u + 1, u + 1} BlackBox.{u}` instance.
- `wd_multihom_eq`, `wd_id_eq`, `wd_reindex_eq`, `wd_comp_eq`, `wdCompAlong`,
  `wdCompAlong_id_left`, `wdCompAlong_id_right`, `wdCompAlong_assoc`, `comp₁_eq_underlying`,
  `fibOmega_assoc_sanity`: bridges to `operadCompAlong`, `UnderlyingCat`, and the Fibonacci
  running example.

## Source correspondence

From `main.tex` (`arXiv:1307.6894v1`):

- Proposition 2.4.1 (identity law, `lines 1455–1493`): `isIso_pushoutG_id`, `isIso_pushoutF_id`,
  `isoSupRightId`, `isIso_pushoutE_id`, `isIso_pushoutH_id`, `isoSupLeftId`,
  `WiringDiagram.id_comp`, `WiringDiagram.comp_id`.
- Proposition 2.4.2 (associativity law, `lines 1495–1543`): `compTensorRep_assoc`,
  `pushoutE_compTensorRep_left`, `pushoutG_compTensorRep_right`, `pushout_paste_horiz`,
  `pushout_paste_vert`, `pushoutPasteIso`, `pushoutPasteIso_hom_eq`, `WiringDiagram.comp_assoc`.
- Announcement 2.2.8 (Composition formula for $\mathcal{W}$, `lines 1278–1318`): `wdCompAlong`,
  `wdCompAlong_id_left`, `wdCompAlong_id_right`, `wdCompAlong_assoc`.
-/

@[expose] public section

namespace Papers.arxiv_1307_6894

open CategoryTheory

universe u

private lemma reindexInSupEquiv_symm_inl_eq {I I' : Type} {Y : I → BlackBox.{u}}
    (e : I' ≃ I) (D : Type) (i' : I') (b : (Y (e i')).outp) :
    (reindexInSupEquiv (Y := Y) e D).symm (.inl ⟨e i', b⟩) = .inl ⟨i', b⟩ :=
  (reindexInSupEquiv e D).symm_apply_eq.mpr (reindexInSupEquiv_inl e D i' b).symm

private lemma wdRep_ext_sameDelay {I : Type} [Finite I] {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    {r₁ r₂ : WiringDiagramRep Y Z} (hD : r₁.Delay = r₂.Delay)
    (hv : HEq r₁.vsetDelay r₂.vsetDelay) (hs : HEq r₁.s r₂.s) : r₁ = r₂ := by
  cases r₁ with | @mk D₁ f₁ v₁ s₁ _ _ =>
  cases r₂ with | @mk D₂ f₂ v₂ s₂ _ _ =>
  dsimp only at hD hv hs
  subst hD
  obtain rfl : v₁ = v₂ := eq_of_heq hv
  obtain rfl : s₁ = s₂ := eq_of_heq hs
  obtain rfl : f₁ = f₂ := Subsingleton.elim _ _
  rfl

private lemma isPushout_congr {C : Type*} [Category C] {Z X Y P : C}
    {f f' : Z ⟶ X} {g g' : Z ⟶ Y} {inl inl' : X ⟶ P} {inr inr' : Y ⟶ P}
    (hf : f = f') (hg : g = g') (hinl : inl = inl') (hinr : inr = inr')
    (h : CategoryTheory.IsPushout f g inl inr) :
    CategoryTheory.IsPushout f' g' inl' inr' := by
  subst hf hg hinl hinr; exact h

section IdentityLaws

section PushoutIdentity

/-- Explicit inverse to `pushoutG (WiringDiagramRep.tensor (fun i ↦ WiringDiagramRep.id (X i))) φ`
identifying the supply set of `id_X` with `YWire X`. -/
def pushoutGIdInv {I : Type} [Finite I] (X : I → BlackBox.{u}) :
    SupWire (fun p : Σ _ : I, PUnit ↦ X p.1) (BlackBox.tensor X) (Σ _ : I, PEmpty) → YWire X
  | .inl p => .inl p
  | .inr (.inl ⟨⟨i, _⟩, b⟩) => .inr ⟨i, b⟩
  | .inr (.inr ⟨_, d⟩) => PEmpty.elim d

/-- In the right-identity pushout square for `φ ∘ id_X`, the left vertical pushout map
`↾(pushoutG (tensor id_X) φ)` is an isomorphism in `Type 0`. -/
theorem isIso_pushoutG_id {I : Type} [Finite I] {X : I → BlackBox.{u}} {Z : BlackBox.{u}}
    (φ : WiringDiagramRep X Z) :
    CategoryTheory.IsIso
      (↾(pushoutG (WiringDiagramRep.tensor fun i ↦ WiringDiagramRep.id (X i)) φ)) := by
  let idX := WiringDiagramRep.tensor fun i ↦ WiringDiagramRep.id (X i)
  refine ⟨⟨↾(pushoutGIdInv X), ?_, ?_⟩⟩
  · ext w
    rcases w with ⟨i, a⟩ | ⟨i, b⟩
    · rfl
    · have h1 : pushoutG idX φ (.inr ⟨i, b⟩) = .inr (.inl ⟨⟨i, PUnit.unit⟩, b⟩) := by
        erw [pushoutG_inr, WiringDiagramRep.tensor_sOut, WiringDiagramRep.id_sOut]; rfl
      exact congrArg (↾(pushoutGIdInv X) : SupWire _ _ idX.Delay ⟶ _) h1
  · ext w
    rcases w with ⟨i, a⟩ | (⟨⟨i, ⟨⟩⟩, b⟩ | ⟨_, d⟩)
    · rfl
    · have h1 : pushoutG idX φ (.inr ⟨i, b⟩) = .inr (.inl ⟨⟨i, PUnit.unit⟩, b⟩) := by
        erw [pushoutG_inr, WiringDiagramRep.tensor_sOut, WiringDiagramRep.id_sOut]; rfl
      exact h1.symm
    · exact PEmpty.elim d

/-- By pushout stability of isomorphisms, the right vertical map `↾(pushoutF (tensor id_X) φ)`
is an isomorphism `Sup(φ) ≅ Sup(φ ∘ id_X)`. -/
theorem isIso_pushoutF_id {I : Type} [Finite I] {X : I → BlackBox.{u}} {Z : BlackBox.{u}}
    (φ : WiringDiagramRep X Z) :
    CategoryTheory.IsIso
      (↾(pushoutF (WiringDiagramRep.tensor fun i ↦ WiringDiagramRep.id (X i)) φ)) := by
  have hpo := pushout_lemma (WiringDiagramRep.tensor fun i ↦ WiringDiagramRep.id (X i)) φ
  have hG := isIso_pushoutG_id (X := X) φ
  exact hpo.isIso_inl_of_isIso

/-- Canonical isomorphism `Sup(φ) ≅ Sup(φ ∘ id_X)` induced by the right-identity pushout. -/
noncomputable def isoSupRightId {I : Type} [Finite I] {X : I → BlackBox.{u}} {Z : BlackBox.{u}}
    (φ : WiringDiagramRep X Z) :
    SupWire X Z φ.Delay ≅
      SupWire (fun p : Σ _ : I, PUnit ↦ X p.1) Z
        ((WiringDiagramRep.tensor fun i ↦ WiringDiagramRep.id (X i)).Delay ⊕ φ.Delay) :=
  @asIso _ _ _ _ _ (isIso_pushoutF_id φ)

/-- Explicit inverse to `pushoutE φT (WiringDiagramRep.id Y)` identifying `Sup(id_Y)` with
`YWire (fun _ : PUnit ↦ Y)`. -/
def pushoutEIdInv (Y : BlackBox.{u}) :
    SupWire (fun _ : PUnit ↦ Y) Y PEmpty → YWire (fun _ : PUnit ↦ Y)
  | .inl x => .inl ⟨PUnit.unit, x⟩
  | .inr (.inl ⟨u, y⟩) => .inr ⟨u, y⟩
  | .inr (.inr d) => PEmpty.elim d

/-- In the left-identity pushout square for `id_Y ∘ φ`, the top horizontal pushout map
`↾(pushoutE (tensor (fun _ ↦ φ)) (id Y))` is an isomorphism in `Type 0`. -/
theorem isIso_pushoutE_id {J : Type} [Finite J] {X : J → BlackBox.{u}} {Y : BlackBox.{u}}
    (φ : WiringDiagramRep X Y) :
    CategoryTheory.IsIso
      (↾(pushoutE (WiringDiagramRep.tensor fun _ : PUnit ↦ φ) (WiringDiagramRep.id Y))) := by
  let φT := WiringDiagramRep.tensor fun _ : PUnit ↦ φ
  let idY := WiringDiagramRep.id Y
  refine ⟨⟨↾(pushoutEIdInv Y), ?_, ?_⟩⟩
  · ext w
    rcases w with ⟨⟨⟩, x⟩ | ⟨⟨⟩, y⟩
    · exact (congrArg (pushoutEIdInv Y) ((pushoutE_inl φT idY ⟨PUnit.unit, x⟩).trans
        (WiringDiagramRep.id_s_inr_inl Y PUnit.unit x))).trans rfl
    · exact (congrArg (pushoutEIdInv Y) (pushoutE_inr φT idY ⟨PUnit.unit, y⟩)).trans rfl
  · ext w
    rcases w with x | (⟨⟨⟩, y⟩ | d)
    · exact (pushoutE_inl φT idY ⟨PUnit.unit, x⟩).trans
        (WiringDiagramRep.id_s_inr_inl Y PUnit.unit x)
    · exact pushoutE_inr φT idY ⟨PUnit.unit, y⟩
    · exact PEmpty.elim d

/-- By pushout stability of isomorphisms, the bottom horizontal map
`↾(pushoutH (tensor (fun _ ↦ φ)) (id Y))` is an isomorphism. -/
theorem isIso_pushoutH_id {J : Type} [Finite J] {X : J → BlackBox.{u}} {Y : BlackBox.{u}}
    (φ : WiringDiagramRep X Y) :
    CategoryTheory.IsIso
      (↾(pushoutH (WiringDiagramRep.tensor fun _ : PUnit ↦ φ) (WiringDiagramRep.id Y))) := by
  have hpo := pushout_lemma (WiringDiagramRep.tensor fun _ : PUnit ↦ φ) (WiringDiagramRep.id Y)
  have hE := isIso_pushoutE_id φ
  exact hpo.isIso_inr_of_isIso

/-- Canonical isomorphism identifying `Sup(φ)` with `Sup(tensor (fun _ : PUnit ↦ φ))`. -/
def isoSupTensorSingleton {J : Type} [Finite J] {X : J → BlackBox.{u}} {Y : BlackBox.{u}}
    (φ : WiringDiagramRep X Y) :
    SupWire X Y φ.Delay ≅
      SupWire (fun p : Σ _ : PUnit, J ↦ X p.2) (BlackBox.tensor (fun _ : PUnit ↦ Y))
        (WiringDiagramRep.tensor fun _ : PUnit ↦ φ).Delay where
  hom := ↾(fun w ↦
    (tensorSupEquiv (X := fun _ ↦ X) (Y := fun _ ↦ Y) (fun _ : PUnit ↦ φ.Delay)).symm
      ⟨PUnit.unit, w⟩)
  inv := ↾(fun w ↦
    (tensorSupEquiv (X := fun _ ↦ X) (Y := fun _ ↦ Y) (fun _ : PUnit ↦ φ.Delay) w).2)
  hom_inv_id := by
    ext w
    exact congrArg Sigma.snd
      ((tensorSupEquiv (X := fun _ ↦ X) (Y := fun _ ↦ Y)
        (fun _ : PUnit ↦ φ.Delay)).apply_symm_apply ⟨PUnit.unit, w⟩)
  inv_hom_id := by
    ext w
    exact (tensorSupEquiv (X := fun _ ↦ X) (Y := fun _ ↦ Y)
      (fun _ : PUnit ↦ φ.Delay)).symm_apply_apply w

/-- Canonical isomorphism `Sup(φ) ≅ Sup(id_Y ∘ φ)` induced by the left-identity pushout. -/
noncomputable def isoSupLeftId {J : Type} [Finite J] {X : J → BlackBox.{u}} {Y : BlackBox.{u}}
    (φ : WiringDiagramRep X Y) :
    SupWire X Y φ.Delay ≅
      SupWire (fun p : Σ _ : PUnit, J ↦ X p.2) Y
        ((WiringDiagramRep.tensor fun _ : PUnit ↦ φ).Delay ⊕ (WiringDiagramRep.id Y).Delay) :=
  (isoSupTensorSingleton φ).trans (@asIso _ _ _ _ _ (isIso_pushoutH_id φ))

end PushoutIdentity

section QuotientIdentity

private def idCompDelayEquiv (D : Type) : (Σ _ : PUnit, D) ⊕ PEmpty ≃ D where
  toFun
    | .inl ⟨_, d⟩ => d
    | .inr d => PEmpty.elim d
  invFun d := .inl ⟨PUnit.unit, d⟩
  left_inv
    | .inl ⟨⟨⟩, _⟩ => rfl
    | .inr d => PEmpty.elim d
  right_inv _ := rfl

private lemma idComp_pushoutH_aux {J : Type} [Finite J] {X : J → BlackBox.{u}}
    {Y : BlackBox.{u}} (r : WiringDiagramRep X Y) (w : SupWire X Y r.Delay) :
    let e := (_root_.Equiv.uniqueSigma (α := PUnit) (fun _ ↦ J)).symm
    let rT := WiringDiagramRep.tensor fun _ : PUnit ↦ r
    mapSupWire (Y := X) (Z := Y) (⇑(idCompDelayEquiv r.Delay))
      ((reindexSupEquiv (Y := fun p : Σ _ : PUnit, J ↦ X p.2) e (rT.Delay ⊕ PEmpty)).symm
        (pushoutH rT (WiringDiagramRep.id Y)
          ((tensorSupEquiv (X := fun _ ↦ X) (Y := fun _ ↦ Y)
            (fun _ : PUnit ↦ r.Delay)).symm ⟨PUnit.unit, w⟩))) = w := by
  intro e rT
  rcases w with y | (⟨j, b⟩ | d)
  · erw [tensorSupEquiv_symm_inl, pushoutH_inl, WiringDiagramRep.id_s_inr_inl, pushoutF_inl,
      reindexSupEquiv_symm_inl, mapSupWire_inl]
  · erw [tensorSupEquiv_symm_inr, tensorInSupEquiv_symm_inl, pushoutH_inr_inl,
      reindexSupEquiv_symm_inr,
      reindexInSupEquiv_symm_inl_eq (Y := fun p : Σ _ : PUnit, J ↦ X p.2) e _ j b]
    rfl
  · erw [tensorSupEquiv_symm_inr, tensorInSupEquiv_symm_inr, pushoutH_inr_inr,
      reindexSupEquiv_symm_inr, reindexInSupEquiv_symm_inr]
    rfl

/-- Left identity law for operadic composition in `𝒲`: `id_Y ∘ φ = φ` up to `uniqueSigma`. -/
theorem WiringDiagram.id_comp {J : Type} [Finite J] {X : J → BlackBox.{u}}
    {Y : BlackBox.{u}} (φ : WiringDiagram X Y) :
    WiringDiagram.reindex (_root_.Equiv.uniqueSigma (α := PUnit) (fun _ ↦ J)).symm
      (comp (WiringDiagram.id Y) (fun _ ↦ φ)) = φ := by
  induction φ using WiringDiagram.ind with
  | h r =>
    rw [WiringDiagram.id_def, comp_mk, WiringDiagram.reindex_mk]
    apply WiringDiagram.sound
    let e := (_root_.Equiv.uniqueSigma (α := PUnit) (fun _ ↦ J)).symm
    let rT := WiringDiagramRep.tensor fun _ : PUnit ↦ r
    let eD := idCompDelayEquiv r.Delay
    refine ⟨eD, ?_, ?_⟩
    · rintro (⟨⟨⟩, d⟩ | d)
      · exact rfl
      · exact PEmpty.elim d
    · intro d
      rcases d with y | (⟨j, a⟩ | (⟨⟨⟩, d'⟩ | d_empty))
      · have h1 : ((compTensorRep (WiringDiagramRep.id Y) rT).reindex e).s (.inl y) =
            (reindexSupEquiv (Y := fun p : Σ _ : PUnit, J ↦ X p.2) e (rT.Delay ⊕ PEmpty)).symm
              (.inr (mapInSupWire Sum.inl
                ((tensorInSupEquiv (X := fun _ ↦ X) (fun _ ↦ r.Delay)).symm
                  ⟨PUnit.unit, r.sOut y⟩))) := by
          erw [WiringDiagramRep.reindex_s, reindexDemEquiv_inl, compTensorRep_s_inl,
            WiringDiagramRep.id_s_inl, pushoutF_inr_inl, WiringDiagramRep.tensor_sOut]
          rfl
        rw [h1]
        rcases hOut : r.sOut y with ⟨j, b⟩ | d'
        · erw [tensorInSupEquiv_symm_inl (X := fun _ ↦ X), mapInSupWire_inl,
            reindexSupEquiv_symm_inr,
            reindexInSupEquiv_symm_inl_eq (Y := fun p : Σ _ : PUnit, J ↦ X p.2) e _ j b,
            mapSupWire_inr, mapInSupWire_inl, mapDemWire_inl, r.s_inl_eq, hOut]
          rfl
        · erw [tensorInSupEquiv_symm_inr (X := fun _ ↦ X), mapInSupWire_inr,
            reindexSupEquiv_symm_inr, reindexInSupEquiv_symm_inr, mapDemWire_inl,
            r.s_inl_eq, hOut]
          rfl
      · erw [WiringDiagramRep.reindex_s, reindexDemEquiv_inr, reindexInDemEquiv_inl,
          compTensorRep_s_inr_inl, WiringDiagramRep.tensor_s_inr_inl]
        exact idComp_pushoutH_aux r (r.s (.inr (.inl ⟨j, a⟩)))
      · erw [WiringDiagramRep.reindex_s, reindexDemEquiv_inr, reindexInDemEquiv_inr,
          compTensorRep_s_inr_inr_inl, WiringDiagramRep.tensor_s_inr_inr]
        exact idComp_pushoutH_aux r (r.s (.inr (.inr d')))
      · exact PEmpty.elim d_empty

private def compIdDelayEquiv (I D : Type) : (Σ _ : I, PEmpty) ⊕ D ≃ D where
  toFun
    | .inl ⟨_, d⟩ => PEmpty.elim d
    | .inr d => d
  invFun d := .inr d
  left_inv
    | .inl ⟨_, d⟩ => PEmpty.elim d
    | .inr _ => rfl
  right_inv _ := rfl

private lemma compId_pushoutF_aux {I : Type} [Finite I] {X : I → BlackBox.{u}}
    {Y : BlackBox.{u}} (r : WiringDiagramRep X Y) (w : SupWire X Y r.Delay) :
    let e := (_root_.Equiv.sigmaPUnit I).symm
    let idX := WiringDiagramRep.tensor fun i ↦ WiringDiagramRep.id (X i)
    mapSupWire (Y := X) (Z := Y) (⇑(compIdDelayEquiv I r.Delay))
      ((reindexSupEquiv (Y := fun p : Σ _ : I, PUnit ↦ X p.1) e
        (idX.Delay ⊕ r.Delay)).symm (pushoutF idX r w)) = w := by
  intro e idX
  rcases w with y | (⟨i, b⟩ | d)
  · erw [pushoutF_inl, reindexSupEquiv_symm_inl, mapSupWire_inl]
  · erw [pushoutF_inr_inl, WiringDiagramRep.tensor_sOut, WiringDiagramRep.id_sOut,
      tensorInSupEquiv_symm_inl (X := fun i _ ↦ X i), mapInSupWire_inl, reindexSupEquiv_symm_inr,
      reindexInSupEquiv_symm_inl_eq (Y := fun p : Σ _ : I, PUnit ↦ X p.1) e _ i b]
    rfl
  · erw [pushoutF_inr_inr, reindexSupEquiv_symm_inr, reindexInSupEquiv_symm_inr]; rfl

/-- Right identity law for operadic composition in `𝒲`: `θ ∘ id_X = θ` up to `sigmaPUnit`. -/
theorem WiringDiagram.comp_id {I : Type} [Finite I] {X : I → BlackBox.{u}}
    {Y : BlackBox.{u}} (θ : WiringDiagram X Y) :
    WiringDiagram.reindex (_root_.Equiv.sigmaPUnit I).symm
      (comp θ (fun i ↦ WiringDiagram.id (X i))) = θ := by
  induction θ using WiringDiagram.ind with
  | h r =>
    have hid : (fun i ↦ WiringDiagram.id (X i)) =
        (fun i ↦ WiringDiagram.mk (WiringDiagramRep.id (X i))) := rfl
    rw [hid, comp_mk, WiringDiagram.reindex_mk]
    apply WiringDiagram.sound
    let e : I ≃ Σ _ : I, PUnit.{1} := (_root_.Equiv.sigmaPUnit I).symm
    let idX := WiringDiagramRep.tensor fun i ↦ WiringDiagramRep.id (X i)
    let eD := compIdDelayEquiv I r.Delay
    refine ⟨eD, ?_, ?_⟩
    · rintro (⟨_, d⟩ | d)
      · exact PEmpty.elim d
      · exact rfl
    · intro d
      rcases d with y | (⟨i, a⟩ | (⟨_, d_empty⟩ | d'))
      · erw [WiringDiagramRep.reindex_s, reindexDemEquiv_inl, compTensorRep_s_inl]
        exact compId_pushoutF_aux r (r.s (.inl y))
      · erw [WiringDiagramRep.reindex_s, reindexDemEquiv_inr, reindexInDemEquiv_inl,
          compTensorRep_s_inr_inl, WiringDiagramRep.tensor_s_inr_inl, WiringDiagramRep.id_s_inr_inl,
          tensorSupEquiv_symm_inl (X := fun i _ ↦ X i), pushoutH_inl]
        exact compId_pushoutF_aux r (r.s (.inr (.inl ⟨i, a⟩)))
      · exact PEmpty.elim d_empty
      · erw [WiringDiagramRep.reindex_s, reindexDemEquiv_inr, reindexInDemEquiv_inr,
          compTensorRep_s_inr_inr_inr]
        exact compId_pushoutF_aux r (r.s (.inr (.inr d')))

end QuotientIdentity

end IdentityLaws

section AssociativityLaws

section RepresentativeAssoc

variable {W_idx I_idx J_idx : Type} [Finite W_idx] [Finite I_idx] [Finite J_idx]
variable {W : W_idx → BlackBox.{u}} {X : I_idx → BlackBox.{u}}
variable {Y : J_idx → BlackBox.{u}} {Z : BlackBox.{u}}

private lemma mapSupWire_sumAssoc_pushoutF
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) (w : SupWire Y Z ψ.Delay) :
    let e := (_root_.Equiv.sumAssoc τ.Delay φ.Delay ψ.Delay).symm
    mapSupWire (Y := W) (Z := Z) (⇑e) (pushoutF τ (compTensorRep ψ φ) (pushoutF φ ψ w)) =
      pushoutF (compTensorRep φ τ) ψ w := by
  intro e
  rcases w with z_in | (p | dψ)
  · rfl
  · have hL : pushoutF τ (compTensorRep ψ φ) (pushoutF φ ψ (.inr (.inl p))) =
        pushoutF τ (compTensorRep ψ φ) (.inr (mapInSupWire Sum.inl (φ.sOut p))) :=
      congrArg (pushoutF τ (compTensorRep ψ φ)) (pushoutF_inr_inl φ ψ p)
    have hR : pushoutF (compTensorRep φ τ) ψ (.inr (.inl p)) =
        .inr (mapInSupWire Sum.inl (pushoutFInr τ φ (φ.sOut p))) :=
      (pushoutF_inr_inl (compTensorRep φ τ) ψ p).trans
        (congrArg Sum.inr (congrArg (mapInSupWire Sum.inl) (compTensorRep_sOut φ τ p)))
    refine (congrArg (mapSupWire (⇑e)) hL).trans (Eq.trans ?_ hR.symm)
    rcases hφ : φ.sOut p with q | dφ
    · have hL1 : pushoutF τ (compTensorRep ψ φ) (.inr (mapInSupWire Sum.inl (.inl q))) =
          .inr (mapInSupWire Sum.inl (τ.sOut q)) :=
        (congrArg (pushoutF τ (compTensorRep ψ φ)) (congrArg Sum.inr (mapInSupWire_inl _ q))).trans
          (pushoutF_inr_inl τ (compTensorRep ψ φ) q)
      have hR1 : mapInSupWire (Sum.inl (β := ψ.Delay)) (pushoutFInr τ φ (.inl q)) =
          mapInSupWire (Sum.inl (β := ψ.Delay)) (mapInSupWire Sum.inl (τ.sOut q)) :=
        congrArg (mapInSupWire (Sum.inl (β := ψ.Delay))) (pushoutFInr_inl τ φ q)
      refine (congrArg (mapSupWire (⇑e)) hL1).trans (Eq.trans ?_ (congrArg Sum.inr hR1.symm))
      rcases hτ : τ.sOut q with r | dτ <;> rfl
    · exact (congrArg (mapSupWire (⇑e))
        ((congrArg (pushoutF τ (compTensorRep ψ φ))
          (congrArg Sum.inr (mapInSupWire_inr _ dφ))).trans
          (pushoutF_inr_inr τ (compTensorRep ψ φ) (.inl dφ)))).trans rfl
  · exact (congrArg (mapSupWire (⇑e))
      ((congrArg (pushoutF τ (compTensorRep ψ φ)) (pushoutF_inr_inr φ ψ dψ)).trans
        (pushoutF_inr_inr τ (compTensorRep ψ φ) (.inr dψ)))).trans
      (pushoutF_inr_inr (compTensorRep φ τ) ψ dψ).symm

private lemma mapSupWire_sumAssoc_pushoutH_pushoutF
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) (w : SupWire X (BlackBox.tensor Y) φ.Delay) :
    let e := (_root_.Equiv.sumAssoc τ.Delay φ.Delay ψ.Delay).symm
    mapSupWire (Y := W) (Z := Z) (⇑e) (pushoutF τ (compTensorRep ψ φ) (pushoutH φ ψ w)) =
      pushoutH (compTensorRep φ τ) ψ (pushoutF τ φ w) := by
  intro e
  rcases w with y_in | (q | dφ)
  · exact (congrArg (mapSupWire (⇑e))
      (congrArg (pushoutF τ (compTensorRep ψ φ)) (pushoutH_inl φ ψ y_in))).trans <|
      (mapSupWire_sumAssoc_pushoutF ψ φ τ (ψ.s (.inr (.inl y_in)))).trans <|
      ((pushoutH_inl (compTensorRep φ τ) ψ y_in).symm.trans
        (congrArg (pushoutH (compTensorRep φ τ) ψ) (pushoutF_inl τ φ y_in).symm))
  · have hL : pushoutF τ (compTensorRep ψ φ) (pushoutH φ ψ (.inr (.inl q))) =
        .inr (mapInSupWire Sum.inl (τ.sOut q)) :=
      (congrArg (pushoutF τ (compTensorRep ψ φ)) (pushoutH_inr_inl φ ψ q)).trans
        (pushoutF_inr_inl τ (compTensorRep ψ φ) q)
    have hR : pushoutH (compTensorRep φ τ) ψ (pushoutF τ φ (.inr (.inl q))) =
        .inr (mapInSupWire Sum.inl (mapInSupWire Sum.inl (τ.sOut q))) :=
      (congrArg (pushoutH (compTensorRep φ τ) ψ) (pushoutF_inr_inl τ φ q)).trans
        (pushoutH_inr (compTensorRep φ τ) ψ _)
    refine (congrArg (mapSupWire (⇑e)) hL).trans (Eq.trans ?_ hR.symm)
    rcases hτ : τ.sOut q with r | dτ <;> rfl
  · exact (congrArg (mapSupWire (⇑e))
      ((congrArg (pushoutF τ (compTensorRep ψ φ)) (pushoutH_inr_inr φ ψ dφ)).trans
        (pushoutF_inr_inr τ (compTensorRep ψ φ) (.inl dφ)))).trans
      ((pushoutH_inr_inr (compTensorRep φ τ) ψ (.inr dφ)).symm.trans
        (congrArg (pushoutH (compTensorRep φ τ) ψ) (pushoutF_inr_inr τ φ dφ).symm))

private lemma mapSupWire_sumAssoc_pushoutH
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) (w : SupWire W (BlackBox.tensor X) τ.Delay) :
    let e := (_root_.Equiv.sumAssoc τ.Delay φ.Delay ψ.Delay).symm
    mapSupWire (Y := W) (Z := Z) (⇑e) (pushoutH τ (compTensorRep ψ φ) w) =
      pushoutH (compTensorRep φ τ) ψ (pushoutH τ φ w) := by
  intro e
  rcases w with x_in | (r | dτ)
  · exact (congrArg (mapSupWire (⇑e))
      ((pushoutH_inl τ (compTensorRep ψ φ) x_in).trans
        (congrArg (pushoutF τ (compTensorRep ψ φ)) (compTensorRep_s_inr_inl ψ φ x_in)))).trans <|
      (mapSupWire_sumAssoc_pushoutH_pushoutF ψ φ τ (φ.s (.inr (.inl x_in)))).trans <|
      (congrArg (pushoutH (compTensorRep φ τ) ψ) (pushoutH_inl τ φ x_in)).symm
  · exact (congrArg (mapSupWire (⇑e)) (pushoutH_inr_inl τ (compTensorRep ψ φ) r)).trans
      ((pushoutH_inr_inl (compTensorRep φ τ) ψ r).symm.trans
        (congrArg (pushoutH (compTensorRep φ τ) ψ) (pushoutH_inr_inl τ φ r).symm))
  · exact (congrArg (mapSupWire (⇑e)) (pushoutH_inr_inr τ (compTensorRep ψ φ) dτ)).trans
      ((pushoutH_inr_inr (compTensorRep φ τ) ψ (.inl dτ)).symm.trans
        (congrArg (pushoutH (compTensorRep φ τ) ψ) (pushoutH_inr_inr τ φ dτ).symm))

/-- Representative-level associativity `(ψ ∘ φ) ∘ τ ≡ ψ ∘ (φ ∘ τ)` via
`(_root_.Equiv.sumAssoc τ.Delay φ.Delay ψ.Delay).symm`. -/
theorem compTensorRep_assoc
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) :
    (compTensorRep (compTensorRep ψ φ) τ).Equiv (compTensorRep ψ (compTensorRep φ τ)) := by
  let e := (_root_.Equiv.sumAssoc τ.Delay φ.Delay ψ.Delay).symm
  refine ⟨e, ?_, ?_⟩
  · rintro (dτ | (dφ | dψ)) <;> rfl
  · intro d
    rcases d with z | (w_in | (dτ | (dφ | dψ)))
    · exact (congrArg (mapSupWire (⇑e)) (compTensorRep_s_inl (compTensorRep ψ φ) τ z)).trans
        ((mapSupWire_sumAssoc_pushoutF ψ φ τ (ψ.s (.inl z))).trans
          (compTensorRep_s_inl ψ (compTensorRep φ τ) z).symm)
    · exact (congrArg (mapSupWire (⇑e))
        (compTensorRep_s_inr_inl (compTensorRep ψ φ) τ w_in)).trans
        ((mapSupWire_sumAssoc_pushoutH ψ φ τ (τ.s (.inr (.inl w_in)))).trans
          (compTensorRep_s_inr_inl ψ (compTensorRep φ τ) w_in).symm)
    · exact (congrArg (mapSupWire (⇑e))
        (compTensorRep_s_inr_inr_inl (compTensorRep ψ φ) τ dτ)).trans
        ((mapSupWire_sumAssoc_pushoutH ψ φ τ (τ.s (.inr (.inr dτ)))).trans
          (compTensorRep_s_inr_inr_inl ψ (compTensorRep φ τ) (.inl dτ)).symm)
    · exact (congrArg (mapSupWire (⇑e))
        ((compTensorRep_s_inr_inr_inr (compTensorRep ψ φ) τ (.inl dφ)).trans
          (congrArg (pushoutF τ (compTensorRep ψ φ)) (compTensorRep_s_inr_inr_inl ψ φ dφ)))).trans
        ((mapSupWire_sumAssoc_pushoutH_pushoutF ψ φ τ (φ.s (.inr (.inr dφ)))).trans
          (compTensorRep_s_inr_inr_inl ψ (compTensorRep φ τ) (.inr dφ)).symm)
    · exact (congrArg (mapSupWire (⇑e))
        ((compTensorRep_s_inr_inr_inr (compTensorRep ψ φ) τ (.inr dψ)).trans
          (congrArg (pushoutF τ (compTensorRep ψ φ)) (compTensorRep_s_inr_inr_inr ψ φ dψ)))).trans
        ((mapSupWire_sumAssoc_pushoutF ψ φ τ (ψ.s (.inr (.inr dψ)))).trans
          (compTensorRep_s_inr_inr_inr ψ (compTensorRep φ τ) dψ).symm)

end RepresentativeAssoc

section PushoutPasting

variable {W_idx I_idx J_idx : Type} [Finite W_idx] [Finite I_idx] [Finite J_idx]
variable {W : W_idx → BlackBox.{u}} {X : I_idx → BlackBox.{u}}
variable {Y : J_idx → BlackBox.{u}} {Z : BlackBox.{u}}

/-- First glue equation from the associativity pushout-pasting proof:
`pushoutE τ (compTensorRep ψ φ) = pushoutH φ ψ ∘ pushoutE τ φ`. -/
lemma pushoutE_compTensorRep_left
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) :
    pushoutE τ (compTensorRep ψ φ) = pushoutH φ ψ ∘ pushoutE τ φ := by
  funext w; cases w <;> rfl

/-- Second glue equation from the associativity pushout-pasting proof:
`pushoutG (compTensorRep φ τ) ψ = pushoutF τ φ ∘ pushoutG φ ψ`. -/
lemma pushoutG_compTensorRep_right
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) :
    pushoutG (compTensorRep φ τ) ψ = pushoutF τ φ ∘ pushoutG φ ψ := by
  funext w
  cases w with
  | inl y => rfl
  | inr y =>
    exact (pushoutG_inr (compTensorRep φ τ) ψ y).trans <|
      (congrArg Sum.inr (compTensorRep_sOut φ τ y)).trans <|
      (pushoutF_inr τ φ (φ.sOut y)).symm.trans (congrArg (pushoutF τ φ) (pushoutG_inr φ ψ y).symm)

/-- Canonical isomorphism `Sup(ψ ∘ (φ ∘ τ)) ≅ Sup((ψ ∘ φ) ∘ τ)` in `Type 0` induced by
`_root_.Equiv.sumAssoc τ.Delay φ.Delay ψ.Delay`. -/
def supSumAssocIso
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) :
    SupWire W Z ((τ.Delay ⊕ φ.Delay) ⊕ ψ.Delay) ≅
      SupWire W Z (τ.Delay ⊕ (φ.Delay ⊕ ψ.Delay)) where
  hom := ↾(mapSupWire (Y := W) (Z := Z) (⇑(_root_.Equiv.sumAssoc τ.Delay φ.Delay ψ.Delay)))
  inv := ↾(mapSupWire (Y := W) (Z := Z)
    (⇑(_root_.Equiv.sumAssoc τ.Delay φ.Delay ψ.Delay).symm))
  hom_inv_id := by
    ext w
    exact (mapSupWire_comp _ _ w).trans
      ((congrArg (fun f ↦ mapSupWire f w)
        (funext (_root_.Equiv.sumAssoc τ.Delay φ.Delay ψ.Delay).symm_apply_apply)).trans
        (mapSupWire_id w))
  inv_hom_id := by
    ext w
    exact (mapSupWire_comp _ _ w).trans
      ((congrArg (fun f ↦ mapSupWire f w)
        (funext (_root_.Equiv.sumAssoc τ.Delay φ.Delay ψ.Delay).apply_symm_apply)).trans
        (mapSupWire_id w))

private lemma mapSupWire_sumAssoc_cancel
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X))
    (w : SupWire W Z (τ.Delay ⊕ (φ.Delay ⊕ ψ.Delay))) :
    mapSupWire (Y := W) (Z := Z) (⇑(_root_.Equiv.sumAssoc τ.Delay φ.Delay ψ.Delay))
      (mapSupWire (Y := W) (Z := Z)
        (⇑(_root_.Equiv.sumAssoc τ.Delay φ.Delay ψ.Delay).symm) w) = w :=
  types_congr_hom (supSumAssocIso ψ φ τ).inv_hom_id w

private lemma pushoutH_compTensorRep_comm_sumAssoc
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) :
    ↾(pushoutH τ φ) ≫ ↾(pushoutH (compTensorRep φ τ) ψ) ≫ (supSumAssocIso ψ φ τ).hom =
      ↾(pushoutH τ (compTensorRep ψ φ)) := by
  ext w
  exact (congrArg (mapSupWire (⇑(_root_.Equiv.sumAssoc τ.Delay φ.Delay ψ.Delay)))
    (mapSupWire_sumAssoc_pushoutH ψ φ τ w).symm).trans
    (mapSupWire_sumAssoc_cancel ψ φ τ (pushoutH τ (compTensorRep ψ φ) w))

private lemma pushoutH_pushoutF_comm_sumAssoc
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) :
    ↾(pushoutH φ ψ) ≫ ↾(pushoutF τ (compTensorRep ψ φ)) =
      ↾(pushoutF τ φ) ≫ ↾(pushoutH (compTensorRep φ τ) ψ) ≫ (supSumAssocIso ψ φ τ).hom := by
  ext w
  exact (mapSupWire_sumAssoc_cancel ψ φ τ
    (pushoutF τ (compTensorRep ψ φ) (pushoutH φ ψ w))).symm.trans
    (congrArg (mapSupWire (⇑(_root_.Equiv.sumAssoc τ.Delay φ.Delay ψ.Delay)))
      (mapSupWire_sumAssoc_pushoutH_pushoutF ψ φ τ w))

/-- The top-right square of the 3×3 pushout-pasting diagram at target
`Sup((ψ ∘ φ) ∘ τ)`, deduced via `CategoryTheory.IsPushout.of_left`. -/
theorem pushout_topRight_of_left
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) :
    CategoryTheory.IsPushout
      (↾(pushoutH φ ψ)) (↾(pushoutF τ φ))
      (↾(pushoutF τ (compTensorRep ψ φ)))
      (↾(pushoutH (compTensorRep φ τ) ψ) ≫ (supSumAssocIso ψ φ τ).hom) := by
  have hBase := pushout_lemma τ (compTensorRep ψ φ)
  have hE : (↾(pushoutE τ (compTensorRep ψ φ)) :
        YWire X ⟶ SupWire X Z (φ.Delay ⊕ ψ.Delay)) = ↾(pushoutE τ φ) ≫ ↾(pushoutH φ ψ) := by
    ext w; exact congrFun (pushoutE_compTensorRep_left ψ φ τ) w
  have hH : (↾(pushoutH τ (compTensorRep ψ φ)) :
        SupWire W (BlackBox.tensor X) τ.Delay ⟶ SupWire W Z (τ.Delay ⊕ (φ.Delay ⊕ ψ.Delay))) =
      ↾(pushoutH τ φ) ≫ (↾(pushoutH (compTensorRep φ τ) ψ) ≫ (supSumAssocIso ψ φ τ).hom) :=
    ((Category.assoc _ _ _).symm.trans (pushoutH_compTensorRep_comm_sumAssoc ψ φ τ)).symm
  exact (isPushout_congr hE rfl rfl hH hBase).of_left
    (pushoutH_pushoutF_comm_sumAssoc ψ φ τ) (pushout_lemma τ φ)

/-- The top-right square of the 3×3 pushout-pasting diagram at target
`Sup(ψ ∘ (φ ∘ τ))`, deduced via `CategoryTheory.IsPushout.of_top`. -/
theorem pushout_topRight_of_top
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) :
    CategoryTheory.IsPushout
      (↾(pushoutH φ ψ)) (↾(pushoutF τ φ))
      (↾(pushoutF τ (compTensorRep ψ φ)) ≫ (supSumAssocIso ψ φ τ).inv)
      (↾(pushoutH (compTensorRep φ τ) ψ)) := by
  have hBase := pushout_lemma (compTensorRep φ τ) ψ
  have hG : (↾(pushoutG (compTensorRep φ τ) ψ) :
        YWire Y ⟶ SupWire W (BlackBox.tensor Y) (τ.Delay ⊕ φ.Delay)) =
      ↾(pushoutG φ ψ) ≫ ↾(pushoutF τ φ) := by
    ext w; exact congrFun (pushoutG_compTensorRep_right ψ φ τ) w
  have hF : (↾(pushoutF (compTensorRep φ τ) ψ) :
        SupWire Y Z ψ.Delay ⟶ SupWire W Z ((τ.Delay ⊕ φ.Delay) ⊕ ψ.Delay)) =
      ↾(pushoutF φ ψ) ≫ (↾(pushoutF τ (compTensorRep ψ φ)) ≫ (supSumAssocIso ψ φ τ).inv) := by
    ext w; exact (mapSupWire_sumAssoc_pushoutF ψ φ τ w).symm
  have hComm : ↾(pushoutH φ ψ) ≫
      (↾(pushoutF τ (compTensorRep ψ φ)) ≫ (supSumAssocIso ψ φ τ).inv) =
      ↾(pushoutF τ φ) ≫ ↾(pushoutH (compTensorRep φ τ) ψ) := by
    ext w; exact mapSupWire_sumAssoc_pushoutH_pushoutF ψ φ τ w
  exact (isPushout_congr rfl hG hF rfl hBase).of_top hComm (pushout_lemma φ ψ)

/-- Horizontal pasting (`CategoryTheory.IsPushout.paste_horiz`) along the top row of the 3×3
diagram yields the pushout square for `(ψ ∘ φ) ∘ τ`. -/
theorem pushout_paste_horiz
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) :
    CategoryTheory.IsPushout
      (↾(pushoutE τ φ) ≫ ↾(pushoutH φ ψ))
      (↾(pushoutG τ φ))
      (↾(pushoutF τ (compTensorRep ψ φ)))
      (↾(pushoutH τ φ) ≫ (↾(pushoutH (compTensorRep φ τ) ψ) ≫ (supSumAssocIso ψ φ τ).hom)) :=
  (pushout_lemma τ φ).paste_horiz (pushout_topRight_of_left ψ φ τ)

/-- Vertical pasting (`CategoryTheory.IsPushout.paste_vert`) along the right column of the 3×3
diagram yields the pushout square for `ψ ∘ (φ ∘ τ)`. -/
theorem pushout_paste_vert
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) :
    CategoryTheory.IsPushout
      (↾(pushoutE φ ψ))
      (↾(pushoutG φ ψ) ≫ ↾(pushoutF τ φ))
      (↾(pushoutF φ ψ) ≫ (↾(pushoutF τ (compTensorRep ψ φ)) ≫ (supSumAssocIso ψ φ τ).inv))
      (↾(pushoutH (compTensorRep φ τ) ψ)) :=
  (pushout_lemma φ ψ).paste_vert (pushout_topRight_of_top ψ φ τ)

/-- Unique pushout isomorphism `Sup(ψ ∘ (φ ∘ τ)) ≅ Sup((ψ ∘ φ) ∘ τ)` obtained by comparing the
two pasted pushout squares sharing the span `(↾(pushoutH φ ψ), ↾(pushoutF τ φ))`. -/
noncomputable def pushoutPasteIso
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) :
    SupWire W Z ((τ.Delay ⊕ φ.Delay) ⊕ ψ.Delay) ≅
      SupWire W Z (τ.Delay ⊕ (φ.Delay ⊕ ψ.Delay)) :=
  (pushout_topRight_of_top ψ φ τ).isoIsPushout _ _ (pushout_topRight_of_left ψ φ τ)

/-- The unique pushout isomorphism `pushoutPasteIso` coincides with `supSumAssocIso`. -/
theorem pushoutPasteIso_hom_eq
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (τ : WiringDiagramRep W (BlackBox.tensor X)) :
    (pushoutPasteIso ψ φ τ).hom = (supSumAssocIso ψ φ τ).hom := by
  refine (pushout_topRight_of_top ψ φ τ).hom_ext ?_ ?_
  · exact ((pushout_topRight_of_top ψ φ τ).inl_isoIsPushout_hom _ _
      (pushout_topRight_of_left ψ φ τ)).trans
      ((Category.assoc _ (supSumAssocIso ψ φ τ).inv (supSumAssocIso ψ φ τ).hom).trans
        (by simp)).symm
  · exact (pushout_topRight_of_top ψ φ τ).inr_isoIsPushout_hom _ _
      (pushout_topRight_of_left ψ φ τ)

end PushoutPasting

section QuotientAssoc

private lemma compTensorRep_reindex_inner_pushoutF
    {K K' I : Type} [Finite K] [Finite K'] [Finite I]
    {X : K → BlackBox.{u}} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    (σ : K' ≃ K) (θ : WiringDiagramRep Y Z) (ρ : WiringDiagramRep X (BlackBox.tensor Y))
    (w : SupWire Y Z θ.Delay) :
    pushoutF (ρ.reindex σ) θ w =
      (reindexSupEquiv (Y := X) σ (ρ.Delay ⊕ θ.Delay)).symm (pushoutF ρ θ w) := by
  rcases w with y_in | (p | dθ)
  · erw [pushoutF_inl, pushoutF_inl, reindexSupEquiv_symm_inl]; rfl
  · erw [pushoutF_inr_inl, pushoutF_inr_inl, WiringDiagramRep.reindex_sOut,
      reindexSupEquiv_symm_inr]
    rcases hOut : ρ.sOut p with ⟨k, b⟩ | dρ
    · obtain ⟨k', rfl⟩ := σ.surjective k
      erw [reindexInSupEquiv_symm_inl_eq (Y := X) σ ρ.Delay k' b, mapInSupWire_inl,
        mapInSupWire_inl, reindexInSupEquiv_symm_inl_eq (Y := X) σ (ρ.Delay ⊕ θ.Delay) k' b]
      rfl
    · erw [reindexInSupEquiv_symm_inr, mapInSupWire_inr, mapInSupWire_inr,
        reindexInSupEquiv_symm_inr]
      rfl
  · erw [pushoutF_inr_inr, pushoutF_inr_inr, reindexSupEquiv_symm_inr,
      reindexInSupEquiv_symm_inr]
    rfl

private lemma compTensorRep_reindex_inner_pushoutH
    {K K' I : Type} [Finite K] [Finite K'] [Finite I]
    {X : K → BlackBox.{u}} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    (σ : K' ≃ K) (θ : WiringDiagramRep Y Z) (ρ : WiringDiagramRep X (BlackBox.tensor Y))
    (w : SupWire X (BlackBox.tensor Y) ρ.Delay) :
    pushoutH (ρ.reindex σ) θ ((reindexSupEquiv σ ρ.Delay).symm w) =
      (reindexSupEquiv (Y := X) σ (ρ.Delay ⊕ θ.Delay)).symm (pushoutH ρ θ w) := by
  rcases w with y_in | (⟨k, b⟩ | dρ)
  · erw [reindexSupEquiv_symm_inl, pushoutH_inl, pushoutH_inl]
    exact compTensorRep_reindex_inner_pushoutF σ θ ρ (θ.s (.inr (.inl y_in)))
  · obtain ⟨k', rfl⟩ := σ.surjective k
    erw [reindexSupEquiv_symm_inr, reindexInSupEquiv_symm_inl_eq (Y := X) σ ρ.Delay k' b,
      pushoutH_inr_inl, pushoutH_inr_inl, reindexSupEquiv_symm_inr,
      reindexInSupEquiv_symm_inl_eq (Y := X) σ (ρ.Delay ⊕ θ.Delay) k' b]
    rfl
  · erw [reindexSupEquiv_symm_inr, reindexInSupEquiv_symm_inr, pushoutH_inr_inr,
      pushoutH_inr_inr, reindexSupEquiv_symm_inr, reindexInSupEquiv_symm_inr]
    rfl

/-- Reindexing commutes strictly with inner representative composition. -/
lemma compTensorRep_reindex_inner
    {K K' I : Type} [Finite K] [Finite K'] [Finite I]
    {X : K → BlackBox.{u}} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    (σ : K' ≃ K) (θ : WiringDiagramRep Y Z) (ρ : WiringDiagramRep X (BlackBox.tensor Y)) :
    compTensorRep θ (ρ.reindex σ) = (compTensorRep θ ρ).reindex σ := by
  refine wdRep_ext_sameDelay rfl HEq.rfl (heq_of_eq (funext fun d ↦ ?_))
  rcases d with z | (⟨k', a⟩ | (dρ | dθ))
  · erw [compTensorRep_s_inl, WiringDiagramRep.reindex_s, reindexDemEquiv_inl,
      compTensorRep_s_inl]
    exact compTensorRep_reindex_inner_pushoutF σ θ ρ (θ.s (.inl z))
  · have hL : (compTensorRep θ (ρ.reindex σ)).s (.inr (.inl ⟨k', a⟩)) =
        pushoutH (ρ.reindex σ) θ
          ((reindexSupEquiv σ ρ.Delay).symm (ρ.s (.inr (.inl ⟨σ k', a⟩)))) := by
      erw [compTensorRep_s_inr_inl, WiringDiagramRep.reindex_s, reindexDemEquiv_inr,
        reindexInDemEquiv_inl]
    have hR : ((compTensorRep θ ρ).reindex σ).s (.inr (.inl ⟨k', a⟩)) =
        (reindexSupEquiv (Y := X) σ (ρ.Delay ⊕ θ.Delay)).symm
          (pushoutH ρ θ (ρ.s (.inr (.inl ⟨σ k', a⟩)))) := by
      erw [WiringDiagramRep.reindex_s, reindexDemEquiv_inr, reindexInDemEquiv_inl,
        compTensorRep_s_inr_inl]; rfl
    exact hL.trans ((compTensorRep_reindex_inner_pushoutH σ θ ρ _).trans hR.symm)
  · have hL : (compTensorRep θ (ρ.reindex σ)).s (.inr (.inr (.inl dρ))) =
        pushoutH (ρ.reindex σ) θ ((reindexSupEquiv σ ρ.Delay).symm (ρ.s (.inr (.inr dρ)))) := by
      erw [compTensorRep_s_inr_inr_inl, WiringDiagramRep.reindex_s, reindexDemEquiv_inr,
        reindexInDemEquiv_inr]
    have hR : ((compTensorRep θ ρ).reindex σ).s (.inr (.inr (.inl dρ))) =
        (reindexSupEquiv (Y := X) σ (ρ.Delay ⊕ θ.Delay)).symm
          (pushoutH ρ θ (ρ.s (.inr (.inr dρ)))) := by
      erw [WiringDiagramRep.reindex_s, reindexDemEquiv_inr, reindexInDemEquiv_inr,
        compTensorRep_s_inr_inr_inl]; rfl
    exact hL.trans ((compTensorRep_reindex_inner_pushoutH σ θ ρ _).trans hR.symm)
  · erw [compTensorRep_s_inr_inr_inr, WiringDiagramRep.reindex_s, reindexDemEquiv_inr,
      reindexInDemEquiv_inr, compTensorRep_s_inr_inr_inr]
    exact compTensorRep_reindex_inner_pushoutF σ θ ρ (θ.s (.inr (.inr dθ)))

private def tensorCompDelayEquiv {I : Type} {J : I → Type}
    (Dφ : I → Type) (Dψ : (i : I) → J i → Type) :
    (Σ p : Σ i, J i, Dψ p.1 p.2) ⊕ (Σ i : I, Dφ i) ≃
      Σ i : I, (Σ j : J i, Dψ i j) ⊕ Dφ i where
  toFun
    | .inl ⟨⟨i, j⟩, d⟩ => ⟨i, .inl ⟨j, d⟩⟩
    | .inr ⟨i, d⟩ => ⟨i, .inr d⟩
  invFun
    | ⟨i, .inl ⟨j, d⟩⟩ => .inl ⟨⟨i, j⟩, d⟩
    | ⟨i, .inr d⟩ => .inr ⟨i, d⟩
  left_inv | .inl ⟨⟨_, _⟩, _⟩ | .inr ⟨_, _⟩ => rfl
  right_inv | ⟨_, .inl ⟨_, _⟩⟩ | ⟨_, .inr _⟩ => rfl

private lemma tensorComp_pushoutF_aux
    {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {K : (i : I) → J i → Type} [∀ i j, Finite (K i j)]
    {Y : (i : I) → J i → BlackBox.{u}} {Z : I → BlackBox.{u}}
    {X : (i : I) → (j : J i) → K i j → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (Y i) (Z i))
    (ψ : ∀ i j, WiringDiagramRep (X i j) (Y i j))
    (i : I) (w : SupWire (Y i) (Z i) (φ i).Delay) :
    let Tφ := WiringDiagramRep.tensor φ
    let Tψ := WiringDiagramRep.tensor fun p : Σ i, J i ↦ ψ p.1 p.2
    let eD := tensorCompDelayEquiv (fun i ↦ (φ i).Delay) (fun i j ↦ (ψ i j).Delay)
    let eAssoc := _root_.Equiv.sigmaAssoc K
    mapSupWire (Y := fun q : Σ p : Σ i, J i, K p.1 p.2 ↦ X q.1.1 q.1.2 q.2)
      (Z := BlackBox.tensor Z) (⇑eD)
      (pushoutF Tψ Tφ ((tensorSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨i, w⟩)) =
      (reindexSupEquiv (Y := fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2)
        eAssoc (Σ k, (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
        ((tensorSupEquiv (X := fun i ↦ fun p : Σ j, K i j ↦ X i p.1 p.2)
          (fun k ↦ (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
          ⟨i, pushoutF (WiringDiagramRep.tensor (ψ i)) (φ i) w⟩) := by
  intro Tφ Tψ eD eAssoc
  rcases w with z_in | (⟨j, b⟩ | dφ)
  · erw [tensorSupEquiv_symm_inl, pushoutF_inl, mapSupWire_inl, pushoutF_inl,
      tensorSupEquiv_symm_inl, reindexSupEquiv_symm_inl]
    rfl
  · have hL : pushoutF Tψ Tφ ((tensorSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨i, .inr (.inl ⟨j, b⟩)⟩) =
        .inr (mapInSupWire Sum.inl
          ((tensorInSupEquiv (X := fun p : Σ i, J i ↦ fun k ↦ X p.1 p.2 k)
            (fun p : Σ i, J i ↦ (ψ p.1 p.2).Delay)).symm ⟨⟨i, j⟩, (ψ i j).sOut b⟩)) := by
      erw [tensorSupEquiv_symm_inr, tensorInSupEquiv_symm_inl, pushoutF_inr_inl,
        WiringDiagramRep.tensor_sOut]
    have hR : (reindexSupEquiv (Y := fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2)
          eAssoc (Σ k, (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
          ((tensorSupEquiv (X := fun i ↦ fun p : Σ j, K i j ↦ X i p.1 p.2)
            (fun k ↦ (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
            ⟨i, pushoutF (WiringDiagramRep.tensor (ψ i)) (φ i) (.inr (.inl ⟨j, b⟩))⟩) =
        (reindexSupEquiv (Y := fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2) eAssoc _).symm
          (.inr ((tensorInSupEquiv (X := fun i ↦ fun p : Σ j, K i j ↦ X i p.1 p.2) _).symm
            ⟨i, mapInSupWire Sum.inl
              ((tensorInSupEquiv (X := X i) (fun m ↦ (ψ i m).Delay)).symm
                ⟨j, (ψ i j).sOut b⟩)⟩)) := by
      erw [pushoutF_inr_inl, WiringDiagramRep.tensor_sOut, tensorSupEquiv_symm_inr]; rfl
    rcases hOut : (ψ i j).sOut b with ⟨k, x_out⟩ | dψ
    · have hL' : mapSupWire (Y := fun q : Σ p : Σ i, J i, K p.1 p.2 ↦ X q.1.1 q.1.2 q.2)
          (Z := BlackBox.tensor Z) (⇑eD)
          (pushoutF Tψ Tφ ((tensorSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨i, .inr (.inl ⟨j, b⟩)⟩)) =
          .inr (.inl ⟨⟨⟨i, j⟩, k⟩, x_out⟩) := by
        rw [hL, hOut]; rfl
      have hR1 : (tensorInSupEquiv (X := fun i ↦ fun p : Σ j, K i j ↦ X i p.1 p.2)
            (fun k ↦ (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
            ⟨i, mapInSupWire Sum.inl
              ((tensorInSupEquiv (X := X i) (fun m ↦ (ψ i m).Delay)).symm
                ⟨j, (ψ i j).sOut b⟩)⟩ =
          (.inl ⟨eAssoc ⟨⟨i, j⟩, k⟩, x_out⟩ :
            InSupWire (fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2)
              (Σ k, (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)) := by
        rw [hOut, tensorInSupEquiv_symm_inl, mapInSupWire_inl, tensorInSupEquiv_symm_inl]
        rfl
      have hR' : (reindexSupEquiv (Y := fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2)
            eAssoc (Σ k, (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
            ((tensorSupEquiv (X := fun i ↦ fun p : Σ j, K i j ↦ X i p.1 p.2)
              (fun k ↦ (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
              ⟨i, pushoutF (WiringDiagramRep.tensor (ψ i)) (φ i) (.inr (.inl ⟨j, b⟩))⟩) =
          .inr (.inl ⟨⟨⟨i, j⟩, k⟩, x_out⟩) :=
        hR.trans ((congrArg (fun z ↦ (reindexSupEquiv _ _).symm (.inr z)) hR1).trans
          ((reindexSupEquiv_symm_inr _ _ _).trans
            (congrArg Sum.inr (reindexInSupEquiv_symm_inl_eq
              (Y := fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2)
              eAssoc _ ⟨⟨i, j⟩, k⟩ x_out))))
      exact hL'.trans hR'.symm
    · have hL' : mapSupWire (Y := fun q : Σ p : Σ i, J i, K p.1 p.2 ↦ X q.1.1 q.1.2 q.2)
          (Z := BlackBox.tensor Z) (⇑eD)
          (pushoutF Tψ Tφ ((tensorSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨i, .inr (.inl ⟨j, b⟩)⟩)) =
          .inr (.inr ⟨i, .inl ⟨j, dψ⟩⟩) := by
        rw [hL, hOut]; rfl
      have hR1 : (tensorInSupEquiv (X := fun i ↦ fun p : Σ j, K i j ↦ X i p.1 p.2)
            (fun k ↦ (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
            ⟨i, mapInSupWire Sum.inl
              ((tensorInSupEquiv (X := X i) (fun m ↦ (ψ i m).Delay)).symm
                ⟨j, (ψ i j).sOut b⟩)⟩ =
          (.inr ⟨i, .inl ⟨j, dψ⟩⟩ :
            InSupWire (fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2)
              (Σ k, (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)) := by
        rw [hOut, tensorInSupEquiv_symm_inr, mapInSupWire_inr, tensorInSupEquiv_symm_inr]
      have hR' : (reindexSupEquiv (Y := fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2)
            eAssoc (Σ k, (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
            ((tensorSupEquiv (X := fun i ↦ fun p : Σ j, K i j ↦ X i p.1 p.2)
              (fun k ↦ (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
              ⟨i, pushoutF (WiringDiagramRep.tensor (ψ i)) (φ i) (.inr (.inl ⟨j, b⟩))⟩) =
          .inr (.inr ⟨i, .inl ⟨j, dψ⟩⟩) :=
        hR.trans ((congrArg (fun z ↦ (reindexSupEquiv _ _).symm (.inr z)) hR1).trans
          ((reindexSupEquiv_symm_inr _ _ _).trans
            (congrArg Sum.inr (reindexInSupEquiv_symm_inr _ _ _))))
      exact hL'.trans hR'.symm
  · erw [tensorSupEquiv_symm_inr, tensorInSupEquiv_symm_inr, pushoutF_inr_inr, pushoutF_inr_inr,
      tensorSupEquiv_symm_inr, tensorInSupEquiv_symm_inr, reindexSupEquiv_symm_inr,
      reindexInSupEquiv_symm_inr]
    rfl

private lemma tensorComp_pushoutH_aux
    {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {K : (i : I) → J i → Type} [∀ i j, Finite (K i j)]
    {Y : (i : I) → J i → BlackBox.{u}} {Z : I → BlackBox.{u}}
    {X : (i : I) → (j : J i) → K i j → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (Y i) (Z i))
    (ψ : ∀ i j, WiringDiagramRep (X i j) (Y i j))
    (i : I) (j : J i) (w : SupWire (X i j) (Y i j) (ψ i j).Delay) :
    let Tφ := WiringDiagramRep.tensor φ
    let Tψ := WiringDiagramRep.tensor fun p : Σ i, J i ↦ ψ p.1 p.2
    let eD := tensorCompDelayEquiv (fun i ↦ (φ i).Delay) (fun i j ↦ (ψ i j).Delay)
    let eAssoc := _root_.Equiv.sigmaAssoc K
    mapSupWire (Y := fun q : Σ p : Σ i, J i, K p.1 p.2 ↦ X q.1.1 q.1.2 q.2)
      (Z := BlackBox.tensor Z) (⇑eD)
      (pushoutH Tψ Tφ ((tensorSupEquiv (X := fun p : Σ i, J i ↦ X p.1 p.2)
        (Y := fun p : Σ i, J i ↦ Y p.1 p.2) (fun p : Σ i, J i ↦ (ψ p.1 p.2).Delay)).symm
        ⟨⟨i, j⟩, w⟩)) =
      (reindexSupEquiv (Y := fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2)
        eAssoc (Σ k, (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
        ((tensorSupEquiv (X := fun i ↦ fun p : Σ j, K i j ↦ X i p.1 p.2)
          (fun k ↦ (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
          ⟨i, pushoutH (WiringDiagramRep.tensor (ψ i)) (φ i)
            ((tensorSupEquiv (fun m ↦ (ψ i m).Delay)).symm ⟨j, w⟩)⟩) := by
  intro Tφ Tψ eD eAssoc
  rcases w with y_in | (⟨k, x_out⟩ | dψ)
  · erw [tensorSupEquiv_symm_inl, pushoutH_inl, WiringDiagramRep.tensor_s_inr_inl,
      tensorSupEquiv_symm_inl, pushoutH_inl]
    exact tensorComp_pushoutF_aux φ ψ i ((φ i).s (.inr (.inl ⟨j, y_in⟩)))
  · have hL : mapSupWire (Y := fun q : Σ p : Σ i, J i, K p.1 p.2 ↦ X q.1.1 q.1.2 q.2)
        (Z := BlackBox.tensor Z) (⇑eD)
        (pushoutH Tψ Tφ ((tensorSupEquiv (X := fun p : Σ i, J i ↦ X p.1 p.2)
          (Y := fun p : Σ i, J i ↦ Y p.1 p.2) (fun p : Σ i, J i ↦ (ψ p.1 p.2).Delay)).symm
          ⟨⟨i, j⟩, .inr (.inl ⟨k, x_out⟩)⟩)) =
        .inr (.inl ⟨⟨⟨i, j⟩, k⟩, x_out⟩) := by
      erw [tensorSupEquiv_symm_inr, tensorInSupEquiv_symm_inl, pushoutH_inr_inl, mapSupWire_inr,
        mapInSupWire_inl]
    have h1 : (tensorSupEquiv (X := fun i ↦ fun p : Σ j, K i j ↦ X i p.1 p.2)
          (fun k ↦ (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
          ⟨i, pushoutH (WiringDiagramRep.tensor (ψ i)) (φ i)
            ((tensorSupEquiv (fun m ↦ (ψ i m).Delay)).symm ⟨j, .inr (.inl ⟨k, x_out⟩)⟩)⟩ =
        (.inr (.inl ⟨eAssoc ⟨⟨i, j⟩, k⟩, x_out⟩) :
          SupWire (fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2) (BlackBox.tensor Z)
            (Σ k, (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)) := by
      erw [tensorSupEquiv_symm_inr, tensorInSupEquiv_symm_inl]; rfl
    have hR : (reindexSupEquiv (Y := fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2)
          eAssoc (Σ k, (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
          ((tensorSupEquiv (X := fun i ↦ fun p : Σ j, K i j ↦ X i p.1 p.2)
            (fun k ↦ (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
            ⟨i, pushoutH (WiringDiagramRep.tensor (ψ i)) (φ i)
              ((tensorSupEquiv (fun m ↦ (ψ i m).Delay)).symm ⟨j, .inr (.inl ⟨k, x_out⟩)⟩)⟩) =
        .inr (.inl ⟨⟨⟨i, j⟩, k⟩, x_out⟩) :=
      (congrArg (reindexSupEquiv _ _).symm h1).trans
        ((reindexSupEquiv_symm_inr _ _ _).trans
          (congrArg Sum.inr (reindexInSupEquiv_symm_inl_eq
            (Y := fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2)
            eAssoc _ ⟨⟨i, j⟩, k⟩ x_out)))
    exact hL.trans hR.symm
  · have hL : mapSupWire (Y := fun q : Σ p : Σ i, J i, K p.1 p.2 ↦ X q.1.1 q.1.2 q.2)
        (Z := BlackBox.tensor Z) (⇑eD)
        (pushoutH Tψ Tφ ((tensorSupEquiv (X := fun p : Σ i, J i ↦ X p.1 p.2)
          (Y := fun p : Σ i, J i ↦ Y p.1 p.2) (fun p : Σ i, J i ↦ (ψ p.1 p.2).Delay)).symm
          ⟨⟨i, j⟩, .inr (.inr dψ)⟩)) =
        .inr (.inr ⟨i, .inl ⟨j, dψ⟩⟩) := by
      erw [tensorSupEquiv_symm_inr, tensorInSupEquiv_symm_inr, pushoutH_inr_inr]; rfl
    have h1 : (tensorSupEquiv (X := fun i ↦ fun p : Σ j, K i j ↦ X i p.1 p.2)
          (fun k ↦ (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
          ⟨i, pushoutH (WiringDiagramRep.tensor (ψ i)) (φ i)
            ((tensorSupEquiv (fun m ↦ (ψ i m).Delay)).symm ⟨j, .inr (.inr dψ)⟩)⟩ =
        (.inr (.inr ⟨i, .inl ⟨j, dψ⟩⟩) :
          SupWire (fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2) (BlackBox.tensor Z)
            (Σ k, (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)) := by
      erw [tensorSupEquiv_symm_inr, tensorInSupEquiv_symm_inr]; rfl
    have hR : (reindexSupEquiv (Y := fun s : Σ i, Σ j, K i j ↦ X s.1 s.2.1 s.2.2)
          eAssoc (Σ k, (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
          ((tensorSupEquiv (X := fun i ↦ fun p : Σ j, K i j ↦ X i p.1 p.2)
            (fun k ↦ (Σ j, (ψ k j).Delay) ⊕ (φ k).Delay)).symm
            ⟨i, pushoutH (WiringDiagramRep.tensor (ψ i)) (φ i)
              ((tensorSupEquiv (fun m ↦ (ψ i m).Delay)).symm ⟨j, .inr (.inr dψ)⟩)⟩) =
        .inr (.inr ⟨i, .inl ⟨j, dψ⟩⟩) :=
      (congrArg (reindexSupEquiv _ _).symm h1).trans
        ((reindexSupEquiv_symm_inr _ _ _).trans
          (congrArg Sum.inr (reindexInSupEquiv_symm_inr _ _ _)))
    exact hL.trans hR.symm

private lemma tensor_compTensorRep_equiv
    {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {K : (i : I) → J i → Type} [∀ i j, Finite (K i j)]
    {Y : (i : I) → J i → BlackBox.{u}} {Z : I → BlackBox.{u}}
    {X : (i : I) → (j : J i) → K i j → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (Y i) (Z i))
    (ψ : ∀ i j, WiringDiagramRep (X i j) (Y i j)) :
    (compTensorRep (WiringDiagramRep.tensor φ)
      (WiringDiagramRep.tensor fun p : Σ i, J i ↦ ψ p.1 p.2)).Equiv
      ((WiringDiagramRep.tensor fun i ↦
        compTensorRep (φ i) (WiringDiagramRep.tensor (ψ i))).reindex
          (_root_.Equiv.sigmaAssoc K)) := by
  let eD := tensorCompDelayEquiv (fun i ↦ (φ i).Delay) (fun i j ↦ (ψ i j).Delay)
  refine ⟨eD, ?_, ?_⟩
  · rintro (⟨⟨i, j⟩, dψ⟩ | ⟨i, dφ⟩) <;> rfl
  · intro d
    rcases d with ⟨i, z⟩ | (⟨⟨⟨i, j⟩, k⟩, a⟩ | (⟨⟨i, j⟩, dψ⟩ | ⟨i, dφ⟩))
    · erw [compTensorRep_s_inl, WiringDiagramRep.tensor_s_inl, WiringDiagramRep.reindex_s,
        reindexDemEquiv_inl, WiringDiagramRep.tensor_s_inl, compTensorRep_s_inl]
      exact tensorComp_pushoutF_aux φ ψ i ((φ i).s (.inl z))
    · erw [compTensorRep_s_inr_inl, WiringDiagramRep.tensor_s_inr_inl, WiringDiagramRep.reindex_s,
        reindexDemEquiv_inr, reindexInDemEquiv_inl, WiringDiagramRep.tensor_s_inr_inl,
        compTensorRep_s_inr_inl]
      exact tensorComp_pushoutH_aux φ ψ i j ((ψ i j).s (.inr (.inl ⟨k, a⟩)))
    · erw [compTensorRep_s_inr_inr_inl, WiringDiagramRep.tensor_s_inr_inr,
        WiringDiagramRep.reindex_s, reindexDemEquiv_inr, reindexInDemEquiv_inr,
        WiringDiagramRep.tensor_s_inr_inr, compTensorRep_s_inr_inr_inl]
      exact tensorComp_pushoutH_aux φ ψ i j ((ψ i j).s (.inr (.inr dψ)))
    · erw [compTensorRep_s_inr_inr_inr, WiringDiagramRep.tensor_s_inr_inr,
        WiringDiagramRep.reindex_s, reindexDemEquiv_inr, reindexInDemEquiv_inr,
        WiringDiagramRep.tensor_s_inr_inr, compTensorRep_s_inr_inr_inr]
      exact tensorComp_pushoutF_aux φ ψ i ((φ i).s (.inr (.inr dφ)))

/-- Associativity law for simultaneous operadic composition in `𝒲` up to
`_root_.Equiv.sigmaAssoc K`. -/
theorem WiringDiagram.comp_assoc {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {K : (i : I) → J i → Type} [∀ i j, Finite (K i j)]
    {W : BlackBox.{u}} {Z : I → BlackBox.{u}} {Y : (i : I) → J i → BlackBox.{u}}
    {X : (i : I) → (j : J i) → K i j → BlackBox.{u}}
    (θ : WiringDiagram Z W) (φ : ∀ i, WiringDiagram (Y i) (Z i))
    (ψ : ∀ i j, WiringDiagram (X i j) (Y i j)) :
    comp (comp θ φ) (fun p ↦ ψ p.1 p.2) =
      WiringDiagram.reindex (_root_.Equiv.sigmaAssoc K)
        (comp θ fun i ↦ comp (φ i) (ψ i)) := by
  induction θ using WiringDiagram.ind with
  | h θr =>
    choose φr hφ using fun i ↦ Quotient.exists_rep (φ i)
    choose ψr hψ using fun i j ↦ Quotient.exists_rep (ψ i j)
    have hφ' : φ = fun i ↦ WiringDiagram.mk (φr i) := funext fun i ↦ (hφ i).symm
    have hψ' : ψ = fun i j ↦ WiringDiagram.mk (ψr i j) :=
      funext fun i ↦ funext fun j ↦ (hψ i j).symm
    rw [hφ', hψ']
    have hinner : (fun i ↦ comp (WiringDiagram.mk (φr i)) (fun j ↦ WiringDiagram.mk (ψr i j))) =
        fun i ↦ WiringDiagram.mk (compTensorRep (φr i) (WiringDiagramRep.tensor (ψr i))) :=
      funext fun i ↦ comp_mk (φr i) (ψr i)
    rw [comp_mk, comp_mk, hinner, comp_mk, WiringDiagram.reindex_mk]
    apply WiringDiagram.sound
    have h1 := compTensorRep_assoc θr (WiringDiagramRep.tensor φr)
      (WiringDiagramRep.tensor fun p : Σ i, J i ↦ ψr p.1 p.2)
    have h2 := compTensorRep_congr (WiringDiagramRep.Equiv.refl θr)
      (tensor_compTensorRep_equiv φr ψr)
    have h3 := compTensorRep_reindex_inner (_root_.Equiv.sigmaAssoc K) θr
      (WiringDiagramRep.tensor fun i ↦ compTensorRep (φr i) (WiringDiagramRep.tensor (ψr i)))
    exact h1.trans (h3 ▸ h2)

end QuotientAssoc

end AssociativityLaws

section EquivarianceAndOperadInstance

section Equivariance

private def reindexCompDelayEquiv {I I' : Type} (σ : I' ≃ I)
    (Dφ : I → Type) (Dθ : Type) :
    (Σ i' : I', Dφ (σ i')) ⊕ Dθ ≃ (Σ i : I, Dφ i) ⊕ Dθ :=
  _root_.Equiv.sumCongr (_root_.Equiv.sigmaCongrLeft (β := Dφ) σ) (_root_.Equiv.refl Dθ)

private lemma reindexComp_pushoutF_aux {I I' : Type} [Finite I] [Finite I']
    {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {X : (i : I) → J i → BlackBox.{u}}
    (σ : I' ≃ I) (θ : WiringDiagramRep Y Z) (φ : ∀ i, WiringDiagramRep (X i) (Y i))
    (w : SupWire Y Z θ.Delay) :
    let T' := WiringDiagramRep.tensor fun i' ↦ φ (σ i')
    let T := WiringDiagramRep.tensor φ
    let eD := reindexCompDelayEquiv σ (fun i ↦ (φ i).Delay) θ.Delay
    let eS := _root_.Equiv.sigmaCongrLeft (β := J) σ
    mapSupWire (Y := fun p : Σ i', J (σ i') ↦ X (σ p.1) p.2) (Z := Z) (⇑eD)
      (pushoutF T' (θ.reindex σ) ((reindexSupEquiv σ θ.Delay).symm w)) =
      (reindexSupEquiv (Y := fun p : Σ i, J i ↦ X p.1 p.2) eS (T.Delay ⊕ θ.Delay)).symm
        (pushoutF T θ w) := by
  intro T' T eD eS
  rcases w with z_in | (⟨i, b⟩ | dθ)
  · erw [reindexSupEquiv_symm_inl, pushoutF_inl, mapSupWire_inl, pushoutF_inl,
      reindexSupEquiv_symm_inl]
    rfl
  · obtain ⟨i', rfl⟩ := σ.surjective i
    have hL : pushoutF T' (θ.reindex σ) ((reindexSupEquiv σ θ.Delay).symm (.inr (.inl ⟨σ i', b⟩))) =
        .inr (mapInSupWire Sum.inl
          ((tensorInSupEquiv (X := fun i' ↦ X (σ i')) (fun k ↦ (φ (σ k)).Delay)).symm
            ⟨i', (φ (σ i')).sOut b⟩)) := by
      erw [reindexSupEquiv_symm_inr, reindexInSupEquiv_symm_inl_eq (Y := Y) σ θ.Delay i' b,
        pushoutF_inr_inl, WiringDiagramRep.tensor_sOut]
    have hR : (reindexSupEquiv (Y := fun p : Σ i, J i ↦ X p.1 p.2) eS (T.Delay ⊕ θ.Delay)).symm
          (pushoutF T θ (.inr (.inl ⟨σ i', b⟩))) =
        (reindexSupEquiv (Y := fun p : Σ i, J i ↦ X p.1 p.2) eS (T.Delay ⊕ θ.Delay)).symm
          (.inr (mapInSupWire Sum.inl
            ((tensorInSupEquiv (X := X) (fun k ↦ (φ k).Delay)).symm
              ⟨σ i', (φ (σ i')).sOut b⟩))) := by
      erw [pushoutF_inr_inl, WiringDiagramRep.tensor_sOut]
    rw [hL, hR]
    rcases hOut : (φ (σ i')).sOut b with ⟨j, a⟩ | dφ
    · erw [tensorInSupEquiv_symm_inl, mapInSupWire_inl, mapSupWire_inr, mapInSupWire_inl,
        tensorInSupEquiv_symm_inl, mapInSupWire_inl, reindexSupEquiv_symm_inr,
        reindexInSupEquiv_symm_inl_eq (Y := fun p : Σ i, J i ↦ X p.1 p.2) eS _ ⟨i', j⟩ a]
      rfl
    · erw [tensorInSupEquiv_symm_inr, mapInSupWire_inr, mapSupWire_inr, mapInSupWire_inr,
        tensorInSupEquiv_symm_inr, mapInSupWire_inr, reindexSupEquiv_symm_inr,
        reindexInSupEquiv_symm_inr]
      rfl
  · erw [reindexSupEquiv_symm_inr, reindexInSupEquiv_symm_inr, pushoutF_inr_inr,
      pushoutF_inr_inr, reindexSupEquiv_symm_inr, reindexInSupEquiv_symm_inr]
    rfl

private lemma reindexComp_pushoutH_aux {I I' : Type} [Finite I] [Finite I']
    {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {X : (i : I) → J i → BlackBox.{u}}
    (σ : I' ≃ I) (θ : WiringDiagramRep Y Z) (φ : ∀ i, WiringDiagramRep (X i) (Y i))
    (i' : I') (w : SupWire (X (σ i')) (Y (σ i')) (φ (σ i')).Delay) :
    let T' := WiringDiagramRep.tensor fun i' ↦ φ (σ i')
    let T := WiringDiagramRep.tensor φ
    let eD := reindexCompDelayEquiv σ (fun i ↦ (φ i).Delay) θ.Delay
    let eS := _root_.Equiv.sigmaCongrLeft (β := J) σ
    mapSupWire (Y := fun p : Σ i', J (σ i') ↦ X (σ p.1) p.2) (Z := Z) (⇑eD)
      (pushoutH T' (θ.reindex σ)
        ((tensorSupEquiv (X := fun i' ↦ X (σ i')) (Y := fun i' ↦ Y (σ i'))
          (fun k ↦ (φ (σ k)).Delay)).symm ⟨i', w⟩)) =
      (reindexSupEquiv (Y := fun p : Σ i, J i ↦ X p.1 p.2) eS (T.Delay ⊕ θ.Delay)).symm
        (pushoutH T θ ((tensorSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨σ i', w⟩)) := by
  intro T' T eD eS
  rcases w with y_in | (⟨j, a⟩ | dφ)
  · erw [tensorSupEquiv_symm_inl, pushoutH_inl, WiringDiagramRep.reindex_s, reindexDemEquiv_inr,
      reindexInDemEquiv_inl, tensorSupEquiv_symm_inl, pushoutH_inl]
    exact reindexComp_pushoutF_aux σ θ φ (θ.s (.inr (.inl ⟨σ i', y_in⟩)))
  · erw [tensorSupEquiv_symm_inr, tensorInSupEquiv_symm_inl, pushoutH_inr_inl, mapSupWire_inr,
      mapInSupWire_inl, tensorSupEquiv_symm_inr, tensorInSupEquiv_symm_inl, pushoutH_inr_inl,
      reindexSupEquiv_symm_inr,
      reindexInSupEquiv_symm_inl_eq (Y := fun p : Σ i, J i ↦ X p.1 p.2) eS _ ⟨i', j⟩ a]
    rfl
  · erw [tensorSupEquiv_symm_inr, tensorInSupEquiv_symm_inr, pushoutH_inr_inr,
      tensorSupEquiv_symm_inr, tensorInSupEquiv_symm_inr, pushoutH_inr_inr,
      reindexSupEquiv_symm_inr, reindexInSupEquiv_symm_inr]
    rfl

/-- Outer equivariance of operadic composition in `𝒲` along `σ : I' ≃ I`. -/
theorem WiringDiagram.reindex_comp {I I' : Type} [Finite I] [Finite I']
    {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {X : (i : I) → J i → BlackBox.{u}}
    (σ : I' ≃ I) (θ : WiringDiagram Y Z) (φ : ∀ i, WiringDiagram (X i) (Y i)) :
    comp (WiringDiagram.reindex σ θ) (fun i' ↦ φ (σ i')) =
      WiringDiagram.reindex (_root_.Equiv.sigmaCongrLeft σ) (comp θ φ) := by
  induction θ using WiringDiagram.ind with
  | h θr =>
    choose φr hφ using fun i ↦ Quotient.exists_rep (φ i)
    have hφ' : φ = fun i ↦ WiringDiagram.mk (φr i) := funext fun i ↦ (hφ i).symm
    rw [hφ', WiringDiagram.reindex_mk, comp_mk, comp_mk, WiringDiagram.reindex_mk]
    apply WiringDiagram.sound
    let eD := reindexCompDelayEquiv σ (fun i ↦ (φr i).Delay) θr.Delay
    refine ⟨eD, ?_, ?_⟩
    · rintro (⟨i', dφ⟩ | dθ) <;> rfl
    · intro d
      rcases d with z | (⟨⟨i', j⟩, a⟩ | (⟨i', dφ⟩ | dθ))
      · erw [compTensorRep_s_inl, WiringDiagramRep.reindex_s, reindexDemEquiv_inl,
          WiringDiagramRep.reindex_s, reindexDemEquiv_inl, compTensorRep_s_inl]
        exact reindexComp_pushoutF_aux σ θr φr (θr.s (.inl z))
      · erw [compTensorRep_s_inr_inl, WiringDiagramRep.tensor_s_inr_inl,
          WiringDiagramRep.reindex_s, reindexDemEquiv_inr, reindexInDemEquiv_inl,
          compTensorRep_s_inr_inl, WiringDiagramRep.tensor_s_inr_inl]
        exact reindexComp_pushoutH_aux σ θr φr i' ((φr (σ i')).s (.inr (.inl ⟨j, a⟩)))
      · erw [compTensorRep_s_inr_inr_inl, WiringDiagramRep.tensor_s_inr_inr,
          WiringDiagramRep.reindex_s, reindexDemEquiv_inr, reindexInDemEquiv_inr,
          compTensorRep_s_inr_inr_inl, WiringDiagramRep.tensor_s_inr_inr]
        exact reindexComp_pushoutH_aux σ θr φr i' ((φr (σ i')).s (.inr (.inr dφ)))
      · erw [compTensorRep_s_inr_inr_inr, WiringDiagramRep.reindex_s, reindexDemEquiv_inr,
          reindexInDemEquiv_inr, WiringDiagramRep.reindex_s, reindexDemEquiv_inr,
          reindexInDemEquiv_inr, compTensorRep_s_inr_inr_inr]
        exact reindexComp_pushoutF_aux σ θr φr (θr.s (.inr (.inr dθ)))

private lemma tensorSupEquiv_symm_reindex_aux
    {I : Type} [Finite I] {J J' : I → Type}
    {Y : I → BlackBox.{u}} {X : (i : I) → J i → BlackBox.{u}}
    (τ : (i : I) → J' i ≃ J i) (D : I → Type) (i : I)
    (w : SupWire (X i) (Y i) (D i)) :
    (tensorSupEquiv (X := fun i ↦ fun j' ↦ X i (τ i j')) (Y := Y) D).symm
        ⟨i, (reindexSupEquiv (τ i) (D i)).symm w⟩ =
      (reindexSupEquiv (Y := fun p : Σ k, J k ↦ X p.1 p.2)
        (_root_.Equiv.sigmaCongrRight τ) (Σ k, D k)).symm
        ((tensorSupEquiv (X := X) (Y := Y) D).symm ⟨i, w⟩) := by
  rcases w with y_in | (⟨j, b⟩ | d)
  · erw [reindexSupEquiv_symm_inl, tensorSupEquiv_symm_inl]
  · obtain ⟨j', rfl⟩ := (τ i).surjective j
    erw [reindexSupEquiv_symm_inr, reindexInSupEquiv_symm_inl_eq (Y := X i) (τ i) (D i) j' b,
      tensorSupEquiv_symm_inr, tensorInSupEquiv_symm_inl, tensorSupEquiv_symm_inr,
      tensorInSupEquiv_symm_inl, reindexSupEquiv_symm_inr,
      reindexInSupEquiv_symm_inl_eq (Y := fun p : Σ k, J k ↦ X p.1 p.2)
        (_root_.Equiv.sigmaCongrRight τ) (Σ k, D k) ⟨i, j'⟩ b]
    rfl
  · rfl

/-- Reindexing commutes strictly with tensor products of wiring diagram representatives. -/
lemma WiringDiagramRep.tensor_reindex
    {I : Type} [Finite I] {J J' : I → Type} [∀ i, Finite (J i)] [∀ i, Finite (J' i)]
    {Y : I → BlackBox.{u}} {X : (i : I) → J i → BlackBox.{u}}
    (τ : (i : I) → J' i ≃ J i) (φ : ∀ i, WiringDiagramRep (X i) (Y i)) :
    WiringDiagramRep.tensor (fun i ↦ (φ i).reindex (τ i)) =
      (WiringDiagramRep.tensor φ).reindex (_root_.Equiv.sigmaCongrRight τ) := by
  refine wdRep_ext_sameDelay rfl HEq.rfl (heq_of_eq (funext fun d ↦ ?_))
  rcases d with ⟨i, y⟩ | (⟨⟨i, j'⟩, a⟩ | ⟨i, dφ⟩)
  · erw [WiringDiagramRep.tensor_s_inl, WiringDiagramRep.reindex_s, reindexDemEquiv_inl,
      WiringDiagramRep.reindex_s, reindexDemEquiv_inl, WiringDiagramRep.tensor_s_inl]
    exact tensorSupEquiv_symm_reindex_aux τ (fun k ↦ (φ k).Delay) i ((φ i).s (.inl y))
  · erw [WiringDiagramRep.tensor_s_inr_inl, WiringDiagramRep.reindex_s, reindexDemEquiv_inr,
      reindexInDemEquiv_inl, WiringDiagramRep.reindex_s, reindexDemEquiv_inr,
      reindexInDemEquiv_inl, WiringDiagramRep.tensor_s_inr_inl]
    exact tensorSupEquiv_symm_reindex_aux τ (fun k ↦ (φ k).Delay) i
      ((φ i).s (.inr (.inl ⟨τ i j', a⟩)))
  · erw [WiringDiagramRep.tensor_s_inr_inr, WiringDiagramRep.reindex_s, reindexDemEquiv_inr,
      reindexInDemEquiv_inr, WiringDiagramRep.reindex_s, reindexDemEquiv_inr,
      reindexInDemEquiv_inr, WiringDiagramRep.tensor_s_inr_inr]
    exact tensorSupEquiv_symm_reindex_aux τ (fun k ↦ (φ k).Delay) i ((φ i).s (.inr (.inr dφ)))

/-- Inner equivariance of operadic composition in `𝒲` along `τ : (i : I) → J' i ≃ J i`. -/
theorem WiringDiagram.comp_reindex
    {I : Type} [Finite I] {J J' : I → Type} [∀ i, Finite (J i)] [∀ i, Finite (J' i)]
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {X : (i : I) → J i → BlackBox.{u}}
    (τ : (i : I) → J' i ≃ J i) (θ : WiringDiagram Y Z) (φ : ∀ i, WiringDiagram (X i) (Y i)) :
    comp θ (fun i ↦ WiringDiagram.reindex (τ i) (φ i)) =
      WiringDiagram.reindex (_root_.Equiv.sigmaCongrRight τ) (comp θ φ) := by
  induction θ using WiringDiagram.ind with
  | h θr =>
    choose φr hφ using fun i ↦ Quotient.exists_rep (φ i)
    have hφ' : φ = fun i ↦ WiringDiagram.mk (φr i) := funext fun i ↦ (hφ i).symm
    rw [hφ']
    have hre : (fun i ↦ WiringDiagram.reindex (τ i) (WiringDiagram.mk (φr i))) =
        fun i ↦ WiringDiagram.mk ((φr i).reindex (τ i)) := rfl
    rw [hre, comp_mk, comp_mk, WiringDiagram.reindex_mk]
    apply congrArg WiringDiagram.mk
    rw [WiringDiagramRep.tensor_reindex]
    exact compTensorRep_reindex_inner (_root_.Equiv.sigmaCongrRight τ) θr
      (WiringDiagramRep.tensor φr)

end Equivariance

section OperadInstance

/-- Coordinate-free symmetric multicategory (operad) `𝒲` of black boxes and temporal wiring
diagrams (`SymmetricMulticategory.{u + 1, u + 1} BlackBox.{u}`). -/
noncomputable instance instSymmetricMulticategoryBlackBox :
    CategoryTheory.SymmetricMulticategory.{u + 1, u + 1} BlackBox.{u} where
  Multihom := WiringDiagram
  id := WiringDiagram.id
  reindex := WiringDiagram.reindex
  comp := comp
  reindex_refl := WiringDiagram.reindex_refl
  reindex_trans := WiringDiagram.reindex_trans
  comp_assoc := WiringDiagram.comp_assoc
  id_comp := WiringDiagram.id_comp
  comp_id := WiringDiagram.comp_id
  reindex_comp := WiringDiagram.reindex_comp
  comp_reindex := WiringDiagram.comp_reindex

/-- Multimorphism sets in `BlackBox.{u}` are temporal wiring diagrams `WiringDiagram Y Z`. -/
lemma wd_multihom_eq {I : Type} [Finite I] (Y : I → BlackBox.{u}) (Z : BlackBox.{u}) :
    CategoryTheory.SymmetricMulticategory.Multihom Y Z = WiringDiagram Y Z := rfl

/-- The unary identity multimorphism in `BlackBox.{u}` is `WiringDiagram.id Z`. -/
lemma wd_id_eq (Z : BlackBox.{u}) :
    CategoryTheory.SymmetricMulticategory.id Z = WiringDiagram.id Z := rfl

/-- Contravariant reindexing in `BlackBox.{u}` is `WiringDiagram.reindex`. -/
lemma wd_reindex_eq {I I' : Type} [Finite I] [Finite I']
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I) (θ : WiringDiagram Y Z) :
    CategoryTheory.SymmetricMulticategory.reindex (X := Y) (Y := Z) e θ =
      WiringDiagram.reindex e θ := rfl

/-- Simultaneous operadic composition in `BlackBox.{u}` is `comp`. -/
lemma wd_comp_eq {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {X : (i : I) → J i → BlackBox.{u}}
    (ψ : WiringDiagram Y Z) (φ : ∀ i, WiringDiagram (X i) (Y i)) :
    CategoryTheory.SymmetricMulticategory.comp (Y := Y) (Z := Z) (X := X) ψ φ = comp ψ φ := rfl

/-- Map-indexed operadic composition in `𝒲` along `t : M → N` (Announcement 2.2.8). -/
noncomputable def wdCompAlong {M N : Type} [Finite M] [Finite N] (t : M → N)
    {Z : BlackBox.{u}} {Y : N → BlackBox.{u}} {X : M → BlackBox.{u}}
    (ψ : WiringDiagram Y Z)
    (φ : ∀ i : N, WiringDiagram (fun m : { m : M // t m = i } ↦ X m.1) (Y i)) :
    WiringDiagram X Z :=
  operadCompAlong (C := BlackBox.{u}) t ψ φ

/-- Definitional expansion of `wdCompAlong`. -/
lemma wdCompAlong_def {M N : Type} [Finite M] [Finite N] (t : M → N)
    {Z : BlackBox.{u}} {Y : N → BlackBox.{u}} {X : M → BlackBox.{u}}
    (ψ : WiringDiagram Y Z)
    (φ : ∀ i : N, WiringDiagram (fun m : { m : M // t m = i } ↦ X m.1) (Y i)) :
    wdCompAlong t ψ φ = operadCompAlong (C := BlackBox.{u}) t ψ φ := rfl

/-- Left identity law for map-indexed composition `wdCompAlong` in `𝒲`. -/
theorem wdCompAlong_id_left {M : Type} [Finite M] {X : M → BlackBox.{u}} {Z : BlackBox.{u}}
    (φ : WiringDiagram X Z) :
    wdCompAlong (fun _ : M ↦ PUnit.unit) (WiringDiagram.id Z)
      (fun _ ↦ SymmetricMulticategory.congrProfile
        (funext fun m ↦ congrArg X (fiberPUnitEquiv_apply m))
        (WiringDiagram.reindex (fiberPUnitEquiv M) φ)) = φ := by
  rw [wdCompAlong_def, ← wd_id_eq, ← wd_reindex_eq]
  exact operadCompAlong_id_left (C := BlackBox.{u}) φ

/-- Right identity law for map-indexed composition `wdCompAlong` in `𝒲`. -/
@[simp]
theorem wdCompAlong_id_right {N : Type} [Finite N] {Y : N → BlackBox.{u}} {Z : BlackBox.{u}}
    (ψ : WiringDiagram Y Z) :
    wdCompAlong (_root_.id : N → N) ψ (fiberId (C := BlackBox.{u}) (_root_.Equiv.refl N) Y) =
      ψ :=
  operadCompAlong_id_right (C := BlackBox.{u}) ψ

/-- Associativity law for map-indexed composition `wdCompAlong` in `𝒲`. -/
theorem wdCompAlong_assoc {M N P : Type} [Finite M] [Finite N] [Finite P]
    (s : M → N) (t : N → P) {Z : BlackBox.{u}} {Y : P → BlackBox.{u}}
    {X : N → BlackBox.{u}} {W : M → BlackBox.{u}}
    (θ : WiringDiagram Y Z)
    (φ : ∀ i : P, WiringDiagram (fun j : { j : N // t j = i } ↦ X j.1) (Y i))
    (ψ : ∀ k : N, WiringDiagram (fun m : { m : M // s m = k } ↦ W m.1) (X k)) :
    wdCompAlong s (wdCompAlong t θ φ) ψ =
      wdCompAlong (t ∘ s) θ fun i ↦
        wdCompAlong (sFiber t s i) (φ i) fun j ↦
          WiringDiagram.reindex (doubleFiberEquiv t s i j) (ψ j.1) := by
  have hre : ∀ (i : P) (j : { j : N // t j = i }),
      WiringDiagram.reindex (doubleFiberEquiv t s i j) (ψ j.1) =
        CategoryTheory.SymmetricMulticategory.reindex (C := BlackBox.{u})
          (doubleFiberEquiv t s i j) (ψ j.1) := fun _ _ ↦ rfl
  simp only [wdCompAlong_def, hre]
  exact operadCompAlong_assoc (C := BlackBox.{u}) s t θ φ ψ

end OperadInstance

section UnderlyingCategoryBridge

/-- Morphisms in `UnderlyingCat BlackBox.{u}` are unary wiring diagrams `WiringDiagram₁`. -/
lemma underlyingCat_hom_eq (X Y : CategoryTheory.UnderlyingCat BlackBox.{u}) :
    (X ⟶ Y) = WiringDiagram₁ X.as Y.as := rfl

/-- Identity morphisms in `UnderlyingCat BlackBox.{u}` are `WiringDiagram.id`. -/
lemma underlyingCat_id_eq (X : CategoryTheory.UnderlyingCat BlackBox.{u}) :
    𝟙 X = WiringDiagram.id X.as := rfl

/-- Unary composition `comp₁ ψ φ` agrees definitionally with categorical composition `φ ≫ ψ` in
`UnderlyingCat BlackBox.{u}`. -/
lemma comp₁_eq_underlying {X Y Z : BlackBox.{u}}
    (ψ : WiringDiagram₁ Y Z) (φ : WiringDiagram₁ X Y) :
    comp₁ ψ φ =
      (φ ≫ ψ : (⟨X⟩ : CategoryTheory.UnderlyingCat BlackBox.{u}) ⟶ ⟨Z⟩) := rfl

/-- Left identity law for unary wiring-diagram composition `comp₁`. -/
@[simp]
theorem comp₁_id_left {X Y : BlackBox.{u}} (φ : WiringDiagram₁ X Y) :
    comp₁ (WiringDiagram.id Y) φ = φ :=
  Category.comp_id (X := (⟨X⟩ : CategoryTheory.UnderlyingCat BlackBox.{u})) (Y := ⟨Y⟩) φ

/-- Right identity law for unary wiring-diagram composition `comp₁`. -/
@[simp]
theorem comp₁_id_right {X Y : BlackBox.{u}} (φ : WiringDiagram₁ X Y) :
    comp₁ φ (WiringDiagram.id X) = φ :=
  Category.id_comp (X := (⟨X⟩ : CategoryTheory.UnderlyingCat BlackBox.{u})) (Y := ⟨Y⟩) φ

/-- Associativity law for unary wiring-diagram composition `comp₁`. -/
theorem comp₁_assoc {W X Y Z : BlackBox.{u}}
    (χ : WiringDiagram₁ Y Z) (ψ : WiringDiagram₁ X Y) (φ : WiringDiagram₁ W X) :
    comp₁ (comp₁ χ ψ) φ = comp₁ χ (comp₁ ψ φ) :=
  (Category.assoc (W := (⟨W⟩ : CategoryTheory.UnderlyingCat BlackBox.{u}))
    (X := ⟨X⟩) (Y := ⟨Y⟩) (Z := ⟨Z⟩) φ ψ χ).symm

/-- The composite Fibonacci diagram `fibOmega` is `fibPhi ≫ fibPsi` in
`UnderlyingCat BlackBox.{0}`. -/
lemma fibOmega_eq_underlying :
    fibOmega = (fibPhi ≫ fibPsi : (⟨fibX⟩ : CategoryTheory.UnderlyingCat BlackBox.{0}) ⟶
      ⟨fibZ⟩) := rfl

/-- Sanity check on the Fibonacci running example: both associative parenthesizations with
`WiringDiagram.id fibZ` evaluate to `WiringDiagram.mk fibOmegaRep`. -/
theorem fibOmega_assoc_sanity :
    comp₁ (comp₁ (WiringDiagram.id fibZ) fibPsi) fibPhi = WiringDiagram.mk fibOmegaRep := by
  rw [comp₁_id_left]
  exact fibOmega_eq_mk

end UnderlyingCategoryBridge

end EquivarianceAndOperadInstance

end Papers.arxiv_1307_6894
