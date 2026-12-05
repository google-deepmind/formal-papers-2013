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

public import Papers.arxiv_1307_6894.PropagatorCascade

import Mathlib.Logic.Equiv.Sum

/-!
# The Propagator Algebra over the Operad of Temporal Wiring Diagrams

Formalizes the remainder of Section 3.5 from Rupel and Spivak (`arXiv:1307.6894v1`), proving that
`Propagator` and `propagatorMap` satisfy the operadic composition law and thereby form an
operad algebra (`CategoryTheory.Multifunctor BlackBox.{u} (Type u)`) over the operad
$\mathcal{W}$ of temporal wiring diagrams under standard Lean axioms.

## Main declarations

- `yInStreamOf`, `inSupPhiOf`, `IndHypAt`, `IndHyp`: internal input/supply stream projections
  for a composite wiring diagram `compTensorRep ψ φ` and the wire-by-wire cascade induction
  hypothesis.
- `production_lemma_1`, `production_lemma_2`, `main_induction_step`, `cascade_comp_induction`:
  the two production lemmas and the three-case wire-by-wire induction establishing the
  composite internal-demand equation for all input streams.
- `propagatorRepMapOf_compTensorRep`, `propagatorMap_comp`: representative-level and quotient-level
  operadic composition laws for `propagatorMap`.
- `propagatorAlgebra`, `propagatorOperadAlgebra`, `propagatorAlgebra_map_compAlong`: the main
  theorem realizing $\mathcal{P}$ as a multifunctor / operad algebra `BlackBox.{u} → Type u`.

## Source correspondence

From `main.tex` (`arXiv:1307.6894v1`):
- Section 3.5 cascade induction hypothesis (`line 2172`): `IndHypAt`, `IndHyp`.
- Lemma 3.5.3 (`lines 2175–2215`): `production_lemma_1`.
- Lemma 3.5.4 (`lines 2217–2290`): `production_lemma_2`.
- Lemma 3.5.5 (Main Induction Step, `lines 2292–2378`): `main_induction_step`.
- Section 3.5 composition equation and final diagram chase (`lines 2149–2168, 2380–2416`):
  `cascade_comp_induction`, `propagatorRepMapOf_compTensorRep`, `propagatorMap_comp`.
- Theorem 3.5.1 (`lines 2083–2085`): `propagatorAlgebra`, `propagatorOperadAlgebra`.
-/

@[expose] public section

namespace Papers.arxiv_1307_6894

open CategoryTheory

universe u

section CompositionInduction

private lemma list_map_cp_eq {P Q : Pointed.{u}} (h₁ h₂ : P = Q) (l : List P) :
    l.map (castPointed h₁) = l.map (castPointed h₂) := rfl

private lemma list_map_cp_id {P : Pointed.{u}} (h : P = P) (l : List P) :
    l.map (castPointed h) = l :=
  (List.map_congr_left fun x _ ↦ castPointed_rfl x).trans (List.map_id l)

private lemma list_map_cp_cancel {P Q : Pointed.{u}} (h₁ : P = Q) (h₂ : Q = P) (l : List P) :
    (l.map (castPointed h₁)).map (castPointed h₂) = l := by
  subst h₁; rw [List.map_map]; exact (List.map_congr_left fun x _ ↦ by simp).trans (List.map_id l)

private lemma list_map_cp_comp {P Q R : Pointed.{u}} (h₁ : P = Q) (h₂ : Q = R) (h₃ : P = R)
    (l : List P) : (l.map (castPointed h₁)).map (castPointed h₂) = l.map (castPointed h₃) := by
  subst h₁ h₂; rw [List.map_map]; exact List.map_congr_left fun x _ ↦ by simp

private lemma list_map_cp_2_2 {P Q₁ Q₂ R : Pointed.{u}} (h₁ : P = Q₁) (h₂ : Q₁ = Q₂)
    (k₁ : P = R) (k₂ : R = Q₂) (l : List P) :
    (l.map (castPointed h₁)).map (castPointed h₂) =
      (l.map (castPointed k₁)).map (castPointed k₂) := by
  subst h₁ h₂ k₁; simp only [List.map_map]

private lemma list_map_cp_3_1 {P Q₁ Q₂ R : Pointed.{u}} (h₁ : P = Q₁) (h₂ : Q₁ = Q₂)
    (h₃ : Q₂ = R) (k : P = R) (l : List P) :
    ((l.map (castPointed h₁)).map (castPointed h₂)).map (castPointed h₃) =
      l.map (castPointed k) := by
  subst h₁ h₂ h₃; simp only [List.map_map]; exact List.map_congr_left fun x _ ↦ by simp

private lemma list_map_cp_3_2 {P Q₁ Q₂ R S : Pointed.{u}} (h₁ : P = Q₁) (h₂ : Q₁ = Q₂)
    (h₃ : Q₂ = R) (k₁ : P = S) (k₂ : S = R) (l : List P) :
    ((l.map (castPointed h₁)).map (castPointed h₂)).map (castPointed h₃) =
      (l.map (castPointed k₁)).map (castPointed k₂) := by
  subst h₁ h₂ h₃ k₁; simp only [List.map_map]; exact List.map_congr_left fun x _ ↦ by simp

private lemma list_map_cp_3_3 {P Q₁ Q₂ R S₁ S₂ : Pointed.{u}} (h₁ : P = Q₁) (h₂ : Q₁ = Q₂)
    (h₃ : Q₂ = R) (k₁ : P = S₁) (k₂ : S₁ = S₂) (k₃ : S₂ = R) (l : List P) :
    ((l.map (castPointed h₁)).map (castPointed h₂)).map (castPointed h₃) =
      ((l.map (castPointed k₁)).map (castPointed k₂)).map (castPointed k₃) := by
  subst h₁ h₂ h₃ k₁ k₂; simp only [List.map_map]

private lemma list_map_cp_4_1 {P Q₁ Q₂ Q₃ R : Pointed.{u}} (h₁ : P = Q₁) (h₂ : Q₁ = Q₂)
    (h₃ : Q₂ = Q₃) (h₄ : Q₃ = R) (k : P = R) (l : List P) :
    (((l.map (castPointed h₁)).map (castPointed h₂)).map (castPointed h₃)).map
        (castPointed h₄) = l.map (castPointed k) := by
  subst h₁ h₂ h₃ h₄; simp only [List.map_map]; exact List.map_congr_left fun x _ ↦ by simp

private lemma list_map_vsetProd_ext {α β : Type*} {W : Type} {v : W → Pointed.{u}}
    (f₁ : α → vsetProd v) (f₂ : β → vsetProd v) {l₁ : List α} {l₂ : List β}
    (hlen : l₁.length = l₂.length)
    (hw : ∀ w : W, l₁.map (fun x ↦ f₁ x w) = l₂.map (fun x ↦ f₂ x w)) :
    l₁.map f₁ = l₂.map f₂ :=
  list_vsetProd_ext (by simp [hlen]) fun w ↦ by
    rw [wireProj_def, wireProj_def, List.map_map, List.map_map]; exact hw w

private lemma wireProj_shuttleIn_eq {I : Type} [Finite I] {Y : I → BlackBox.{u}}
    {Z : BlackBox.{u}} (r : WiringDiagramRep Y Z) {w : InDemWire Y r.Delay}
    {w' : SupWire Y Z r.Delay} (hw : r.s (.inr w) = w')
    (c : List (vsetProd (supVset Y Z r.vsetDelay)))
    (hv : supVset Y Z r.vsetDelay w' = inDemVset Y r.vsetDelay w) :
    wireProj w (shuttleIn r c) = (wireProj w' c).map (castPointed hv) := by
  rw [wireProj_shuttleIn, wireProj_congr hw]
  exact list_map_cp_comp _ _ hv _

section WireAndStreamHelpers

variable {K I : Type} [Finite K] [Finite I]
variable {X : K → BlackBox.{u}} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}

/-- Supplier formula of `compTensorRep ψ φ` on an embedded internal demand wire
`mapInDemWire Sum.inl j`. -/
lemma compTensorRep_s_inr_mapInDemWire
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (j : InDemWire X φ.Delay) :
    (compTensorRep ψ φ).s (.inr (mapInDemWire Sum.inl j)) = pushoutH φ ψ (φ.s (.inr j)) := by
  cases j with
  | inl x => exact compTensorRep_s_inr_inl ψ φ x
  | inr d => exact compTensorRep_s_inr_inr_inl ψ φ d

/-- Pointed value-set compatibility of embedding `InSupWire X φ.Delay` into the total supply
wires of `compTensorRep ψ φ` via `Sum.inl`. -/
lemma supVset_compTensorRep_inr_mapInSupWire
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (w : InSupWire X φ.Delay) :
    supVset X Z (compTensorRep ψ φ).vsetDelay (.inr (mapInSupWire Sum.inl w)) =
      supVset X (BlackBox.tensor Y) φ.vsetDelay (.inr w) :=
  (supVset_inr X Z _ _).trans <|
    (inSupVset_mapInSupWire φ.vsetDelay (compTensorRep ψ φ).vsetDelay Sum.inl
      (fun _ ↦ rfl) w).trans (supVset_inr X (BlackBox.tensor Y) _ _).symm

/-- Internal `Y`-input stream `π_{in(Y)} (S'_ψ (C_{ψ, P(φ)(f)}(l)))` flowing into `φ`. -/
def yInStreamOf (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset)) :
    List (vsetProd (BlackBox.tensor Y).inpVset) :=
  (shuttleIn ψ (cascadeOf ψ (propagatorRepMapOf φ f) l)).map
    (fun x (p : Σ i : I, (Y i).inp) ↦ x (.inl p))

/-- Definitional expansion of `yInStreamOf`. -/
lemma yInStreamOf_def (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset)) :
    yInStreamOf φ ψ f l =
      (shuttleIn ψ (cascadeOf ψ (propagatorRepMapOf φ f) l)).map
        (fun x (p : Σ i : I, (Y i).inp) ↦ x (.inl p)) := rfl

/-- Evaluating `yInStreamOf` on the empty list gives the empty list. -/
@[simp] theorem yInStreamOf_nil (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (f : Propagator (BlackBox.tensor X)) :
    yInStreamOf φ ψ f [] = [] := by
  erw [yInStreamOf_def, cascadeOf_nil, HistoricalProp.apply_nil_of_zero, List.map_nil]; rfl

/-- `yInStreamOf` preserves list length. -/
@[simp] theorem yInStreamOf_length (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (f : Propagator (BlackBox.tensor X))
    (l : List (vsetProd Z.inpVset)) :
    (yInStreamOf φ ψ f l).length = l.length := by
  erw [yInStreamOf_def, List.length_map, (shuttleIn ψ).apply_length,
    (cascadeOf ψ (propagatorRepMapOf φ f)).apply_length]; rfl

/-- `yInStreamOf` commutes with `List.dropLast`. -/
@[simp] theorem yInStreamOf_dropLast (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (f : Propagator (BlackBox.tensor X))
    (l : List (vsetProd Z.inpVset)) :
    (yInStreamOf φ ψ f l).dropLast = yInStreamOf φ ψ f l.dropLast := by
  erw [yInStreamOf_def, ← List.map_dropLast, (shuttleIn ψ).dropLast_eq_of_zero,
    (cascadeOf ψ (propagatorRepMapOf φ f)).dropLast_eq_of_zero]
  rfl

/-- Wire projection of `yInStreamOf` onto `p : (BlackBox.tensor Y).inp` recovers the `.inl p`
projection of `shuttleIn ψ (cascadeOf ψ (propagatorRepMapOf φ f) l)`. -/
@[simp] theorem wireProj_yInStreamOf (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (f : Propagator (BlackBox.tensor X))
    (p : (BlackBox.tensor Y).inp) (l : List (vsetProd Z.inpVset)) :
    wireProj p (yInStreamOf φ ψ f l) =
      wireProj (.inl p) (shuttleIn ψ (cascadeOf ψ (propagatorRepMapOf φ f) l)) := by
  erw [yInStreamOf_def, wireProj_map_list, wireProj_def]; rfl

/-- Internal-supply stream `π_{InSup_φ} (C_{ω,f}(l))` extracted from the composite cascade. -/
def inSupPhiOf (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset)) :
    List (vsetProd (inSupVset X φ.vsetDelay)) :=
  (cascadeOf (compTensorRep ψ φ) f l).map fun u (w : InSupWire X φ.Delay) ↦
    match w with
    | .inl p => u (.inr (.inl p))
    | .inr dφ => u (.inr (.inr (.inl dφ)))

/-- Definitional expansion of `inSupPhiOf`. -/
lemma inSupPhiOf_def (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset)) :
    inSupPhiOf φ ψ f l =
      (cascadeOf (compTensorRep ψ φ) f l).map fun u (w : InSupWire X φ.Delay) ↦
        match w with
        | .inl p => u (.inr (.inl p))
        | .inr dφ => u (.inr (.inr (.inl dφ))) := rfl

/-- Evaluating `inSupPhiOf` on the empty list gives the empty list. -/
@[simp] theorem inSupPhiOf_nil (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (f : Propagator (BlackBox.tensor X)) :
    inSupPhiOf φ ψ f [] = [] := by
  rw [inSupPhiOf_def, cascadeOf_nil, List.map_nil]

/-- `inSupPhiOf` preserves list length. -/
@[simp] theorem inSupPhiOf_length (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (f : Propagator (BlackBox.tensor X))
    (l : List (vsetProd Z.inpVset)) :
    (inSupPhiOf φ ψ f l).length = l.length := by
  rw [inSupPhiOf_def, List.length_map, (cascadeOf (compTensorRep ψ φ) f).apply_length,
    Nat.add_zero]

/-- Wire projection of `inSupPhiOf` onto an interior black-box output wire `.inl p`. -/
@[simp] theorem wireProj_inSupPhiOf_inl (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (f : Propagator (BlackBox.tensor X))
    (p : Σ k : K, (X k).outp) (l : List (vsetProd Z.inpVset)) :
    wireProj (.inl p : InSupWire X φ.Delay) (inSupPhiOf φ ψ f l) =
      wireProj (.inr (.inl p) : SupWire X Z (compTensorRep ψ φ).Delay)
        (cascadeOf (compTensorRep ψ φ) f l) := by
  erw [inSupPhiOf_def, wireProj_map_list, wireProj_def]; rfl

/-- Wire projection of `inSupPhiOf` onto a delay wire `.inr dφ` of `φ`. -/
@[simp] theorem wireProj_inSupPhiOf_inr (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (f : Propagator (BlackBox.tensor X))
    (dφ : φ.Delay) (l : List (vsetProd Z.inpVset)) :
    wireProj (.inr dφ : InSupWire X φ.Delay) (inSupPhiOf φ ψ f l) =
      wireProj (.inr (.inr (.inl dφ)) : SupWire X Z (compTensorRep ψ φ).Delay)
        (cascadeOf (compTensorRep ψ φ) f l) := by
  erw [inSupPhiOf_def, wireProj_map_list, wireProj_def]; rfl

/-- General wire projection of `inSupPhiOf` onto any `w : InSupWire X φ.Delay`. -/
theorem wireProj_inSupPhiOf (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (f : Propagator (BlackBox.tensor X))
    (w : InSupWire X φ.Delay) (l : List (vsetProd Z.inpVset)) :
    wireProj w (inSupPhiOf φ ψ f l) =
      (wireProj (.inr (mapInSupWire Sum.inl w)) (cascadeOf (compTensorRep ψ φ) f l)).map
        (castPointed (supVset_compTensorRep_inr_mapInSupWire φ ψ w)) := by
  cases w with
  | inl p =>
    erw [wireProj_inSupPhiOf_inl,
      wireProj_congr (congrArg
        (Sum.inr : InSupWire X (compTensorRep ψ φ).Delay → SupWire X Z (compTensorRep ψ φ).Delay)
        (mapInSupWire_inl Sum.inl p)),
      list_map_cp_comp _ _ (supVset_compTensorRep_inr_mapInSupWire φ ψ (.inl p)),
      list_map_cp_id]
  | inr dφ =>
    erw [wireProj_inSupPhiOf_inr,
      wireProj_congr (congrArg
        (Sum.inr : InSupWire X (compTensorRep ψ φ).Delay → SupWire X Z (compTensorRep ψ φ).Delay)
        (mapInSupWire_inr Sum.inl dφ)),
      list_map_cp_comp _ _ (supVset_compTensorRep_inr_mapInSupWire φ ψ (.inr dφ)),
      list_map_cp_id]

end WireAndStreamHelpers

section InductionHypothesis

variable {K I : Type} [Finite K] [Finite I]
variable {X : K → BlackBox.{u}} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}

/-- Wire-by-wire induction hypothesis at input list `l` asserting agreement of internal demand
streams `S'_{ψ ∘ φ}(C_{ψ ∘ φ, f}(l))` and `((S'_φ × id) ∘ (C_{φ,f} × id) ∘ S'_ψ ∘ C_{ψ,g})(l)`
on every wire of `InDemWire X (φ.Delay ⊕ ψ.Delay)`. -/
def IndHypAt (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset)) : Prop :=
  (∀ p : Σ k : K, (X k).inp,
    wireProj (.inl p) (shuttleIn (compTensorRep ψ φ) (cascadeOf (compTensorRep ψ φ) f l)) =
      wireProj (.inl p) (shuttleIn φ (cascadeOf φ f (yInStreamOf φ ψ f l)))) ∧
  (∀ dφ : φ.Delay,
    wireProj (.inr (.inl dφ))
        (shuttleIn (compTensorRep ψ φ) (cascadeOf (compTensorRep ψ φ) f l)) =
      wireProj (.inr dφ) (shuttleIn φ (cascadeOf φ f (yInStreamOf φ ψ f l)))) ∧
  (∀ dψ : ψ.Delay,
    wireProj (.inr (.inr dψ))
        (shuttleIn (compTensorRep ψ φ) (cascadeOf (compTensorRep ψ φ) f l)) =
      wireProj (.inr dψ) (shuttleIn ψ (cascadeOf ψ (propagatorRepMapOf φ f) l)))

/-- Definitional expansion of `IndHypAt`. -/
lemma IndHypAt_def (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset)) :
    IndHypAt φ ψ f l ↔
      (∀ p : Σ k : K, (X k).inp,
        wireProj (.inl p) (shuttleIn (compTensorRep ψ φ) (cascadeOf (compTensorRep ψ φ) f l)) =
          wireProj (.inl p) (shuttleIn φ (cascadeOf φ f (yInStreamOf φ ψ f l)))) ∧
      (∀ dφ : φ.Delay,
        wireProj (.inr (.inl dφ))
            (shuttleIn (compTensorRep ψ φ) (cascadeOf (compTensorRep ψ φ) f l)) =
          wireProj (.inr dφ) (shuttleIn φ (cascadeOf φ f (yInStreamOf φ ψ f l)))) ∧
      (∀ dψ : ψ.Delay,
        wireProj (.inr (.inr dψ))
            (shuttleIn (compTensorRep ψ φ) (cascadeOf (compTensorRep ψ φ) f l)) =
          wireProj (.inr dψ) (shuttleIn ψ (cascadeOf ψ (propagatorRepMapOf φ f) l))) :=
  Iff.rfl

/-- Bounded-length induction hypothesis `IndHyp φ ψ f t`: `IndHypAt φ ψ f l` holds for all
input lists `l` of length at most `t`. -/
def IndHyp (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (t : ℕ) : Prop :=
  ∀ l : List (vsetProd Z.inpVset), l.length ≤ t → IndHypAt φ ψ f l

/-- Definitional expansion of `IndHyp`. -/
lemma IndHyp_def (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (t : ℕ) :
    IndHyp φ ψ f t ↔ ∀ l : List (vsetProd Z.inpVset), l.length ≤ t → IndHypAt φ ψ f l :=
  Iff.rfl

/-- Base case of the induction hypothesis on the empty input list `[]`. -/
theorem IndHypAt_nil (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) : IndHypAt φ ψ f [] := by
  refine ⟨fun p ↦ ?_, fun dφ ↦ ?_, fun dψ ↦ ?_⟩
  · erw [cascadeOf_nil, yInStreamOf_nil, cascadeOf_nil, HistoricalProp.apply_nil_of_zero,
      HistoricalProp.apply_nil_of_zero]; rfl
  · erw [cascadeOf_nil, yInStreamOf_nil, cascadeOf_nil, HistoricalProp.apply_nil_of_zero,
      HistoricalProp.apply_nil_of_zero]; rfl
  · erw [cascadeOf_nil, cascadeOf_nil, HistoricalProp.apply_nil_of_zero,
      HistoricalProp.apply_nil_of_zero]; rfl

private lemma IndHypAt.evalPropOf_eq {φ : WiringDiagramRep X (BlackBox.tensor Y)}
    {ψ : WiringDiagramRep Y Z} {f : Propagator (BlackBox.tensor X)}
    {m : List (vsetProd Z.inpVset)} (h : IndHypAt φ ψ f m) (w : InSupWire X φ.Delay) :
    wireProj (mapInSupWire Sum.inl w)
        (evalPropOf (compTensorRep ψ φ) f
          (shuttleIn (compTensorRep ψ φ) (cascadeOf (compTensorRep ψ φ) f m))) =
      (wireProj w (evalPropOf φ f (shuttleIn φ (cascadeOf φ f (yInStreamOf φ ψ f m))))).map
        (castPointed (inSupVset_mapInSupWire φ.vsetDelay (compTensorRep ψ φ).vsetDelay
          Sum.inl (fun _ ↦ rfl) w).symm) := by
  cases w with
  | inl p =>
    erw [wireProj_congr (mapInSupWire_inl Sum.inl p), wireProj_evalPropOf_inl,
      wireProj_evalPropOf_inl]
    have hin : ((shuttleIn (compTensorRep ψ φ) (cascadeOf (compTensorRep ψ φ) f m)).map
          (fun x q ↦ x (.inl q)) : List (vsetProd (BlackBox.tensor X).inpVset)) =
        (shuttleIn φ (cascadeOf φ f (yInStreamOf φ ψ f m))).map (fun x q ↦ x (.inl q)) := by
      refine list_map_vsetProd_ext _ _ ?_ fun q ↦ ?_
      · rw [(shuttleIn (compTensorRep ψ φ)).apply_length,
          (cascadeOf (compTensorRep ψ φ) f).apply_length, (shuttleIn φ).apply_length,
          (cascadeOf φ f).apply_length, yInStreamOf_length]
      · exact h.1 q
    rw [hin]
    exact list_map_cp_eq _ _ _
  | inr dφ =>
    erw [wireProj_congr (mapInSupWire_inr Sum.inl dφ), wireProj_evalPropOf_inr,
      wireProj_evalPropOf_inr]
    have hdel : delayProp 1 ((compTensorRep ψ φ).vsetDelay (.inl dφ))
          (wireProj (.inr (.inl dφ) : InDemWire X (compTensorRep ψ φ).Delay)
            (shuttleIn (compTensorRep ψ φ) (cascadeOf (compTensorRep ψ φ) f m))) =
        delayProp 1 (φ.vsetDelay dφ)
          (wireProj (.inr dφ : InDemWire X φ.Delay)
            (shuttleIn φ (cascadeOf φ f (yInStreamOf φ ψ f m)))) :=
      congrArg (delayProp 1 (φ.vsetDelay dφ)) (h.2.1 dφ)
    rw [hdel]
    exact list_map_cp_eq _ _ _

end InductionHypothesis

section ProductionLemmasAndInduction

variable {K I : Type} [Finite K] [Finite I]
variable {X : K → BlackBox.{u}} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}

/-- First production lemma: assuming the induction hypothesis at `l.dropLast`, the cascade
`C_{ψ, P(φ)(f)}(l)` agrees wire-by-wire with `(id × S''_φ × id) (C_{ψ ∘ φ, f}(l))`. -/
theorem production_lemma_1
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset))
    (h_dl : IndHypAt φ ψ f l.dropLast) :
    (∀ zIn : Z.inp,
      wireProj (.inl zIn) (cascadeOf ψ (propagatorRepMapOf φ f) l) =
        wireProj (.inl zIn) (cascadeOf (compTensorRep ψ φ) f l)) ∧
    (∀ yOut : (BlackBox.tensor Y).outp,
      wireProj (.inr (.inl yOut)) (cascadeOf ψ (propagatorRepMapOf φ f) l) =
        wireProj yOut (shuttleOut φ (inSupPhiOf φ ψ f l))) ∧
    (∀ dψ : ψ.Delay,
      wireProj (.inr (.inr dψ)) (cascadeOf ψ (propagatorRepMapOf φ f) l) =
        wireProj (.inr (.inr (.inr dψ))) (cascadeOf (compTensorRep ψ φ) f l)) := by
  refine ⟨fun zIn ↦ ?_, fun yOut ↦ ?_, fun dψ ↦ ?_⟩
  · erw [wireProj_cascadeOf_inl, wireProj_cascadeOf_inl]
  · cases l with
    | nil =>
      erw [cascadeOf_nil, inSupPhiOf_nil, HistoricalProp.apply_nil_of_zero]; rfl
    | cons a as =>
      have hl : 1 ≤ (a :: as).length := Nat.succ_le_succ (Nat.zero_le as.length)
      erw [wireProj_cascadeOf_inr_pos ψ (propagatorRepMapOf φ f) (.inl yOut) hl,
        wireProj_evalPropOf_inl, ← yInStreamOf_def, wireProj_propagatorRepMapOf,
        wireProj_shuttleOut, wireProj_inSupPhiOf,
        wireProj_cascadeOf_inr_pos (compTensorRep ψ φ) f _ hl, h_dl.evalPropOf_eq]
      exact (list_map_cp_3_1 _ _ _ _ _).symm
  · cases l with
    | nil =>
      erw [cascadeOf_nil, cascadeOf_nil]; rfl
    | cons a as =>
      have hl : 1 ≤ (a :: as).length := Nat.succ_le_succ (Nat.zero_le as.length)
      erw [wireProj_cascadeOf_inr_pos ψ (propagatorRepMapOf φ f) (.inr dψ) hl,
        wireProj_cascadeOf_inr_pos (compTensorRep ψ φ) f (.inr (.inr dψ)) hl,
        wireProj_evalPropOf_inr, wireProj_evalPropOf_inr]
      exact congrArg (delayProp 1 (ψ.vsetDelay dψ)) (h_dl.2.2 dψ).symm

/-- Second production lemma: assuming the induction hypothesis at `l.dropLast`, the `InSup_φ`
coordinate projection of `C_{ψ ∘ φ, f}(l)` equals the `InSup_φ` coordinate projection of
`C_{φ, f} (π_{in(Y)} (S'_ψ (C_{ψ, P(φ)(f)}(l))))`. -/
theorem production_lemma_2
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset))
    (h_dl : IndHypAt φ ψ f l.dropLast) (w : InSupWire X φ.Delay) :
    wireProj (.inr (mapInSupWire Sum.inl w)) (cascadeOf (compTensorRep ψ φ) f l) =
      (wireProj (.inr w) (cascadeOf φ f (yInStreamOf φ ψ f l))).map
        (castPointed (supVset_compTensorRep_inr_mapInSupWire φ ψ w).symm) := by
  cases l with
  | nil =>
    erw [cascadeOf_nil, yInStreamOf_nil, cascadeOf_nil, wireProj_nil, wireProj_nil, List.map_nil]
  | cons a as =>
    have hl : 1 ≤ (a :: as).length := Nat.succ_le_succ (Nat.zero_le as.length)
    have hylen : 1 ≤ (yInStreamOf φ ψ f (a :: as)).length := by
      rw [yInStreamOf_length]; exact hl
    erw [wireProj_cascadeOf_inr_pos (compTensorRep ψ φ) f (mapInSupWire Sum.inl w) hl,
      wireProj_cascadeOf_inr_pos φ f w hylen, yInStreamOf_dropLast, h_dl.evalPropOf_eq]
    rfl

/-- Cast-free specialization of `production_lemma_2` on an interior box output `.inl p`. -/
theorem production_lemma_2_inl
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset))
    (h_dl : IndHypAt φ ψ f l.dropLast) (p : Σ k : K, (X k).outp) :
    wireProj (.inr (.inl p)) (cascadeOf (compTensorRep ψ φ) f l) =
      wireProj (.inr (.inl p)) (cascadeOf φ f (yInStreamOf φ ψ f l)) := by
  have h := production_lemma_2 φ ψ f l h_dl (.inl p)
  erw [wireProj_congr (congrArg
    (Sum.inr : InSupWire X (compTensorRep ψ φ).Delay → SupWire X Z (compTensorRep ψ φ).Delay)
    (mapInSupWire_inl Sum.inl p))] at h
  exact (list_map_cp_id _ _).symm.trans (h.trans (list_map_cp_id _ _))

/-- Cast-free specialization of `production_lemma_2` on a delay wire `.inr dφ` of `φ`. -/
theorem production_lemma_2_inr
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset))
    (h_dl : IndHypAt φ ψ f l.dropLast) (dφ : φ.Delay) :
    wireProj (.inr (.inr (.inl dφ))) (cascadeOf (compTensorRep ψ φ) f l) =
      wireProj (.inr (.inr dφ)) (cascadeOf φ f (yInStreamOf φ ψ f l)) := by
  have h := production_lemma_2 φ ψ f l h_dl (.inr dφ)
  erw [wireProj_congr (congrArg
    (Sum.inr : InSupWire X (compTensorRep ψ φ).Delay → SupWire X Z (compTensorRep ψ φ).Delay)
    (mapInSupWire_inr Sum.inl dφ))] at h
  exact (list_map_cp_id _ _).symm.trans (h.trans (list_map_cp_id _ _))

private lemma cascadeOf_psi_wireProj_eq_pushoutF
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset))
    (h_dl : IndHypAt φ ψ f l.dropLast) (w : SupWire Y Z ψ.Delay)
    (hv : supVset X Z (compTensorRep ψ φ).vsetDelay (pushoutF φ ψ w) =
      supVset Y Z ψ.vsetDelay w) :
    wireProj w (cascadeOf ψ (propagatorRepMapOf φ f) l) =
      (wireProj (pushoutF φ ψ w) (cascadeOf (compTensorRep ψ φ) f l)).map (castPointed hv) := by
  have h1 := production_lemma_1 φ ψ f l h_dl
  rcases w with zIn | (yOut | dψ)
  · erw [wireProj_congr (pushoutF_inl φ ψ zIn), list_map_cp_comp _ _ hv, list_map_cp_id]
    exact h1.1 zIn
  · erw [h1.2.1 yOut, wireProj_shuttleOut, wireProj_inSupPhiOf,
      wireProj_congr (pushoutF_inr_inl φ ψ yOut)]
    exact list_map_cp_3_2 _ _ _ _ _ _
  · erw [wireProj_congr (pushoutF_inr_inr φ ψ dψ), list_map_cp_comp _ _ hv, list_map_cp_id]
    exact h1.2.2 dψ

private lemma main_induction_step_delayPsi
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset))
    (h_dl : IndHypAt φ ψ f l.dropLast) (dψ : ψ.Delay) :
    wireProj (.inr (.inr dψ))
        (shuttleIn (compTensorRep ψ φ) (cascadeOf (compTensorRep ψ φ) f l)) =
      wireProj (.inr dψ) (shuttleIn ψ (cascadeOf ψ (propagatorRepMapOf φ f) l)) := by
  let ω := compTensorRep ψ φ
  have hωs : ω.s (.inr (.inr (.inr dψ))) = pushoutF φ ψ (ψ.s (.inr (.inr dψ))) :=
    compTensorRep_s_inr_inr_inr ψ φ dψ
  have hvω : supVset X Z ω.vsetDelay (pushoutF φ ψ (ψ.s (.inr (.inr dψ)))) =
      inDemVset X ω.vsetDelay (.inr (.inr dψ)) := by
    have hv := (ω.vset_comp (.inr (.inr (.inr dψ)))).trans
      (demVset_inr X Z ω.vsetDelay (.inr (.inr dψ)))
    rwa [hωs] at hv
  have hvψ : supVset Y Z ψ.vsetDelay (ψ.s (.inr (.inr dψ))) =
      inDemVset Y ψ.vsetDelay (.inr dψ) :=
    (ψ.vset_comp (.inr (.inr dψ))).trans (demVset_inr Y Z ψ.vsetDelay (.inr dψ))
  have hpush : supVset X Z ω.vsetDelay (pushoutF φ ψ (ψ.s (.inr (.inr dψ)))) =
      supVset Y Z ψ.vsetDelay (ψ.s (.inr (.inr dψ))) := by
    rw [compTensorRep_vsetDelay]
    exact pushoutF_vset φ ψ (ψ.s (.inr (.inr dψ)))
  erw [wireProj_shuttleIn_eq ω hωs _ hvω,
    wireProj_shuttleIn_eq ψ (rfl : ψ.s (.inr (.inr dψ)) = _) _ hvψ,
    cascadeOf_psi_wireProj_eq_pushoutF φ ψ f l h_dl (ψ.s (.inr (.inr dψ))) hpush]
  exact (list_map_cp_comp _ _ hvω _).symm

private lemma main_induction_step_inDem_inl
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset))
    (h_dl : IndHypAt φ ψ f l.dropLast) (j : InDemWire X φ.Delay)
    (yIn : (BlackBox.tensor Y).inp) (hφ : φ.s (.inr j) = .inl yIn) :
    wireProj (mapInDemWire Sum.inl j)
        (shuttleIn (compTensorRep ψ φ) (cascadeOf (compTensorRep ψ φ) f l)) =
      (wireProj j (shuttleIn φ (cascadeOf φ f (yInStreamOf φ ψ f l)))).map
        (castPointed (inDemVset_mapInDemWire φ.vsetDelay (compTensorRep ψ φ).vsetDelay
          Sum.inl (fun _ ↦ rfl) j).symm) := by
  let ω := compTensorRep ψ φ
  have hωs : ω.s (.inr (mapInDemWire Sum.inl j)) = pushoutF φ ψ (ψ.s (.inr (.inl yIn))) :=
    (compTensorRep_s_inr_mapInDemWire ψ φ j).trans <|
      (congrArg (pushoutH φ ψ) hφ).trans (pushoutH_inl φ ψ yIn)
  have hvω : supVset X Z ω.vsetDelay (pushoutF φ ψ (ψ.s (.inr (.inl yIn)))) =
      inDemVset X ω.vsetDelay (mapInDemWire Sum.inl j) := by
    have hv := (ω.vset_comp (.inr (mapInDemWire Sum.inl j))).trans
      (demVset_inr X Z ω.vsetDelay (mapInDemWire Sum.inl j))
    rwa [hωs] at hv
  have hvφ : supVset X (BlackBox.tensor Y) φ.vsetDelay (.inl yIn) =
      inDemVset X φ.vsetDelay j := by
    have hv := (φ.vset_comp (.inr j)).trans (demVset_inr X (BlackBox.tensor Y) φ.vsetDelay j)
    rwa [hφ] at hv
  have hvψ : supVset Y Z ψ.vsetDelay (ψ.s (.inr (.inl yIn))) =
      inDemVset Y ψ.vsetDelay (.inl yIn) :=
    (ψ.vset_comp (.inr (.inl yIn))).trans (demVset_inr Y Z ψ.vsetDelay (.inl yIn))
  have hpush : supVset X Z ω.vsetDelay (pushoutF φ ψ (ψ.s (.inr (.inl yIn)))) =
      supVset Y Z ψ.vsetDelay (ψ.s (.inr (.inl yIn))) := by
    rw [compTensorRep_vsetDelay]
    exact pushoutF_vset φ ψ (ψ.s (.inr (.inl yIn)))
  erw [wireProj_shuttleIn_eq ω hωs _ hvω, wireProj_shuttleIn_eq φ hφ _ hvφ,
    wireProj_cascadeOf_inl, wireProj_yInStreamOf,
    wireProj_shuttleIn_eq ψ (rfl : ψ.s (.inr (.inl yIn)) = _) _ hvψ,
    cascadeOf_psi_wireProj_eq_pushoutF φ ψ f l h_dl (ψ.s (.inr (.inl yIn))) hpush]
  exact (list_map_cp_4_1 _ _ _ _ hvω _).symm

private lemma main_induction_step_inDem_inr
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset))
    (h_dl : IndHypAt φ ψ f l.dropLast) (j : InDemWire X φ.Delay)
    (ySup : InSupWire X φ.Delay) (hφ : φ.s (.inr j) = .inr ySup) :
    wireProj (mapInDemWire Sum.inl j)
        (shuttleIn (compTensorRep ψ φ) (cascadeOf (compTensorRep ψ φ) f l)) =
      (wireProj j (shuttleIn φ (cascadeOf φ f (yInStreamOf φ ψ f l)))).map
        (castPointed (inDemVset_mapInDemWire φ.vsetDelay (compTensorRep ψ φ).vsetDelay
          Sum.inl (fun _ ↦ rfl) j).symm) := by
  let ω := compTensorRep ψ φ
  have hωs : ω.s (.inr (mapInDemWire Sum.inl j)) = .inr (mapInSupWire Sum.inl ySup) :=
    (compTensorRep_s_inr_mapInDemWire ψ φ j).trans <|
      (congrArg (pushoutH φ ψ) hφ).trans (pushoutH_inr φ ψ ySup)
  have hvω : supVset X Z ω.vsetDelay (.inr (mapInSupWire Sum.inl ySup)) =
      inDemVset X ω.vsetDelay (mapInDemWire Sum.inl j) := by
    have hv := (ω.vset_comp (.inr (mapInDemWire Sum.inl j))).trans
      (demVset_inr X Z ω.vsetDelay (mapInDemWire Sum.inl j))
    rwa [hωs] at hv
  have hvφ : supVset X (BlackBox.tensor Y) φ.vsetDelay (.inr ySup) =
      inDemVset X φ.vsetDelay j := by
    have hv := (φ.vset_comp (.inr j)).trans (demVset_inr X (BlackBox.tensor Y) φ.vsetDelay j)
    rwa [hφ] at hv
  erw [wireProj_shuttleIn_eq ω hωs _ hvω, wireProj_shuttleIn_eq φ hφ _ hvφ,
    production_lemma_2 φ ψ f l h_dl ySup]
  exact list_map_cp_2_2 _ _ _ _ _

/-- Main induction step: assuming `IndHypAt φ ψ f l.dropLast`, the internal-demand identity
`IndHypAt φ ψ f l` holds across all three wire cases (`dψ ∈ Del(ψ)`, `j ∈ inDem(φ)` with
`s_φ(j) ∈ in(Y)`, and `j ∈ inDem(φ)` with `s_φ(j) ∈ inSup(φ)`). -/
theorem main_induction_step
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset))
    (h_dl : IndHypAt φ ψ f l.dropLast) :
    IndHypAt φ ψ f l := by
  have hInDem : ∀ j : InDemWire X φ.Delay,
      wireProj (mapInDemWire Sum.inl j)
          (shuttleIn (compTensorRep ψ φ) (cascadeOf (compTensorRep ψ φ) f l)) =
        (wireProj j (shuttleIn φ (cascadeOf φ f (yInStreamOf φ ψ f l)))).map
          (castPointed (inDemVset_mapInDemWire φ.vsetDelay (compTensorRep ψ φ).vsetDelay
            Sum.inl (fun _ ↦ rfl) j).symm) := by
    intro j
    rcases hφ : φ.s (.inr j) with yIn | ySup
    · exact main_induction_step_inDem_inl φ ψ f l h_dl j yIn hφ
    · exact main_induction_step_inDem_inr φ ψ f l h_dl j ySup hφ
  refine ⟨fun p ↦ ?_, fun dφ ↦ ?_, fun dψ ↦ main_induction_step_delayPsi φ ψ f l h_dl dψ⟩
  · have hp := hInDem (.inl p)
    erw [wireProj_congr (mapInDemWire_inl Sum.inl p)] at hp
    exact (list_map_cp_id _ _).symm.trans (hp.trans (list_map_cp_id _ _))
  · have hd := hInDem (.inr dφ)
    erw [wireProj_congr (mapInDemWire_inr Sum.inl dφ)] at hd
    exact (list_map_cp_id _ _).symm.trans (hd.trans (list_map_cp_id _ _))

/-- Global cascade induction: `IndHypAt φ ψ f l` holds for every input list
`l : List (vsetProd Z.inpVset)`. -/
theorem cascade_comp_induction
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (l : List (vsetProd Z.inpVset)) :
    IndHypAt φ ψ f l := by
  have hStrong : ∀ n (m : List (vsetProd Z.inpVset)), m.length = n → IndHypAt φ ψ f m := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m hm
      cases m with
      | nil => exact IndHypAt_nil φ ψ f
      | cons a as =>
        have hdrop : (a :: as).dropLast.length < n := by
          rw [← hm, List.length_dropLast]
          simp
        exact main_induction_step φ ψ f (a :: as) (ih _ hdrop _ rfl)
  exact hStrong l.length l rfl

/-- Bounded-length statement of the global cascade induction for every `t : ℕ`. -/
theorem cascade_comp_induction_le
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (f : Propagator (BlackBox.tensor X)) (t : ℕ) :
    IndHyp φ ψ f t :=
  fun l _ ↦ cascade_comp_induction φ ψ f l

end ProductionLemmasAndInduction

end CompositionInduction

section CompositionLaw

/-- Representative-level composition law for `propagatorRepMapOf` along `compTensorRep ψ φ`. -/
theorem propagatorRepMapOf_compTensorRep {K I : Type} [Finite K] [Finite I]
    {X : K → BlackBox.{u}} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    (ψ : WiringDiagramRep Y Z) (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (f : Propagator (BlackBox.tensor X)) :
    propagatorRepMapOf (compTensorRep ψ φ) f =
      propagatorRepMapOf ψ (propagatorRepMapOf φ f) := by
  apply propagator_wire_ext
  intro l z
  let ω := compTensorRep ψ φ
  let g := propagatorRepMapOf φ f
  have hind := cascade_comp_induction φ ψ f l
  rw [wireProj_propagatorRepMapOf, wireProj_propagatorRepMapOf]
  have hz_cases : (∃ yOut, ψ.sOut z = .inl yOut) ∨ (∃ dψ, ψ.sOut z = .inr dψ) := by
    cases h : ψ.sOut z with
    | inl yOut => exact .inl ⟨yOut, rfl⟩
    | inr dψ => exact .inr ⟨dψ, rfl⟩
  rcases hz_cases with ⟨yOut, hz⟩ | ⟨dψ, hz⟩
  · have hωOut : ω.sOut z = mapInSupWire Sum.inl (φ.sOut yOut) := by
      rw [compTensorRep_sOut, hz, pushoutFInr_inl]
    erw [wireProj_congr hωOut, hind.evalPropOf_eq, wireProj_congr hz, wireProj_evalPropOf_inl,
      ← yInStreamOf_def, wireProj_propagatorRepMapOf]
    exact list_map_cp_3_3 _ _ _ _ _ _ _
  · have hωOut : ω.sOut z = .inr (.inr dψ) := by
      rw [compTensorRep_sOut, hz, pushoutFInr_inr]; rfl
    erw [wireProj_congr hωOut, wireProj_evalPropOf_inr, wireProj_congr hz,
      wireProj_evalPropOf_inr]
    have hdel : delayProp 1 (ω.vsetDelay (.inr dψ))
          (wireProj (.inr (.inr dψ) : InDemWire X ω.Delay) (shuttleIn ω (cascadeOf ω f l))) =
        delayProp 1 (ψ.vsetDelay dψ)
          (wireProj (.inr dψ : InDemWire Y ψ.Delay) (shuttleIn ψ (cascadeOf ψ g l))) :=
      congrArg (delayProp 1 (ψ.vsetDelay dψ)) (hind.2.2 dψ)
    rw [hdel]
    exact list_map_cp_2_2 _ _ _ _ _

/-- Operadic composition law for `propagatorMap` on quotient wiring diagrams. -/
theorem propagatorMap_comp {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {X : (i : I) → J i → BlackBox.{u}}
    (ψ : WiringDiagram Y Z) (φ : ∀ i, WiringDiagram (X i) (Y i))
    (f : ∀ p : Σ i, J i, Propagator (X p.1 p.2)) :
    propagatorMap (comp ψ φ) f =
      propagatorMap ψ (fun i ↦ propagatorMap (φ i) (fun j ↦ f ⟨i, j⟩)) := by
  induction ψ using WiringDiagram.ind with
  | h rψ =>
    choose φr hφ using fun i ↦ Quotient.exists_rep (φ i)
    have hφ' : φ = fun i ↦ WiringDiagram.mk (φr i) := funext fun i ↦ (hφ i).symm
    rw [hφ', comp_mk, propagatorMap_mk, propagatorRepMap_def, propagatorRepMapOf_compTensorRep]
    have hrhs : (fun i ↦ propagatorMap (WiringDiagram.mk (φr i)) (fun j ↦ f ⟨i, j⟩)) =
        fun i ↦ propagatorRepMap (φr i) (fun j ↦ f ⟨i, j⟩) := by
      funext i
      exact propagatorMap_mk (φr i) (fun j ↦ f ⟨i, j⟩)
    rw [propagatorMap_mk, propagatorRepMap_def, hrhs, propagatorRepMap_tensor]

end CompositionLaw

section MainTheorem

/-- The propagator algebra `𝒫` realizing historical propagators and their wiring cascade as a
multifunctor `BlackBox.{u} → Type u` over the operad of temporal wiring diagrams. -/
noncomputable def propagatorAlgebra : CategoryTheory.Multifunctor BlackBox.{u} (Type u) where
  obj := Propagator
  map := propagatorMap
  map_id := propagatorMap_id_fun
  map_reindex := propagatorMap_reindex_fun
  map_comp := fun ψ φ ↦ funext (propagatorMap_comp ψ φ)

/-- Object action of `propagatorAlgebra` on a black box `Z`. -/
@[simp] theorem propagatorAlgebra_obj (Z : BlackBox.{u}) :
    propagatorAlgebra.obj Z = Propagator Z := rfl

/-- Morphism action of `propagatorAlgebra` on a wiring diagram `θ : WiringDiagram Y Z`. -/
@[simp] theorem propagatorAlgebra_map {I : Type} [Finite I]
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (θ : WiringDiagram Y Z) :
    propagatorAlgebra.map θ = propagatorMap θ := rfl

/-- The propagator algebra viewed through the `OperadAlgebra` synonym. -/
noncomputable def propagatorOperadAlgebra : OperadAlgebra.{u} BlackBox.{u} :=
  propagatorAlgebra

/-- Definitional expansion of `propagatorOperadAlgebra`. -/
lemma propagatorOperadAlgebra_def :
    propagatorOperadAlgebra.{u} = propagatorAlgebra.{u} := rfl

/-- Preservation of map-indexed operadic composition `wdCompAlong` by `propagatorAlgebra`. -/
theorem propagatorAlgebra_map_compAlong {M N : Type} [Finite M] [Finite N] (s : M → N)
    {Z : BlackBox.{u}} {Y : N → BlackBox.{u}} {X : M → BlackBox.{u}}
    (ψ : WiringDiagram Y Z)
    (φ : ∀ i : N, WiringDiagram (fun m : { m : M // s m = i } ↦ X m.1) (Y i))
    (f : ∀ m : M, Propagator (X m)) :
    propagatorAlgebra.map (wdCompAlong s ψ φ) f =
      propagatorMap ψ (fun i ↦ propagatorMap (φ i) (fun m ↦ f m.1)) :=
  operadAlgebra_map_compAlong propagatorAlgebra s ψ φ f

end MainTheorem

end Papers.arxiv_1307_6894
