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
public import Papers.arxiv_1307_6894.WiringOperad
public import Papers.arxiv_1307_6894.Historical

import Mathlib.Logic.Equiv.Sum

/-!
# Propagator Cascade Construction and Functoriality Laws

Formalizes Section 3.3 (Announcements 3.3.1 and 3.3.3, Remark 3.3.2) and the
equivalence-invariance, identity (Lemma 3.5.2), symmetric-reindexing, and tensor-compatibility
parts of Section 3.5 from Rupel and Spivak (`arXiv:1307.6894v1`), constructing the
historical-propagator cascade `P(ψ)` on temporal wiring diagrams under standard Lean axioms.

## Main declarations

- `castPointed`, `vsetProd`, `wireProj`, `list_vsetProd_ext`: pointed-set transports, dependent
  wire products, coordinate list projections, and wirewise list extensionality.
- `Propagator`, `HistoricalProp.piProd`, `Propagator.tensor`, `wireProj_tensor`: $1$-historical
  propagators of black-box type and their finite indexed tensor product.
- `shuttle`, `shuttleIn`, `shuttleOut`, `evalPropOf`, `evalProp`, `cascadeOf`, `cascade`:
  the helper propagators $S_r, S'_r, S''_r, E_{r,g}, C_{r,g}$ together with complete `wireProj_*`
  evaluation APIs.
- `propagatorRepMapOf`, `propagatorRepMap`, `propagatorRepMap_congr`, `propagatorMap`,
  `cascade_id`, `propagatorMap_id`, `propagatorMap_reindex`, `propagatorRepMap_tensor`:
  representative and quotient propagator action, delay-isomorphism invariance, identity law,
  slot-reindexing equivariance, and tensor compatibility.

## Source correspondence

From `main.tex` (`arXiv:1307.6894v1`):
- Announcement 3.3.1 ($\mathcal{P}$ on objects, `lines 1748–1756`): `vsetProd`, `Propagator`.
- Remark 3.3.2 (`lines 1768–1772`): `HistoricalProp.piProd`, `Propagator.tensor`.
- Announcement 3.3.3 ($\mathcal{P}$ on morphisms, `lines 1778–1829`): `shuttle`, `shuttleIn`,
  `shuttleOut`, `evalProp`, `cascade`, `propagatorRepMap`, `propagatorMap`.
- Identity, reindexing, and tensor steps of Theorem 3.5.1 and Lemma 3.5.2 (`lines 2083–2152`):
  `cascade_id`, `propagatorMap_id`, `propagatorMap_reindex`, `propagatorRepMap_tensor`.
-/

@[expose] public section

namespace Papers.arxiv_1307_6894

open CategoryTheory

universe u

section PointedProducts

/-- Transport an element along an equality of pointed sets. -/
def castPointed {P Q : Pointed.{u}} (h : P = Q) (x : P) : Q :=
  cast (congrArg (fun R : Pointed.{u} ↦ (R : Type u)) h) x

/-- Definitional expansion of `castPointed`. -/
lemma castPointed_def {P Q : Pointed.{u}} (h : P = Q) (x : P) :
    castPointed h x = cast (congrArg (fun R : Pointed.{u} ↦ (R : Type u)) h) x := rfl

/-- Transporting along any self-equality of a pointed set is the identity. -/
@[simp] theorem castPointed_rfl {P : Pointed.{u}} {h : P = P} (x : P) : castPointed h x = x :=
  cast_eq (congrArg (fun R : Pointed.{u} ↦ (R : Type u)) h) x

/-- Composition of two `castPointed` transports along chained equalities. -/
theorem castPointed_trans {P Q R : Pointed.{u}} (h₁ : P = Q) (h₂ : Q = R) (x : P) :
    castPointed h₂ (castPointed h₁ x) = castPointed (h₁.trans h₂) x := by subst h₁ h₂; rfl

/-- Inverse cancellation for `castPointed` on the right. -/
@[simp] theorem castPointed_symm_apply {P Q : Pointed.{u}} (h : P = Q) (x : Q) :
    castPointed h (castPointed h.symm x) = x := by subst h; rfl

/-- Inverse cancellation for `castPointed` on the left. -/
theorem castPointed_apply_symm {P Q : Pointed.{u}} (h : P = Q) (x : P) :
    castPointed h.symm (castPointed h x) = x := by subst h; rfl

/-- `castPointed` preserves distinguished basepoints. -/
@[simp] theorem castPointed_point {P Q : Pointed.{u}} (h : P = Q) :
    castPointed h P.point = Q.point := by subst h; rfl

private lemma list_map_cp_rfl {P : Pointed.{u}} (h : P = P) (l : List P) :
    l.map (castPointed h) = l :=
  (List.map_congr_left fun x _ ↦ castPointed_rfl x).trans (List.map_id l)

private lemma list_map_cp_1_1 {P R : Pointed.{u}} (h₁ h₂ : P = R) (l : List P) :
    l.map (castPointed h₁) = l.map (castPointed h₂) := rfl

private lemma list_map_cp_trans {P Q R : Pointed.{u}} (h₁ : P = Q) (h₂ : Q = R) (h₃ : P = R)
    (l : List P) : (l.map (castPointed h₁)).map (castPointed h₂) = l.map (castPointed h₃) := by
  subst h₁ h₂; rw [List.map_map]; exact List.map_congr_left fun x _ ↦ by simp

private lemma list_map_cp_cancel {P Q : Pointed.{u}} (h₁ : P = Q) (h₂ : Q = P) (l : List P) :
    (l.map (castPointed h₁)).map (castPointed h₂) = l := by
  subst h₁; rw [List.map_map]; exact (List.map_congr_left fun x _ ↦ by simp).trans (List.map_id l)

private lemma list_map_cp_3_2 {P Q₁ Q₂ R S : Pointed.{u}} (h₁ : P = Q₁) (h₂ : Q₁ = Q₂)
    (h₃ : Q₂ = R) (k₁ : P = S) (k₂ : S = R) (l : List P) :
    ((l.map (castPointed h₁)).map (castPointed h₂)).map (castPointed h₃) =
      (l.map (castPointed k₁)).map (castPointed k₂) := by
  subst h₁ h₂ h₃ k₁; simp only [List.map_map]; exact List.map_congr_left fun x _ ↦ by simp

private lemma list_map_cp_4_2 {P Q₁ Q₂ Q₃ R S : Pointed.{u}} (h₁ : P = Q₁) (h₂ : Q₁ = Q₂)
    (h₃ : Q₂ = Q₃) (h₄ : Q₃ = R) (k₁ : P = S) (k₂ : S = R) (l : List P) :
    (((l.map (castPointed h₁)).map (castPointed h₂)).map (castPointed h₃)).map
        (castPointed h₄) = (l.map (castPointed k₁)).map (castPointed k₂) := by
  subst h₁ h₂ h₃ h₄ k₁; simp only [List.map_map]; exact List.map_congr_left fun x _ ↦ by simp

private lemma list_map_cp_3_1 {P Q₁ Q₂ R : Pointed.{u}} (h₁ : P = Q₁) (h₂ : Q₁ = Q₂)
    (h₃ : Q₂ = R) (k : P = R) (l : List P) :
    ((l.map (castPointed h₁)).map (castPointed h₂)).map (castPointed h₃) =
      l.map (castPointed k) := by
  subst h₁ h₂ h₃; simp only [List.map_map]; exact List.map_congr_left fun x _ ↦ by simp

private lemma list_map_cp_cancel_both {P R : Pointed.{u}} {h₁ h₂ : P = R} {l₁ l₂ : List P}
    (h : l₁.map (castPointed h₁) = l₂.map (castPointed h₂)) : l₁ = l₂ := by
  have h' := congrArg (List.map (castPointed h₁.symm)) h
  rwa [list_map_cp_cancel, list_map_cp_cancel] at h'

private lemma delayProp_one_map_cp {P Q : Pointed.{u}} (h : P = Q) (l : List P) :
    delayProp 1 Q (l.map (castPointed h)) = (delayProp 1 P l).map (castPointed h) := by
  subst h; simp [list_map_cp_rfl]

/-- Product of a family of pointed sets `v : W → Pointed.{u}` with coordinatewise basepoint. -/
abbrev vsetProd {W : Type} (v : W → Pointed.{u}) : Pointed.{u} :=
  ⟨∀ w : W, v w, fun w ↦ (v w).point⟩

/-- Definitional expansion of `vsetProd`. -/
lemma vsetProd_def {W : Type} (v : W → Pointed.{u}) :
    vsetProd v = ⟨∀ w : W, v w, fun w ↦ (v w).point⟩ := rfl

/-- Coordinatewise basepoint of `vsetProd v`. -/
@[simp] theorem vsetProd_point {W : Type} (v : W → Pointed.{u}) (w : W) :
    (vsetProd v).point w = (v w).point := rfl

/-- Coordinate projection of a list of wire tuples onto a single wire `w : W`. -/
def wireProj {W : Type} {v : W → Pointed.{u}} (w : W) (l : List (vsetProd v)) : List (v w) :=
  l.map (fun x ↦ x w)

/-- Definitional expansion of `wireProj`. -/
lemma wireProj_def {W : Type} {v : W → Pointed.{u}} (w : W) (l : List (vsetProd v)) :
    wireProj w l = l.map (fun x ↦ x w) := rfl

/-- Projecting onto a wire preserves list length. -/
@[simp] theorem wireProj_length {W : Type} {v : W → Pointed.{u}} (w : W) (l : List (vsetProd v)) :
    (wireProj w l).length = l.length := by simp [wireProj]

/-- Projecting onto a wire commutes with `List.dropLast`. -/
@[simp] theorem wireProj_dropLast {W : Type} {v : W → Pointed.{u}} (w : W)
    (l : List (vsetProd v)) : wireProj w l.dropLast = (wireProj w l).dropLast := by
  simp [wireProj, List.map_dropLast]

/-- Projecting the empty list onto any wire yields the empty list. -/
@[simp] theorem wireProj_nil {W : Type} {v : W → Pointed.{u}} (w : W) :
    wireProj w ([] : List (vsetProd v)) = [] := rfl

/-- Entry `i` of `wireProj w l` equals `(l[i]) w`. -/
@[simp] theorem wireProj_get {W : Type} {v : W → Pointed.{u}} (w : W) (l : List (vsetProd v))
    {i : ℕ} (hi : i < l.length) :
    (wireProj w l)[i]'(by rw [wireProj_length]; exact hi) = (l[i]'hi) w := by simp [wireProj]

/-- Equal-length lists of tuples in `vsetProd v` are equal iff all wire projections agree. -/
theorem list_vsetProd_ext {W : Type} {v : W → Pointed.{u}} {l₁ l₂ : List (vsetProd v)}
    (hlen : l₁.length = l₂.length) (hw : ∀ w : W, wireProj w l₁ = wireProj w l₂) :
    l₁ = l₂ := by
  apply List.ext_getElem hlen; intro i hi₁ hi₂; funext w
  have hget := congrArg (fun xs : List (v w) ↦ xs[i]?) (hw w)
  rw [List.getElem?_eq_getElem (by rw [wireProj_length]; exact hi₁),
    List.getElem?_eq_getElem (by rw [wireProj_length]; exact hi₂)] at hget
  have hval := Option.some.inj hget
  rw [wireProj_get w l₁ hi₁, wireProj_get w l₂ hi₂] at hval; exact hval

private lemma list_map_vsetProd_ext {α β : Type*} {W : Type} {v : W → Pointed.{u}}
    (f₁ : α → vsetProd v) (f₂ : β → vsetProd v) {l₁ : List α} {l₂ : List β}
    (hlen : l₁.length = l₂.length)
    (hw : ∀ w : W, l₁.map (fun x ↦ f₁ x w) = l₂.map (fun x ↦ f₂ x w)) :
    l₁.map f₁ = l₂.map f₂ :=
  list_vsetProd_ext (by simp [hlen]) fun w ↦ by
    rw [wireProj_def, wireProj_def, List.map_map, List.map_map]; exact hw w

/-- Rewriting a wire index inside `wireProj` via `castPointed`. -/
theorem wireProj_congr {W : Type} {v : W → Pointed.{u}} {w₁ w₂ : W} (hw : w₁ = w₂)
    (l : List (vsetProd v)) :
    wireProj w₁ l = (wireProj w₂ l).map (castPointed (congrArg v hw.symm)) := by
  subst hw; simp [wireProj]

/-- Evaluating a wire projection after mapping any function into `vsetProd v`. -/
theorem wireProj_map_list {α : Type*} {W : Type} {v : W → Pointed.{u}}
    (f : α → vsetProd v) (w : W) (l : List α) :
    wireProj w (l.map f) = l.map (fun x ↦ f x w) := by simp [wireProj]

/-- A `1`-historical propagator of black-box type `Z` maps input streams to output streams. -/
abbrev Propagator (Z : BlackBox.{u}) : Type u :=
  HistoricalProp 1 (vsetProd Z.inpVset) (vsetProd Z.outpVset)

/-- Definitional expansion of `Propagator`. -/
lemma Propagator_def (Z : BlackBox.{u}) :
    Propagator Z = HistoricalProp 1 (vsetProd Z.inpVset) (vsetProd Z.outpVset) := rfl

/-- Two propagators of type `Z` are equal iff they agree on every input list. -/
@[ext] theorem propagator_ext {Z : BlackBox.{u}} {f g : Propagator Z} (h : ∀ l, f l = g l) :
    f = g := HistoricalProp.ext h

/-- Two propagators of type `Z` are equal iff they agree on every output wire projection. -/
theorem propagator_wire_ext {Z : BlackBox.{u}} {f g : Propagator Z}
    (h : ∀ l (z : Z.outp), wireProj z (f l) = wireProj z (g l)) : f = g := by
  apply propagator_ext; intro l; apply list_vsetProd_ext; · simp
  · exact h l

namespace HistoricalProp

/-- Dependent product of an `I`-indexed family of `n`-historical propagators. -/
def piProd {I : Type} {n : ℕ} {R S : I → Type*}
    (g : ∀ i : I, HistoricalProp n (R i) (S i)) :
    HistoricalProp n (∀ i : I, R i) (∀ i : I, S i) where
  toFun l := List.ofFn fun k : Fin (l.length + n) ↦ fun i : I ↦
    (g i (l.map fun x ↦ x i))[k.val]'(by simp)
  length_eq l := List.length_ofFn
  dropLast_eq l hl := by
    apply List.ext_getElem
    · simp only [List.length_dropLast, List.length_ofFn]; omega
    · intro k hk₁ hk₂; rw [List.getElem_dropLast]; simp only [List.getElem_ofFn]; funext i
      have hdl := (g i).apply_dropLast (by simpa using hl : 1 ≤ (l.map fun x ↦ x i).length)
      have hmap : l.dropLast.map (fun x ↦ x i) = (l.map fun x ↦ x i).dropLast := List.map_dropLast
      simp only [hmap, ← hdl]; rw [List.getElem_dropLast]

/-- Entry `(k, i)` of `HistoricalProp.piProd g l` equals entry `k` of `g i` at projection `i`. -/
theorem piProd_apply_get {I : Type} {n : ℕ} {R S : I → Type*}
    (g : ∀ i : I, HistoricalProp n (R i) (S i)) (l : List (∀ i : I, R i))
    {k : ℕ} (hk : k < l.length + n) (i : I) :
    ((piProd g l)[k]'(by simp only [apply_length]; exact hk)) i =
      (g i (l.map fun x ↦ x i))[k]'(by simp only [apply_length, List.length_map]; exact hk) :=
  congrFun (List.getElem_ofFn (i := k) (by simp only [List.length_ofFn]; exact hk)) i

/-- Mapping coordinate evaluation at `i` over `HistoricalProp.piProd g l` recovers `g i`. -/
@[simp] theorem piProd_map_eval {I : Type} {n : ℕ} {R S : I → Type*}
    (g : ∀ i : I, HistoricalProp n (R i) (S i)) (l : List (∀ i : I, R i)) (i : I) :
    (piProd g l).map (fun y ↦ y i) = g i (l.map fun x ↦ x i) := by
  apply List.ext_getElem (by simp); intro k hk₁ hk₂; simp only [List.getElem_map]
  exact piProd_apply_get g l (by simpa using hk₂) i

end HistoricalProp

namespace Propagator

/-- Tensor product of `g : ∀ i, Propagator (Y i)` into `Propagator (BlackBox.tensor Y)`. -/
def tensor {I : Type} [Finite I] {Y : I → BlackBox.{u}}
    (g : ∀ i : I, Propagator (Y i)) : Propagator (BlackBox.tensor Y) :=
  (HistoricalProp.ofMap (fun (y : ∀ i : I, vsetProd (Y i).outpVset)
      (p : (BlackBox.tensor Y).outp) ↦ y p.1 p.2)).compZeroLeft
    ((HistoricalProp.piProd g).compZeroRight
      (HistoricalProp.ofMap (fun (x : vsetProd (BlackBox.tensor Y).inpVset) i a ↦ x ⟨i, a⟩)))

/-- Definitional expansion of `Propagator.tensor`. -/
lemma tensor_def {I : Type} [Finite I] {Y : I → BlackBox.{u}}
    (g : ∀ i : I, Propagator (Y i)) :
    Propagator.tensor g =
      (HistoricalProp.ofMap (fun (y : ∀ i : I, vsetProd (Y i).outpVset)
          (p : (BlackBox.tensor Y).outp) ↦ y p.1 p.2)).compZeroLeft
        ((HistoricalProp.piProd g).compZeroRight
          (HistoricalProp.ofMap (fun (x : vsetProd (BlackBox.tensor Y).inpVset) i a ↦
            x ⟨i, a⟩))) := rfl

end Propagator

/-- Projecting `Propagator.tensor g l` onto `⟨i, b⟩` yields `wireProj b (g i ...)` at `i`. -/
theorem wireProj_tensor {I : Type} [Finite I] {Y : I → BlackBox.{u}}
    (g : ∀ i : I, Propagator (Y i)) (i : I) (b : (Y i).outp)
    (l : List (vsetProd (BlackBox.tensor Y).inpVset)) :
    wireProj (⟨i, b⟩ : (BlackBox.tensor Y).outp) (Propagator.tensor g l) =
      wireProj b (g i (l.map fun x a ↦ x ⟨i, a⟩)) := by
  have h1 : wireProj (⟨i, b⟩ : (BlackBox.tensor Y).outp) (Propagator.tensor g l) =
      ((HistoricalProp.piProd g (l.map fun x i' a ↦ x ⟨i', a⟩)).map fun y ↦ y i).map
        (fun z ↦ z b) := by
    change List.map (fun x ↦ x (⟨i, b⟩ : (BlackBox.tensor Y).outp))
      (List.map (fun y (p : (BlackBox.tensor Y).outp) ↦ y p.1 p.2)
        (HistoricalProp.piProd g (l.map fun x i' a ↦ x ⟨i', a⟩))) = _
    rw [List.map_map, List.map_map]; rfl
  have hmap : (l.map fun x i' a ↦ x ⟨i', a⟩).map (fun x ↦ x i) = l.map (fun x a ↦ x ⟨i, a⟩) := by
    rw [List.map_map]; rfl
  rw [h1, HistoricalProp.piProd_map_eval]
  exact congrArg (fun xs ↦ wireProj b (g i xs)) hmap

end PointedProducts

section HelperPropagators

variable {I : Type} [Finite I] {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}

private lemma list_map_fst_zip_eval {α β γ : Type*} (l₁ : List α) (l₂ : List β)
    (h : l₁.length ≤ l₂.length) (f : α → γ) : ((l₁.zip l₂).map fun p ↦ f p.1) = l₁.map f := by
  rw [show ((l₁.zip l₂).map fun p ↦ f p.1) = ((l₁.zip l₂).map Prod.fst).map f by
    rw [List.map_map]; rfl, List.map_fst_zip h]

private lemma list_map_snd_zip_eval {α β γ : Type*} (l₁ : List α) (l₂ : List β)
    (h : l₂.length ≤ l₁.length) (f : β → γ) : ((l₁.zip l₂).map fun p ↦ f p.2) = l₂.map f := by
  rw [show ((l₁.zip l₂).map fun p ↦ f p.2) = ((l₁.zip l₂).map Prod.snd).map f by
    rw [List.map_map]; rfl, List.map_snd_zip h]

/-- Total shuttle `0`-historical propagator `S_r` mapping supply streams to demand streams. -/
def shuttle (r : WiringDiagramRep Y Z) :
    HistoricalProp 0 (vsetProd (supVset Y Z r.vsetDelay)) (vsetProd (demVset Y Z r.vsetDelay)) :=
  HistoricalProp.ofMap fun x d ↦ castPointed (r.vset_comp d) (x (r.s d))

/-- Evaluation of `shuttle`. -/
@[simp] theorem shuttle_apply (r : WiringDiagramRep Y Z)
    (l : List (vsetProd (supVset Y Z r.vsetDelay))) :
    shuttle r l = l.map (fun x d ↦ castPointed (r.vset_comp d) (x (r.s d))) := rfl

/-- Wire projection of `shuttle r l` at `w : DemWire Y Z r.Delay`. -/
@[simp] theorem wireProj_shuttle (r : WiringDiagramRep Y Z) (w : DemWire Y Z r.Delay)
    (l : List (vsetProd (supVset Y Z r.vsetDelay))) :
    wireProj w (shuttle r l) = (wireProj (r.s w) l).map (castPointed (r.vset_comp w)) := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) ih

/-- Internal shuttle `0`-historical propagator `S'_r` from total supply to internal demand. -/
def shuttleIn (r : WiringDiagramRep Y Z) :
    HistoricalProp 0 (vsetProd (supVset Y Z r.vsetDelay)) (vsetProd (inDemVset Y r.vsetDelay)) :=
  HistoricalProp.ofMap fun x w ↦
    castPointed ((r.vset_comp (.inr w)).trans (demVset_inr Y Z r.vsetDelay w)) (x (r.s (.inr w)))

/-- Evaluation of `shuttleIn`. -/
@[simp] theorem shuttleIn_apply (r : WiringDiagramRep Y Z)
    (l : List (vsetProd (supVset Y Z r.vsetDelay))) :
    shuttleIn r l = l.map (fun x w ↦
      castPointed ((r.vset_comp (.inr w)).trans (demVset_inr Y Z r.vsetDelay w))
        (x (r.s (.inr w)))) := rfl

/-- Wire projection of `shuttleIn r l` at `w : InDemWire Y r.Delay`. -/
@[simp] theorem wireProj_shuttleIn (r : WiringDiagramRep Y Z) (w : InDemWire Y r.Delay)
    (l : List (vsetProd (supVset Y Z r.vsetDelay))) :
    wireProj w (shuttleIn r l) = (wireProj (r.s (.inr w)) l).map
      (castPointed ((r.vset_comp (.inr w)).trans (demVset_inr Y Z r.vsetDelay w))) := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) ih

/-- Output shuttle `0`-historical propagator `S''_r` from internal supply to `Z.outp`. -/
def shuttleOut (r : WiringDiagramRep Y Z) :
    HistoricalProp 0 (vsetProd (inSupVset Y r.vsetDelay)) (vsetProd Z.outpVset) :=
  HistoricalProp.ofMap fun y z ↦ castPointed (r.sOut_vset z) (y (r.sOut z))

/-- Evaluation of `shuttleOut`. -/
@[simp] theorem shuttleOut_apply (r : WiringDiagramRep Y Z)
    (l : List (vsetProd (inSupVset Y r.vsetDelay))) :
    shuttleOut r l = l.map (fun y z ↦ castPointed (r.sOut_vset z) (y (r.sOut z))) := rfl

/-- Wire projection of `shuttleOut r l` at `z : Z.outp`. -/
@[simp] theorem wireProj_shuttleOut (r : WiringDiagramRep Y Z) (z : Z.outp)
    (l : List (vsetProd (inSupVset Y r.vsetDelay))) :
    wireProj z (shuttleOut r l) = (wireProj (r.sOut z) l).map (castPointed (r.sOut_vset z)) := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) ih

/-- Canonical split equivalence on internal demand tuples. -/
def inDemSplit (Y : I → BlackBox.{u}) {D : Type} (vD : D → Pointed.{u}) :
    vsetProd (inDemVset Y vD) ≃ vsetProd (BlackBox.tensor Y).inpVset × vsetProd vD where
  toFun x := (fun p ↦ x (.inl p), fun d ↦ x (.inr d))
  invFun p := fun | .inl q => p.1 q | .inr d => p.2 d
  left_inv x := by funext w; cases w <;> rfl
  right_inv _ := rfl

/-- Canonical split equivalence on internal supply tuples. -/
def inSupSplit (Y : I → BlackBox.{u}) {D : Type} (vD : D → Pointed.{u}) :
    vsetProd (inSupVset Y vD) ≃ vsetProd (BlackBox.tensor Y).outpVset × vsetProd vD where
  toFun y := (fun p ↦ y (.inl p), fun d ↦ y (.inr d))
  invFun p := fun | .inl q => p.1 q | .inr d => p.2 d
  left_inv y := by funext w; cases w <;> rfl
  right_inv _ := rfl

/-- Canonical split equivalence on total supply tuples. -/
def supSplit (Y : I → BlackBox.{u}) (Z : BlackBox.{u}) {D : Type} (vD : D → Pointed.{u}) :
    vsetProd (supVset Y Z vD) ≃ vsetProd Z.inpVset × vsetProd (inSupVset Y vD) where
  toFun s := (fun x ↦ s (.inl x), fun y ↦ s (.inr y))
  invFun p := fun | .inl x => p.1 x | .inr y => p.2 y
  left_inv s := by funext w; cases w <;> rfl
  right_inv _ := rfl

/-- Evaluation `1`-historical propagator `E_{r,g}` built from `g` and `delayProp 1`. -/
def evalPropOf (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y)) :
    HistoricalProp 1 (vsetProd (inDemVset Y r.vsetDelay)) (vsetProd (inSupVset Y r.vsetDelay)) :=
  (HistoricalProp.ofMap (inSupSplit Y r.vsetDelay).symm).compZeroLeft
    ((g.prod (delayProp 1 (vsetProd r.vsetDelay))).compZeroRight
      (HistoricalProp.ofMap (inDemSplit Y r.vsetDelay)))

/-- Evaluation of `evalPropOf`. -/
theorem evalPropOf_apply (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y))
    (l : List (vsetProd (inDemVset Y r.vsetDelay))) :
    evalPropOf r g l = ((g (l.map fun x p ↦ x (.inl p))).zip
      (delayProp 1 (vsetProd r.vsetDelay) (l.map fun x d ↦ x (.inr d)))).map
        (inSupSplit Y r.vsetDelay).symm := by
  simp only [evalPropOf, HistoricalProp.compZeroLeft_apply, HistoricalProp.compZeroRight_apply,
    HistoricalProp.ofMap_apply, HistoricalProp.prod_apply]
  have hfst : (l.map (inDemSplit Y r.vsetDelay)).map Prod.fst = l.map (fun x p ↦ x (.inl p)) := by
    rw [List.map_map]; rfl
  have hsnd : (l.map (inDemSplit Y r.vsetDelay)).map Prod.snd = l.map (fun x d ↦ x (.inr d)) := by
    rw [List.map_map]; rfl
  rw [hfst, hsnd]; rfl

/-- Wire projection of `evalPropOf r g l` on an interior black-box output wire `.inl p`. -/
@[simp] theorem wireProj_evalPropOf_inl (r : WiringDiagramRep Y Z)
    (g : Propagator (BlackBox.tensor Y)) (p : (BlackBox.tensor Y).outp)
    (l : List (vsetProd (inDemVset Y r.vsetDelay))) :
    wireProj (.inl p) (evalPropOf r g l) = wireProj p (g (l.map fun x q ↦ x (.inl q))) := by
  rw [evalPropOf_apply]; dsimp only [wireProj]; rw [List.map_map]
  have hcomp : (fun y : vsetProd (inSupVset Y r.vsetDelay) ↦ y (.inl p)) ∘
      (inSupSplit Y r.vsetDelay).symm = fun q ↦ q.1 p := rfl
  have hlen : (g (l.map fun x q ↦ x (.inl q))).length ≤
      (delayProp 1 (vsetProd r.vsetDelay) (l.map fun x d ↦ x (.inr d))).length := by
    rw [g.apply_length, (delayProp 1 _).apply_length]; erw [List.length_map, List.length_map]
  erw [hcomp, list_map_fst_zip_eval _ _ hlen (fun y ↦ y p)]

/-- Wire projection of `evalPropOf r g l` on a delay wire `.inr d`. -/
@[simp] theorem wireProj_evalPropOf_inr (r : WiringDiagramRep Y Z)
    (g : Propagator (BlackBox.tensor Y)) (d : r.Delay)
    (l : List (vsetProd (inDemVset Y r.vsetDelay))) :
    wireProj (.inr d) (evalPropOf r g l) =
      delayProp 1 (r.vsetDelay d) (wireProj (.inr d : InDemWire Y r.Delay) l) := by
  rw [evalPropOf_apply]; dsimp only [wireProj]; rw [List.map_map]
  have hcomp : (fun y : vsetProd (inSupVset Y r.vsetDelay) ↦ y (.inr d)) ∘
      (inSupSplit Y r.vsetDelay).symm = fun q ↦ q.2 d := rfl
  have hlen : (delayProp 1 (vsetProd r.vsetDelay) (l.map fun x d' ↦ x (.inr d'))).length ≤
      (g (l.map fun x q ↦ x (.inl q))).length := by
    rw [g.apply_length, (delayProp 1 _).apply_length]; erw [List.length_map, List.length_map]
  erw [hcomp, list_map_snd_zip_eval _ _ hlen (fun y ↦ y d), delayProp_apply, delayProp_apply,
    List.map_append, List.map_replicate, List.map_map]; rfl

/-- Evaluation `1`-historical propagator `E_{r,g}` for `g : ∀ i, Propagator (Y i)`. -/
def evalProp (r : WiringDiagramRep Y Z) (g : ∀ i : I, Propagator (Y i)) :
    HistoricalProp 1 (vsetProd (inDemVset Y r.vsetDelay)) (vsetProd (inSupVset Y r.vsetDelay)) :=
  evalPropOf r (Propagator.tensor g)

/-- Definitional expansion of `evalProp`. -/
lemma evalProp_def (r : WiringDiagramRep Y Z) (g : ∀ i : I, Propagator (Y i)) :
    evalProp r g = evalPropOf r (Propagator.tensor g) := rfl

/-- Underlying well-founded recursion for `cascadeOf`. -/
def cascadeFun (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y)) :
    List (vsetProd Z.inpVset) → List (vsetProd (supVset Y Z r.vsetDelay))
  | [] => []
  | a :: as =>
    let l := a :: as
    (l.zip (evalPropOf r g (shuttleIn r (cascadeFun r g l.dropLast)))).map
      (supSplit Y Z r.vsetDelay).symm
termination_by l => l.length
decreasing_by simp

private lemma cascadeFun_nil (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y)) :
    cascadeFun r g [] = [] := by conv_lhs => rw [cascadeFun]

private lemma cascadeFun_cons (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y))
    (a : vsetProd Z.inpVset) (as : List (vsetProd Z.inpVset)) :
    cascadeFun r g (a :: as) = ((a :: as).zip (evalPropOf r g
      (shuttleIn r (cascadeFun r g (a :: as).dropLast)))).map (supSplit Y Z r.vsetDelay).symm := by
  conv_lhs => rw [cascadeFun]

/-- Length and `dropLast` invariants of `cascadeFun`. -/
lemma cascadeFun_props (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y)) :
    ∀ (n : ℕ) (l : List (vsetProd Z.inpVset)), l.length = n →
      (cascadeFun r g l).length = l.length ∧
      (1 ≤ l.length → (cascadeFun r g l).dropLast = cascadeFun r g l.dropLast) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen; cases l with
    | nil => exact ⟨by rw [cascadeFun_nil]; rfl, fun h ↦ by simp at h⟩
    | cons a as =>
      have hih := ih (a :: as).dropLast.length (by rw [← hlen, List.length_dropLast]; simp)
        (a :: as).dropLast rfl
      have hzip_len :
          (evalPropOf r g (shuttleIn r (cascadeFun r g (a :: as).dropLast))).length =
            (a :: as).length := by
        rw [(evalPropOf r g).apply_length, (shuttleIn r).apply_length, hih.1,
          List.length_dropLast]; simp
      have hlen_res : (cascadeFun r g (a :: as)).length = (a :: as).length := by
        rw [cascadeFun_cons, List.length_map, List.length_zip, hzip_len, Nat.min_self]
      refine ⟨hlen_res, fun _ ↦ ?_⟩
      cases as with
      | nil =>
        rw [List.dropLast_singleton, cascadeFun_nil]
        exact List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast, hlen_res]; simp)
      | cons a' as' =>
        have hdl_pos : 1 ≤ (a :: a' :: as').dropLast.length := by simp
        have hs_pos : 1 ≤ (shuttleIn r (cascadeFun r g (a :: a' :: as').dropLast)).length := by
          rw [(shuttleIn r).apply_length, hih.1]; exact hdl_pos
        have heval_dl :
            (evalPropOf r g (shuttleIn r (cascadeFun r g (a :: a' :: as').dropLast))).dropLast =
              evalPropOf r g (shuttleIn r (cascadeFun r g (a :: a' :: as').dropLast.dropLast)) := by
          rw [(evalPropOf r g).apply_dropLast hs_pos, (shuttleIn r).dropLast_eq_of_zero,
            hih.2 hdl_pos]
        rw [cascadeFun_cons, ← List.map_dropLast, zip_dropLast, heval_dl]
        simpa [List.dropLast_cons_cons] using (cascadeFun_cons r g a (a' :: as').dropLast).symm

/-- Cascade `0`-historical propagator `C_{r,g}` mapping exterior input streams to supply. -/
def cascadeOf (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y)) :
    HistoricalProp 0 (vsetProd Z.inpVset) (vsetProd (supVset Y Z r.vsetDelay)) where
  toFun := cascadeFun r g
  length_eq l := (cascadeFun_props r g l.length l rfl).1
  dropLast_eq l hl := (cascadeFun_props r g l.length l rfl).2 hl

/-- Evaluation of `cascadeOf` on the empty input list. -/
theorem cascadeOf_nil (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y)) :
    cascadeOf r g [] = [] := cascadeFun_nil r g

/-- Recursive characterization of `cascadeOf` on any nonempty input list. -/
theorem cascadeOf_pos_eq (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y))
    {l : List (vsetProd Z.inpVset)} (hl : 1 ≤ l.length) :
    cascadeOf r g l = (l.zip (evalPropOf r g (shuttleIn r (cascadeOf r g l.dropLast)))).map
      (supSplit Y Z r.vsetDelay).symm := by
  cases l with | nil => simp at hl | cons a as => exact cascadeFun_cons r g a as

/-- Wire projection of `cascadeOf r g l` on an exterior input wire `.inl x`. -/
@[simp] theorem wireProj_cascadeOf_inl (r : WiringDiagramRep Y Z)
    (g : Propagator (BlackBox.tensor Y)) (x : Z.inp) (l : List (vsetProd Z.inpVset)) :
    wireProj (.inl x) (cascadeOf r g l) = wireProj x l := by
  cases l with
  | nil => rw [cascadeOf_nil]; rfl
  | cons a as =>
    have hl : 1 ≤ (a :: as).length := Nat.succ_le_succ (Nat.zero_le as.length)
    rw [cascadeOf_pos_eq r g hl]; dsimp only [wireProj]; rw [List.map_map]
    have hcomp : (fun u : vsetProd (supVset Y Z r.vsetDelay) ↦ u (.inl x)) ∘
        (supSplit Y Z r.vsetDelay).symm = fun q ↦ q.1 x := rfl
    have hlen : (a :: as).length ≤
        (evalPropOf r g (shuttleIn r (cascadeOf r g (a :: as).dropLast))).length := by simp
    erw [hcomp, list_map_fst_zip_eval _ _ hlen (fun u ↦ u x)]

/-- Wire projection of `cascadeOf r g []` on an internal supply wire `.inr y`. -/
theorem wireProj_cascadeOf_inr_nil (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y))
    (y : InSupWire Y r.Delay) : wireProj (.inr y) (cascadeOf r g []) = [] := by
  rw [cascadeOf_nil]; rfl

/-- Wire projection of `cascadeOf r g l` on an internal supply wire `.inr y` for nonempty `l`. -/
theorem wireProj_cascadeOf_inr_pos (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y))
    (y : InSupWire Y r.Delay) {l : List (vsetProd Z.inpVset)} (hl : 1 ≤ l.length) :
    wireProj (.inr y) (cascadeOf r g l) =
      wireProj y (evalPropOf r g (shuttleIn r (cascadeOf r g l.dropLast))) := by
  rw [cascadeOf_pos_eq r g hl]; dsimp only [wireProj]; rw [List.map_map]
  have hcomp : (fun u : vsetProd (supVset Y Z r.vsetDelay) ↦ u (.inr y)) ∘
      (supSplit Y Z r.vsetDelay).symm = fun q ↦ q.2 y := rfl
  have hlen : (evalPropOf r g (shuttleIn r (cascadeOf r g l.dropLast))).length ≤ l.length := by
    simp; omega
  erw [hcomp, list_map_snd_zip_eval _ _ hlen (fun u ↦ u y)]

/-- Cascade `0`-historical propagator `C_{r,g}` for `g : ∀ i, Propagator (Y i)`. -/
def cascade (r : WiringDiagramRep Y Z) (g : ∀ i : I, Propagator (Y i)) :
    HistoricalProp 0 (vsetProd Z.inpVset) (vsetProd (supVset Y Z r.vsetDelay)) :=
  cascadeOf r (Propagator.tensor g)

/-- Definitional expansion of `cascade`. -/
lemma cascade_def (r : WiringDiagramRep Y Z) (g : ∀ i : I, Propagator (Y i)) :
    cascade r g = cascadeOf r (Propagator.tensor g) := rfl

end HelperPropagators

section PropagatorFunctorAndLaws

section DefinitionAndCongr

variable {I : Type} [Finite I] {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}

/-- Action of a representative `r : WiringDiagramRep Y Z` on `g : Propagator (tensor Y)`. -/
def propagatorRepMapOf (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y)) :
    Propagator Z :=
  (shuttleOut r).compZeroLeft
    ((evalPropOf r g).compZeroRight ((shuttleIn r).compZero (cascadeOf r g)))

/-- Definitional expansion of `propagatorRepMapOf`. -/
lemma propagatorRepMapOf_def (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y)) :
    propagatorRepMapOf r g = (shuttleOut r).compZeroLeft
      ((evalPropOf r g).compZeroRight ((shuttleIn r).compZero (cascadeOf r g))) := rfl

/-- Evaluation of `propagatorRepMapOf r g` on an input list `l`. -/
@[simp] theorem propagatorRepMapOf_apply (r : WiringDiagramRep Y Z)
    (g : Propagator (BlackBox.tensor Y)) (l : List (vsetProd Z.inpVset)) :
    propagatorRepMapOf r g l = shuttleOut r (evalPropOf r g (shuttleIn r (cascadeOf r g l))) := rfl

/-- Wire projection of `propagatorRepMapOf r g l` at `z : Z.outp`. -/
theorem wireProj_propagatorRepMapOf (r : WiringDiagramRep Y Z)
    (g : Propagator (BlackBox.tensor Y)) (z : Z.outp) (l : List (vsetProd Z.inpVset)) :
    wireProj z (propagatorRepMapOf r g l) =
      (wireProj (r.sOut z) (evalPropOf r g (shuttleIn r (cascadeOf r g l)))).map
        (castPointed (r.sOut_vset z)) := by
  rw [propagatorRepMapOf_apply, wireProj_shuttleOut]

/-- Action of a representative `r : WiringDiagramRep Y Z` on `g : ∀ i, Propagator (Y i)`. -/
def propagatorRepMap (r : WiringDiagramRep Y Z) (g : ∀ i : I, Propagator (Y i)) : Propagator Z :=
  propagatorRepMapOf r (Propagator.tensor g)

/-- Definitional expansion of `propagatorRepMap`. -/
lemma propagatorRepMap_def (r : WiringDiagramRep Y Z) (g : ∀ i : I, Propagator (Y i)) :
    propagatorRepMap r g = propagatorRepMapOf r (Propagator.tensor g) := rfl

/-- Evaluation of `propagatorRepMap r g` on an input list `l`. -/
theorem propagatorRepMap_apply (r : WiringDiagramRep Y Z) (g : ∀ i : I, Propagator (Y i))
    (l : List (vsetProd Z.inpVset)) : propagatorRepMap r g l =
      shuttleOut r (evalPropOf r (Propagator.tensor g)
        (shuttleIn r (cascadeOf r (Propagator.tensor g) l))) := rfl

private lemma shuttleIn_inl_length (r : WiringDiagramRep Y Z)
    (c : List (vsetProd (supVset Y Z r.vsetDelay))) :
    ((shuttleIn r c).map (fun x (q : (BlackBox.tensor Y).inp) ↦ x (.inl q))).length = c.length :=
  (List.length_map _).trans ((shuttleIn r).apply_length c)

private lemma evalPropOf_shuttleIn_congr {r₁ r₂ : WiringDiagramRep Y Z}
    (e : r₁.Delay ≃ r₂.Delay) (hv : ∀ d, r₂.vsetDelay (e d) = r₁.vsetDelay d)
    (hs : ∀ d, mapSupWire e (r₁.s d) = r₂.s (mapDemWire e d)) (g : Propagator (BlackBox.tensor Y))
    {c₁ : List (vsetProd (supVset Y Z r₁.vsetDelay))}
    {c₂ : List (vsetProd (supVset Y Z r₂.vsetDelay))}
    (hc : ∀ w : SupWire Y Z r₁.Delay, wireProj (mapSupWire e w) c₂ = (wireProj w c₁).map
      (castPointed (supVset_mapSupWire r₁.vsetDelay r₂.vsetDelay e hv w).symm))
    (hlen : c₁.length = c₂.length) (y : InSupWire Y r₁.Delay) :
    wireProj (mapInSupWire e y) (evalPropOf r₂ g (shuttleIn r₂ c₂)) =
      (wireProj y (evalPropOf r₁ g (shuttleIn r₁ c₁))).map
        (castPointed (inSupVset_mapInSupWire r₁.vsetDelay r₂.vsetDelay e hv y).symm) := by
  have hsIn : ∀ u : InDemWire Y r₁.Delay, wireProj (mapInDemWire e u) (shuttleIn r₂ c₂) =
      (wireProj u (shuttleIn r₁ c₁)).map
        (castPointed (inDemVset_mapInDemWire r₁.vsetDelay r₂.vsetDelay e hv u).symm) := by
    intro u; rw [wireProj_shuttleIn, wireProj_shuttleIn]
    erw [wireProj_congr ((hs (.inr u)).symm : r₂.s (.inr (mapInDemWire e u)) = _) c₂,
      hc (r₁.s (.inr u))]
    exact list_map_cp_3_2 _ _ _ _ _ _
  cases y with
  | inl p =>
    erw [wireProj_congr (mapInSupWire_inl e p), wireProj_evalPropOf_inl, wireProj_evalPropOf_inl]
    have hinp : ((shuttleIn r₂ c₂).map fun x q ↦ x (.inl q) :
        List (vsetProd (BlackBox.tensor Y).inpVset)) =
        (shuttleIn r₁ c₁).map fun x q ↦ x (.inl q) := by
      refine list_map_vsetProd_ext _ _ (by simp [hlen]) fun q ↦ ?_
      change wireProj (.inl q) (shuttleIn r₂ c₂) = wireProj (.inl q) (shuttleIn r₁ c₁)
      have hq := hsIn (.inl q)
      erw [wireProj_congr (mapInDemWire_inl e q)] at hq
      exact list_map_cp_cancel_both hq
    erw [hinp]; exact list_map_cp_1_1 _ _ _
  | inr d =>
    erw [wireProj_congr (mapInSupWire_inr e d), wireProj_evalPropOf_inr, wireProj_evalPropOf_inr]
    have hd := hsIn (.inr d); erw [wireProj_congr (mapInDemWire_inr e d)] at hd
    have h1 := congrArg (List.map (castPointed (congrArg (inDemVset Y r₂.vsetDelay)
      (mapInDemWire_inr e d)).symm)) hd
    have hd' : wireProj (.inr (e d) : InDemWire Y r₂.Delay) (shuttleIn r₂ c₂) =
        (wireProj (.inr d : InDemWire Y r₁.Delay) (shuttleIn r₁ c₁)).map
          (castPointed (hv d).symm) :=
      (list_map_cp_cancel _ _ _).symm.trans (h1.trans (list_map_cp_trans _ _ _ _))
    erw [hd']
    exact (congrArg (List.map _) (delayProp_one_map_cp _ _)).trans (list_map_cp_trans _ _ _ _)

private lemma cascadeOf_congr {r₁ r₂ : WiringDiagramRep Y Z}
    (e : r₁.Delay ≃ r₂.Delay) (hv : ∀ d, r₂.vsetDelay (e d) = r₁.vsetDelay d)
    (hs : ∀ d, mapSupWire e (r₁.s d) = r₂.s (mapDemWire e d))
    (g : Propagator (BlackBox.tensor Y)) :
    ∀ (n : ℕ) (l : List (vsetProd Z.inpVset)), l.length = n →
      ∀ w : SupWire Y Z r₁.Delay, wireProj (mapSupWire e w) (cascadeOf r₂ g l) =
        (wireProj w (cascadeOf r₁ g l)).map
          (castPointed (supVset_mapSupWire r₁.vsetDelay r₂.vsetDelay e hv w).symm) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen w; cases l with
    | nil => rw [cascadeOf_nil, cascadeOf_nil]; erw [wireProj_nil, wireProj_nil]; rfl
    | cons a as =>
      have hih := ih (a :: as).dropLast.length (by rw [← hlen, List.length_dropLast]; simp)
        (a :: as).dropLast rfl
      have hlen' : (cascadeOf r₁ g (a :: as).dropLast).length =
          (cascadeOf r₂ g (a :: as).dropLast).length := by simp
      have hl1 : 1 ≤ (a :: as).length := Nat.succ_le_succ (Nat.zero_le _)
      cases w with
      | inl x =>
        erw [wireProj_congr (mapSupWire_inl e x), wireProj_cascadeOf_inl, wireProj_cascadeOf_inl]
        exact list_map_cp_1_1 _ _ _
      | inr y =>
        erw [wireProj_congr (mapSupWire_inr e y), wireProj_cascadeOf_inr_pos _ _ _ hl1,
          wireProj_cascadeOf_inr_pos _ _ _ hl1]
        exact (congrArg (List.map _) (evalPropOf_shuttleIn_congr e hv hs g hih hlen' y)).trans
          (list_map_cp_trans _ _ _ _)

/-- Delay-node isomorphism equivalence preserves `propagatorRepMapOf`. -/
theorem propagatorRepMapOf_congr {r₁ r₂ : WiringDiagramRep Y Z} (h : r₁.Equiv r₂)
    (g : Propagator (BlackBox.tensor Y)) : propagatorRepMapOf r₁ g = propagatorRepMapOf r₂ g := by
  obtain ⟨e, hv, hs⟩ := h; apply propagator_wire_ext; intro l z
  rw [wireProj_propagatorRepMapOf, wireProj_propagatorRepMapOf,
    wireProj_congr (WiringDiagramRep.Equiv.sOut_eq e hs z)]
  have hc := cascadeOf_congr e hv hs g l.length l rfl
  have hev := evalPropOf_shuttleIn_congr e hv hs g hc (by simp) (r₁.sOut z)
  exact ((congrArg (List.map _) (congrArg (List.map _) hev)).trans
    (list_map_cp_3_1 _ _ _ _ _)).symm

/-- Delay-node isomorphism equivalence preserves `propagatorRepMap`. -/
theorem propagatorRepMap_congr {r₁ r₂ : WiringDiagramRep Y Z} (h : r₁.Equiv r₂)
    (g : ∀ i : I, Propagator (Y i)) : propagatorRepMap r₁ g = propagatorRepMap r₂ g :=
  propagatorRepMapOf_congr h (Propagator.tensor g)

/-- Quotient-level action of `WiringDiagram Y Z` on a propagator on `BlackBox.tensor Y`. -/
def propagatorMapOf (θ : WiringDiagram Y Z) (g : Propagator (BlackBox.tensor Y)) : Propagator Z :=
  WiringDiagram.lift (fun r ↦ propagatorRepMapOf r g) (fun _ _ h ↦ propagatorRepMapOf_congr h g) θ

/-- Evaluation of `propagatorMapOf` on `WiringDiagram.mk r`. -/
@[simp] theorem propagatorMapOf_mk (r : WiringDiagramRep Y Z)
    (g : Propagator (BlackBox.tensor Y)) :
    propagatorMapOf (WiringDiagram.mk r) g = propagatorRepMapOf r g := rfl

/-- Quotient-level action `P(θ) : (∀ i, P(Y i)) → P(Z)` of a wiring diagram `θ : Y → Z`. -/
def propagatorMap (θ : WiringDiagram Y Z) (g : ∀ i : I, Propagator (Y i)) : Propagator Z :=
  WiringDiagram.lift (fun r ↦ propagatorRepMap r g) (fun _ _ h ↦ propagatorRepMap_congr h g) θ

/-- Evaluation of `propagatorMap` on `WiringDiagram.mk r`. -/
@[simp] theorem propagatorMap_mk (r : WiringDiagramRep Y Z) (g : ∀ i : I, Propagator (Y i)) :
    propagatorMap (WiringDiagram.mk r) g = propagatorRepMap r g := rfl

/-- `propagatorMap θ g` equals `propagatorMapOf θ (Propagator.tensor g)`. -/
theorem propagatorMap_eq_propagatorMapOf (θ : WiringDiagram Y Z)
    (g : ∀ i : I, Propagator (Y i)) :
    propagatorMap θ g = propagatorMapOf θ (Propagator.tensor g) := by
  induction θ using WiringDiagram.ind with | h r => rfl

end DefinitionAndCongr

section IdentityLaw

private lemma cascade_id_inp (Z : BlackBox.{u}) (g : ∀ _ : PUnit, Propagator Z)
    (m : List (vsetProd Z.inpVset)) :
    ((cascadeOf (WiringDiagramRep.id Z) (Propagator.tensor g) m).map
      (fun y x ↦ y (.inl x)) : List (vsetProd Z.inpVset)) = m :=
  (list_map_vsetProd_ext (v := Z.inpVset)
    (fun (y : vsetProd (supVset (fun _ : PUnit ↦ Z) Z (WiringDiagramRep.id Z).vsetDelay))
      (x : Z.inp) ↦ (y (.inl x) : Z.inpVset x))
    _root_.id ((cascadeOf (WiringDiagramRep.id Z) (Propagator.tensor g)).apply_length m)
    fun x ↦ wireProj_cascadeOf_inl (WiringDiagramRep.id Z) (Propagator.tensor g) x m).trans
    (List.map_id m)

private lemma evalProp_id_shuttleIn (Z : BlackBox.{u}) (g : ∀ _ : PUnit, Propagator Z)
    (c : List (vsetProd (supVset (fun _ : PUnit ↦ Z) Z (WiringDiagramRep.id Z).vsetDelay)))
    (u : PUnit) (z : Z.outp) :
    wireProj (.inl ⟨u, z⟩) (evalPropOf (WiringDiagramRep.id Z) (Propagator.tensor g)
      (shuttleIn (WiringDiagramRep.id Z) c)) =
      wireProj z (g PUnit.unit (c.map fun y x ↦ y (.inl x))) := by
  erw [wireProj_evalPropOf_inl, wireProj_tensor]
  obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
  have hinp : (((shuttleIn (WiringDiagramRep.id Z) c).map fun x q ↦ x (.inl q)).map
      (fun x a ↦ x ⟨PUnit.unit, a⟩) : List (vsetProd Z.inpVset)) =
      c.map (fun y x ↦ y (.inl x)) := by
    erw [List.map_map]
    refine list_map_vsetProd_ext (v := Z.inpVset) (fun x (a : Z.inp) ↦ x (.inl ⟨PUnit.unit, a⟩))
      (fun y (x : Z.inp) ↦ y (.inl x)) ((shuttleIn (WiringDiagramRep.id Z)).apply_length c)
      fun a ↦ ?_
    change wireProj (.inl ⟨PUnit.unit, a⟩) (shuttleIn (WiringDiagramRep.id Z) c) =
      wireProj (.inl a) c
    conv_lhs =>
      erw [wireProj_shuttleIn, wireProj_congr (WiringDiagramRep.id_s_inr_inl Z PUnit.unit a) c]
    exact list_map_cp_cancel _ _ _
  exact congrArg (fun xs ↦ wireProj z (g PUnit.unit xs)) hinp

/-- For nonempty `l`, `cascade (WiringDiagramRep.id Z) g l` agrees wire-by-wire with `l` on
exterior input wires `.inl x` and with `g PUnit.unit l.dropLast` on interior supply wires
`.inr (.inl ⟨PUnit.unit, z⟩)`. -/
theorem cascade_id (Z : BlackBox.{u}) (g : ∀ _ : PUnit, Propagator Z)
    {l : List (vsetProd Z.inpVset)} (hl : l ≠ []) :
    (∀ x : Z.inp, wireProj (.inl x) (cascade (WiringDiagramRep.id Z) g l) = wireProj x l) ∧
    (∀ (u : PUnit) (z : Z.outp), wireProj (.inr (.inl ⟨u, z⟩))
      (cascade (WiringDiagramRep.id Z) g l) = wireProj z (g PUnit.unit l.dropLast)) := by
  have hlpos : 1 ≤ l.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hl)
  refine ⟨fun x ↦ wireProj_cascadeOf_inl (WiringDiagramRep.id Z) (Propagator.tensor g) x l,
    fun u z ↦ ?_⟩
  erw [cascade_def, wireProj_cascadeOf_inr_pos _ _ _ hlpos, evalProp_id_shuttleIn Z g _ u z]
  exact congrArg (fun xs ↦ wireProj z (g PUnit.unit xs)) (cascade_id_inp Z g l.dropLast)

/-- Identity law for `propagatorMap`: `propagatorMap (WiringDiagram.id Z) g = g PUnit.unit`. -/
theorem propagatorMap_id (Z : BlackBox.{u}) (g : ∀ _ : PUnit, Propagator Z) :
    propagatorMap (WiringDiagram.id Z) g = g PUnit.unit := by
  rw [WiringDiagram.id_def, propagatorMap_mk, propagatorRepMap_def]
  apply propagator_wire_ext; intro l z
  rw [wireProj_propagatorRepMapOf, wireProj_congr (WiringDiagramRep.id_sOut Z z)]
  erw [evalProp_id_shuttleIn Z g _ PUnit.unit z, cascade_id_inp Z g l]
  exact list_map_cp_cancel _ _ _

/-- Function-level identity law `propagatorMap (WiringDiagram.id Z) = id`. -/
theorem propagatorMap_id_fun (Z : BlackBox.{u}) :
    propagatorMap (WiringDiagram.id Z) =
      CategoryTheory.SymmetricMulticategory.id (C := Type u) (Propagator Z) :=
  funext (propagatorMap_id Z)

end IdentityLaw

section ReindexLaw

private lemma inDemVset_reindexInDemEquiv {I I' : Type} {Y : I → BlackBox.{u}}
    (e : I' ≃ I) {D : Type} (vD : D → Pointed.{u}) (u : InDemWire (fun i' ↦ Y (e i')) D) :
    inDemVset Y vD (reindexInDemEquiv e D u) = inDemVset (fun i' ↦ Y (e i')) vD u := by
  cases u with | inl p => rcases p with ⟨i', a⟩; rfl | inr d => rfl

private lemma inSupVset_reindexInSupEquiv {I I' : Type} {Y : I → BlackBox.{u}}
    (e : I' ≃ I) {D : Type} (vD : D → Pointed.{u}) (y : InSupWire (fun i' ↦ Y (e i')) D) :
    inSupVset Y vD (reindexInSupEquiv e D y) = inSupVset (fun i' ↦ Y (e i')) vD y := by
  cases y with | inl p => rcases p with ⟨i', b⟩; rfl | inr d => rfl

private lemma tensor_reindex_wireProj {I I' : Type} [Finite I] [Finite I']
    {Y : I → BlackBox.{u}} (e : I' ≃ I) (g : ∀ i', Propagator (Y (e i')))
    {l₁ : List (vsetProd (BlackBox.tensor fun i' ↦ Y (e i')).inpVset)}
    {l₂ : List (vsetProd (BlackBox.tensor Y).inpVset)} (hlen : l₁.length = l₂.length)
    (hinp : ∀ (i' : I') (a : (Y (e i')).inp), wireProj ⟨i', a⟩ l₁ = wireProj ⟨e i', a⟩ l₂)
    (i' : I') (b : (Y (e i')).outp) :
    wireProj ⟨i', b⟩ (Propagator.tensor g l₁) = wireProj ⟨e i', b⟩
      (Propagator.tensor (e.piCongrLeft (fun i ↦ Propagator (Y i)) g) l₂) := by
  have hl : (l₁.map fun x a ↦ x ⟨i', a⟩) = l₂.map fun x a ↦ x ⟨e i', a⟩ :=
    list_map_vsetProd_ext (v := (Y (e i')).inpVset) _ _ hlen fun a ↦ by exact hinp i' a
  erw [wireProj_tensor, wireProj_tensor,
    Equiv.piCongrLeft_apply_apply (fun i ↦ Propagator (Y i)) e g i']
  exact congrArg (fun xs ↦ wireProj b (g i' xs)) hl

private lemma evalProp_shuttleIn_reindex {I I' : Type} [Finite I] [Finite I']
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I)
    (r : WiringDiagramRep Y Z) (g : ∀ i', Propagator (Y (e i')))
    {c₁ : List (vsetProd (supVset (fun i' ↦ Y (e i')) Z (r.reindex e).vsetDelay))}
    {c₂ : List (vsetProd (supVset Y Z r.vsetDelay))}
    (hc : ∀ w : SupWire (fun i' ↦ Y (e i')) Z r.Delay, wireProj w c₁ =
      (wireProj (reindexSupEquiv e r.Delay w) c₂).map
        (castPointed (supVset_reindexSupEquiv e r.vsetDelay w)))
    (hlen : c₁.length = c₂.length) (y : InSupWire (fun i' ↦ Y (e i')) r.Delay) :
    wireProj y (evalProp (r.reindex e) g (shuttleIn (r.reindex e) c₁)) =
      (wireProj (reindexInSupEquiv e r.Delay y)
          (evalProp r (e.piCongrLeft (fun i ↦ Propagator (Y i)) g) (shuttleIn r c₂))).map
        (castPointed (inSupVset_reindexInSupEquiv e r.vsetDelay y)) := by
  have hsIn : ∀ u : InDemWire (fun i' ↦ Y (e i')) r.Delay,
      wireProj u (shuttleIn (r.reindex e) c₁) = (wireProj (reindexInDemEquiv e r.Delay u)
        (shuttleIn r c₂)).map (castPointed (inDemVset_reindexInDemEquiv e r.vsetDelay u)) := by
    intro u; erw [wireProj_shuttleIn, wireProj_shuttleIn]
    let w₀ : SupWire (fun i' ↦ Y (e i')) Z r.Delay :=
      (reindexSupEquiv e r.Delay).symm (r.s (reindexDemEquiv e r.Delay (.inr u)))
    have hre_eq : reindexSupEquiv e r.Delay w₀ = r.s (.inr (reindexInDemEquiv e r.Delay u)) := by
      simp [w₀]
    erw [wireProj_congr (r.reindex_s e (.inr u)) c₁, hc w₀, wireProj_congr hre_eq c₂]
    exact list_map_cp_4_2 _ _ _ _ _ _ _
  rw [evalProp_def, evalProp_def]
  cases y with
  | inl p =>
    rcases p with ⟨i', b⟩
    erw [wireProj_evalPropOf_inl, wireProj_congr (reindexInSupEquiv_inl e r.Delay i' b),
      wireProj_evalPropOf_inl]
    have hinp : ∀ (j' : I') (a : (Y (e j')).inp),
        wireProj ⟨j', a⟩ (((shuttleIn (r.reindex e) c₁).map fun x q ↦ x (.inl q) :
          List (vsetProd (BlackBox.tensor fun k ↦ Y (e k)).inpVset))) =
          wireProj ⟨e j', a⟩ (((shuttleIn r c₂).map fun x q ↦ x (.inl q) :
            List (vsetProd (BlackBox.tensor Y).inpVset))) := by
      intro j' a; erw [wireProj_map_list, wireProj_map_list]
      have hj := hsIn (.inl ⟨j', a⟩)
      erw [wireProj_congr (reindexInDemEquiv_inl e r.Delay j' a)] at hj
      exact hj.trans (list_map_cp_cancel _ _ _)
    have hlen' :
        (((shuttleIn (r.reindex e) c₁).map fun x q ↦ x (.inl q) :
          List (vsetProd (BlackBox.tensor fun k ↦ Y (e k)).inpVset))).length =
        (((shuttleIn r c₂).map fun x q ↦ x (.inl q) :
          List (vsetProd (BlackBox.tensor Y).inpVset))).length :=
      (shuttleIn_inl_length (r.reindex e) c₁).trans (hlen.trans (shuttleIn_inl_length r c₂).symm)
    erw [tensor_reindex_wireProj e g hlen' hinp i' b]; exact (list_map_cp_cancel _ _ _).symm
  | inr d =>
    erw [wireProj_evalPropOf_inr, wireProj_congr (reindexInSupEquiv_inr e r.Delay d),
      wireProj_evalPropOf_inr]
    have hd := hsIn (.inr d); erw [wireProj_congr (reindexInDemEquiv_inr e r.Delay d)] at hd
    erw [hd.trans (list_map_cp_cancel _ _ _), delayProp_apply]
    exact (list_map_cp_cancel _ _ _).symm

private lemma cascade_reindex {I I' : Type} [Finite I] [Finite I']
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I)
    (r : WiringDiagramRep Y Z) (g : ∀ i', Propagator (Y (e i'))) :
    ∀ (n : ℕ) (l : List (vsetProd Z.inpVset)), l.length = n →
      ∀ w : SupWire (fun i' ↦ Y (e i')) Z r.Delay,
        wireProj w (cascade (r.reindex e) g l) =
          (wireProj (reindexSupEquiv e r.Delay w)
              (cascade r (e.piCongrLeft (fun i ↦ Propagator (Y i)) g) l)).map
            (castPointed (supVset_reindexSupEquiv e r.vsetDelay w)) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen w; cases l with
    | nil => rw [cascade_def, cascade_def, cascadeOf_nil, cascadeOf_nil]; erw [wireProj_nil]; rfl
    | cons a as =>
      have hih := ih (a :: as).dropLast.length (by rw [← hlen, List.length_dropLast]; simp)
        (a :: as).dropLast rfl
      have hlen' : (cascade (r.reindex e) g (a :: as).dropLast).length =
          (cascade r (e.piCongrLeft (fun i ↦ Propagator (Y i)) g) (a :: as).dropLast).length := by
        erw [HistoricalProp.apply_length, HistoricalProp.apply_length]
      have hl1 : 1 ≤ (a :: as).length := Nat.succ_le_succ (Nat.zero_le _)
      cases w with
      | inl x =>
        erw [cascade_def, cascade_def, wireProj_cascadeOf_inl,
          wireProj_congr (reindexSupEquiv_inl e r.Delay x), wireProj_cascadeOf_inl]
        exact (list_map_cp_cancel _ _ _).symm
      | inr y =>
        erw [cascade_def, cascade_def, wireProj_cascadeOf_inr_pos _ _ _ hl1,
          wireProj_congr (reindexSupEquiv_inr e r.Delay y),
          wireProj_cascadeOf_inr_pos _ _ _ hl1]
        have hev := evalProp_shuttleIn_reindex e r g hih hlen' y
        rw [evalProp_def, evalProp_def, cascade_def, cascade_def] at hev
        exact hev.trans (list_map_cp_trans _ _ _ _).symm

/-- Representative-level slot-reindexing equivariance for `propagatorRepMap`. -/
theorem propagatorRepMap_reindex {I I' : Type} [Finite I] [Finite I']
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I)
    (r : WiringDiagramRep Y Z) (g : ∀ i', Propagator (Y (e i'))) :
    propagatorRepMap (r.reindex e) g =
      propagatorRepMap r (e.piCongrLeft (fun i ↦ Propagator (Y i)) g) := by
  apply propagator_wire_ext; intro l z
  rw [propagatorRepMap_def, propagatorRepMap_def, wireProj_propagatorRepMapOf,
    wireProj_propagatorRepMapOf]
  let y₀ : InSupWire (fun i' ↦ Y (e i')) r.Delay := (r.reindex e).sOut z
  have hy₀ : reindexInSupEquiv e r.Delay y₀ = r.sOut z := by
    simp [y₀, WiringDiagramRep.reindex_sOut]
  have hc := cascade_reindex e r g l.length l rfl
  have hlen' : (cascade (r.reindex e) g l).length =
      (cascade r (e.piCongrLeft (fun i ↦ Propagator (Y i)) g) l).length := by
    erw [HistoricalProp.apply_length, HistoricalProp.apply_length]
  have hev := evalProp_shuttleIn_reindex e r g hc hlen' y₀
  rw [evalProp_def, evalProp_def, cascade_def, cascade_def] at hev
  change (wireProj y₀ _).map _ = _; erw [hev, wireProj_congr hy₀ _]
  exact list_map_cp_3_1 _ _ _ _ _

/-- Equivariance of `propagatorMap` under slot bijections `e : I' ≃ I`. -/
theorem propagatorMap_reindex {I I' : Type} [Finite I] [Finite I']
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I)
    (θ : WiringDiagram Y Z) (g : ∀ i', Propagator (Y (e i'))) :
    propagatorMap (WiringDiagram.reindex e θ) g =
      propagatorMap θ (e.piCongrLeft (fun i ↦ Propagator (Y i)) g) := by
  induction θ using WiringDiagram.ind with
  | h r => rw [WiringDiagram.reindex_mk, propagatorMap_mk, propagatorMap_mk]
           exact propagatorRepMap_reindex e r g

/-- Function-level equivariance matching `SymmetricMulticategory.reindex` in `Type u`. -/
theorem propagatorMap_reindex_fun {I I' : Type} [Finite I] [Finite I']
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I) (θ : WiringDiagram Y Z) :
    propagatorMap (WiringDiagram.reindex e θ) =
      CategoryTheory.SymmetricMulticategory.reindex (C := Type u)
        (X := fun i ↦ Propagator (Y i)) (Y := Propagator Z) e (propagatorMap θ) :=
  funext (propagatorMap_reindex e θ)

end ReindexLaw

section TensorLaw

private lemma inDemVset_tensorInDemEquiv_symm {I : Type} {J : I → Type}
    {X : ∀ i, J i → BlackBox.{u}} (D : I → Type) (vD : ∀ i, D i → Pointed.{u})
    (i : I) (u : InDemWire (X i) (D i)) :
    inDemVset (fun p : Σ i, J i ↦ X p.1 p.2) (fun p ↦ vD p.1 p.2)
        ((tensorInDemEquiv (X := X) D).symm ⟨i, u⟩) = inDemVset (X i) (vD i) u := by
  cases u with | inl p => rcases p with ⟨j, a⟩; rfl | inr d => rfl

private lemma inSupVset_tensorInSupEquiv_symm {I : Type} {J : I → Type}
    {X : ∀ i, J i → BlackBox.{u}} (D : I → Type) (vD : ∀ i, D i → Pointed.{u})
    (i : I) (y : InSupWire (X i) (D i)) :
    inSupVset (fun p : Σ i, J i ↦ X p.1 p.2) (fun p ↦ vD p.1 p.2)
        ((tensorInSupEquiv (X := X) D).symm ⟨i, y⟩) = inSupVset (X i) (vD i) y := by
  cases y with | inl p => rcases p with ⟨j, b⟩; rfl | inr d => rfl

private lemma tensor_pair_wireProj {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {X : ∀ i, J i → BlackBox.{u}} (f : ∀ i, ∀ j, Propagator (X i j))
    (i : I) {l₁ : List (vsetProd (BlackBox.tensor fun p : Σ i, J i ↦ X p.1 p.2).inpVset)}
    {l₂ : List (vsetProd (BlackBox.tensor (X i)).inpVset)} (hlen : l₁.length = l₂.length)
    (hinp : ∀ (j : J i) (a : (X i j).inp), wireProj ⟨⟨i, j⟩, a⟩ l₁ = wireProj ⟨j, a⟩ l₂)
    (j : J i) (b : (X i j).outp) :
    wireProj ⟨⟨i, j⟩, b⟩ (Propagator.tensor (fun p : Σ i, J i ↦ f p.1 p.2) l₁) =
      wireProj ⟨j, b⟩ (Propagator.tensor (f i) l₂) := by
  have hl : (l₁.map fun x a ↦ x ⟨⟨i, j⟩, a⟩) = l₂.map fun x a ↦ x ⟨j, a⟩ :=
    list_map_vsetProd_ext (v := (X i j).inpVset) _ _ hlen fun a ↦ by exact hinp j a
  erw [wireProj_tensor, wireProj_tensor]
  exact congrArg (fun xs ↦ wireProj b (f i j xs)) hl

private lemma evalProp_shuttleIn_tensor {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (X i) (Y i)) (f : ∀ i, ∀ j, Propagator (X i j)) (i : I)
    {c₁ : List (vsetProd (supVset (fun p : Σ k, J k ↦ X p.1 p.2) (BlackBox.tensor Y)
      (WiringDiagramRep.tensor φ).vsetDelay))}
    {c₂ : List (vsetProd (supVset (X i) (Y i) (φ i).vsetDelay))}
    (hc : ∀ w : SupWire (X i) (Y i) (φ i).Delay,
      wireProj ((tensorSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨i, w⟩) c₁ =
        (wireProj w c₂).map (castPointed (supVset_tensorSupEquiv_symm
          (fun k ↦ (φ k).Delay) (fun k ↦ (φ k).vsetDelay) i w).symm))
    (hlen : c₁.length = c₂.length) (y : InSupWire (X i) (φ i).Delay) :
    wireProj ((tensorInSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨i, y⟩)
        (evalPropOf (WiringDiagramRep.tensor φ)
          (Propagator.tensor (fun p : Σ i, J i ↦ f p.1 p.2))
          (shuttleIn (WiringDiagramRep.tensor φ) c₁)) =
      (wireProj y (evalProp (φ i) (f i) (shuttleIn (φ i) c₂))).map
        (castPointed (inSupVset_tensorInSupEquiv_symm (fun k ↦ (φ k).Delay)
          (fun k ↦ (φ k).vsetDelay) i y).symm) := by
  have hsIn : ∀ u : InDemWire (X i) (φ i).Delay,
      wireProj ((tensorInDemEquiv (fun k ↦ (φ k).Delay)).symm ⟨i, u⟩)
          (shuttleIn (WiringDiagramRep.tensor φ) c₁) = (wireProj u (shuttleIn (φ i) c₂)).map
        (castPointed (inDemVset_tensorInDemEquiv_symm (fun k ↦ (φ k).Delay)
          (fun k ↦ (φ k).vsetDelay) i u).symm) := by
    intro u; erw [wireProj_shuttleIn, wireProj_shuttleIn]
    have hsw : (WiringDiagramRep.tensor φ).s
          (.inr ((tensorInDemEquiv (fun k ↦ (φ k).Delay)).symm ⟨i, u⟩)) =
        (tensorSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨i, (φ i).s (.inr u)⟩ := by
      cases u with | inl p => rcases p with ⟨j, a⟩; rfl | inr d => rfl
    erw [wireProj_congr hsw c₁, hc ((φ i).s (.inr u))]
    exact list_map_cp_3_2 _ _ _ _ _ _
  rw [evalProp_def]
  cases y with
  | inl p =>
    rcases p with ⟨j, b⟩
    erw [wireProj_congr (tensorInSupEquiv_symm_inl (fun k ↦ (φ k).Delay) i j b),
      wireProj_evalPropOf_inl, wireProj_evalPropOf_inl]
    have hinp : ∀ (j' : J i) (a : (X i j').inp),
        wireProj ⟨⟨i, j'⟩, a⟩ (((shuttleIn (WiringDiagramRep.tensor φ) c₁).map fun x q ↦
          x (.inl q) : List (vsetProd (BlackBox.tensor fun p : Σ k, J k ↦ X p.1 p.2).inpVset))) =
          wireProj ⟨j', a⟩ (((shuttleIn (φ i) c₂).map fun x q ↦ x (.inl q) :
            List (vsetProd (BlackBox.tensor (X i)).inpVset))) := by
      intro j' a; erw [wireProj_map_list, wireProj_map_list]
      have hj := hsIn (.inl ⟨j', a⟩)
      erw [wireProj_congr (rfl : (tensorInDemEquiv (fun k ↦ (φ k).Delay)).symm
        ⟨i, .inl ⟨j', a⟩⟩ = .inl ⟨⟨i, j'⟩, a⟩)] at hj
      exact list_map_cp_cancel_both hj
    have hlen' :
        (((shuttleIn (WiringDiagramRep.tensor φ) c₁).map fun x q ↦ x (.inl q) :
          List (vsetProd (BlackBox.tensor fun p : Σ k, J k ↦ X p.1 p.2).inpVset))).length =
        (((shuttleIn (φ i) c₂).map fun x q ↦ x (.inl q) :
          List (vsetProd (BlackBox.tensor (X i)).inpVset))).length :=
      (shuttleIn_inl_length (WiringDiagramRep.tensor φ) c₁).trans
        (hlen.trans (shuttleIn_inl_length (φ i) c₂).symm)
    erw [tensor_pair_wireProj f i hlen' hinp j b]; exact list_map_cp_1_1 _ _ _
  | inr d =>
    erw [wireProj_congr (tensorInSupEquiv_symm_inr (fun k ↦ (φ k).Delay) i d),
      wireProj_evalPropOf_inr, wireProj_evalPropOf_inr]
    have hd := hsIn (.inr d)
    erw [wireProj_congr (rfl : (tensorInDemEquiv (fun k ↦ (φ k).Delay)).symm ⟨i, .inr d⟩ =
      .inr ⟨i, d⟩)] at hd
    erw [list_map_cp_cancel_both hd, delayProp_apply]; exact list_map_cp_1_1 _ _ _

private lemma cascade_tensor {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (X i) (Y i)) (f : ∀ i, ∀ j, Propagator (X i j)) :
    ∀ (n : ℕ) (l : List (vsetProd (BlackBox.tensor Y).inpVset)), l.length = n →
      ∀ (i : I) (w : SupWire (X i) (Y i) (φ i).Delay),
        wireProj ((tensorSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨i, w⟩)
            (cascadeOf (WiringDiagramRep.tensor φ)
              (Propagator.tensor (fun p : Σ i, J i ↦ f p.1 p.2)) l) =
          (wireProj w (cascade (φ i) (f i) (l.map fun x u ↦ x ⟨i, u⟩))).map
            (castPointed (supVset_tensorSupEquiv_symm (fun k ↦ (φ k).Delay)
              (fun k ↦ (φ k).vsetDelay) i w).symm) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen i w; cases l with
    | nil =>
      erw [cascade_def, List.map_nil, cascadeOf_nil, cascadeOf_nil, wireProj_nil, wireProj_nil]; rfl
    | cons a as =>
      have hdrop : (a :: as).dropLast.length < n := by
        rw [← hlen, List.length_dropLast]; exact Nat.sub_lt (Nat.zero_lt_succ _) Nat.one_pos
      have hih := ih (a :: as).dropLast.length hdrop (a :: as).dropLast rfl i
      have hlen' :
          (cascadeOf (WiringDiagramRep.tensor φ)
            (Propagator.tensor (fun p : Σ i, J i ↦ f p.1 p.2)) (a :: as).dropLast).length =
          (cascade (φ i) (f i) ((a :: as).dropLast.map fun x u ↦ x ⟨i, u⟩)).length := by
        erw [HistoricalProp.apply_length, HistoricalProp.apply_length, List.length_map]
      have hl1 : 1 ≤ (a :: as).length := Nat.succ_le_succ (Nat.zero_le _)
      have hl2 : 1 ≤ ((a :: as).map fun x u ↦ x ⟨i, u⟩).length := by
        erw [List.length_map]; exact Nat.succ_le_succ (Nat.zero_le _)
      cases w with
      | inl x =>
        erw [cascade_def, wireProj_congr (tensorSupEquiv_symm_inl (fun k ↦ (φ k).Delay) i x),
          wireProj_cascadeOf_inl, wireProj_cascadeOf_inl, wireProj_map_list]
        exact list_map_cp_1_1 _ _ _
      | inr y =>
        erw [cascade_def, wireProj_congr (tensorSupEquiv_symm_inr (fun k ↦ (φ k).Delay) i y),
          wireProj_cascadeOf_inr_pos _ _ _ hl1, wireProj_cascadeOf_inr_pos _ _ _ hl2,
          ← List.map_dropLast]
        have hev := evalProp_shuttleIn_tensor φ f i hih hlen' y
        rw [evalProp_def, cascade_def] at hev
        exact (congrArg (List.map _) hev).trans (list_map_cp_trans _ _ _ _)

/-- Tensor compatibility of `propagatorRepMap`: tensoring `propagatorRepMap (φ i) (f i)` equals
applying `propagatorRepMapOf` to `WiringDiagramRep.tensor φ` and the flattened tensor of `f`. -/
theorem propagatorRepMap_tensor {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (X i) (Y i)) (f : ∀ i, ∀ j, Propagator (X i j)) :
    Propagator.tensor (fun i ↦ propagatorRepMap (φ i) (f i)) =
      propagatorRepMapOf (WiringDiagramRep.tensor φ)
        (Propagator.tensor (fun p : Σ i, J i ↦ f p.1 p.2)) := by
  apply propagator_wire_ext; intro l z; rcases z with ⟨i, z⟩
  erw [wireProj_tensor, propagatorRepMap_def, wireProj_propagatorRepMapOf,
    wireProj_propagatorRepMapOf,
    wireProj_congr (WiringDiagramRep.tensor_sOut φ (⟨i, z⟩ : (BlackBox.tensor Y).outp))]
  have hc := cascade_tensor φ f l.length l rfl i
  have hlen' :
      (cascadeOf (WiringDiagramRep.tensor φ)
        (Propagator.tensor (fun p : Σ i, J i ↦ f p.1 p.2)) l).length =
      (cascade (φ i) (f i) (l.map fun x u ↦ x ⟨i, u⟩)).length := by
    erw [HistoricalProp.apply_length, HistoricalProp.apply_length, List.length_map]
  have hev := evalProp_shuttleIn_tensor φ f i hc hlen' ((φ i).sOut z)
  rw [evalProp_def, cascade_def] at hev
  exact (list_map_cp_3_1 _ _ _ _ _).symm.trans
    (congrArg (List.map _) (congrArg (List.map _) hev.symm))

/-- Quotient-level tensor compatibility of `propagatorMap` with `WiringDiagram.tensor`. -/
theorem propagatorMap_tensor {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    (φ : ∀ i, WiringDiagram (X i) (Y i)) (f : ∀ i, ∀ j, Propagator (X i j)) :
    Propagator.tensor (fun i ↦ propagatorMap (φ i) (f i)) =
      propagatorMapOf (WiringDiagram.tensor φ)
        (Propagator.tensor (fun p : Σ i, J i ↦ f p.1 p.2)) := by
  choose φr hφ using fun i ↦ Quotient.exists_rep (φ i)
  have hφ' : φ = fun i ↦ WiringDiagram.mk (φr i) := funext fun i ↦ (hφ i).symm
  rw [hφ', WiringDiagram.tensor_mk, propagatorMapOf_mk]
  simpa [propagatorMap_mk] using propagatorRepMap_tensor φr f

end TensorLaw

end PropagatorFunctorAndLaws

end Papers.arxiv_1307_6894
