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

public import Papers.arxiv_1307_6894.BlackBox
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Types.Basic

import Mathlib.Logic.Equiv.Sum

/-!
# Composition and Pushout Lemma for Temporal Wiring Diagrams

This module formalizes the pushout construction defining composition in the operad
$\mathcal{W}$ of temporal wiring diagrams from Rupel and Spivak (`arXiv:1307.6894v1`, §2.2)
together with the Fibonacci composition computation (§2.3).

## Main declarations

- `YWire`, `yWireVset`: the intermediate wire set $\mathrm{in}(Y) \amalg \mathrm{out}(Y)$ and its
  induced pointed value-set assignment.
- `pushoutE`, `pushoutG`, `pushoutF`, `pushoutH`, `pushout_comm`, `pushout_lemma`: the pushout
  span and cocone maps connecting $\mathrm{Sup}(\phi)$ and $\mathrm{Sup}(\psi)$ along
  $\mathrm{in}(Y) \amalg \mathrm{out}(Y)$, together with value-set compatibility and the
  universal property `CategoryTheory.IsPushout` in `Type 0`.
- `compTensorRep`, `compTensorRep_congr`, `compTensor`, `comp`, `comp₁`: composition on wiring
  diagram representatives, invariance under delay-node isomorphism, and the induced composition
  operations on quotient wiring diagrams.
- `fibOmegaRep`, `fibOmega`, `fibOmega_eq_mk`: explicit computation of the composite Fibonacci
  wiring diagram $\psi \circ \phi : X \to Z$.

## Source correspondence

From `main.tex` (`arXiv:1307.6894v1`):

- Lemma 2.2.7 (`lines 1206–1276`): `YWire`, `yWireVset`, `pushoutE`, `pushoutG`, `pushoutF`,
  `pushoutH`, `pushout_comm`, `pushoutE_vset`, `pushoutG_vset`, `pushoutF_vset`, `pushoutH_vset`,
  `pushout_lemma`.
- Announcement 2.2.8 (Composition formula for $\mathcal{W}$, `lines 1278–1318`): `compTensorRep`,
  `compTensorRep_congr`, `compTensor`, `comp`, `comp₁`.
- Section 2.3 Fibonacci composition display (`lines 1446–1448`): `fibOmegaRep`, `fibOmega`,
  `fibOmega_eq_mk`.
-/

@[expose] public section

namespace Papers.arxiv_1307_6894

open CategoryTheory

universe u

section PushoutSpan

/-- Intermediate interface wires `(∐ i, in(Y i)) ⨿ (∐ i, out(Y i))` forming the apex of the
composition pushout span for a family `Y : I → BlackBox.{u}`. -/
def YWire {I : Type} (Y : I → BlackBox.{u}) : Type :=
  (Σ i : I, (Y i).inp) ⊕ (Σ i : I, (Y i).outp)

/-- Definitional expansion of `YWire`. -/
lemma YWire_def {I : Type} (Y : I → BlackBox.{u}) :
    YWire Y = ((Σ i : I, (Y i).inp) ⊕ (Σ i : I, (Y i).outp)) := rfl

/-- Pointed value-set assignment on `YWire Y`. -/
def yWireVset {I : Type} (Y : I → BlackBox.{u}) : YWire Y → Pointed.{u}
  | .inl p => (Y p.1).inpVset p.2
  | .inr p => (Y p.1).outpVset p.2

/-- Definitional expansion of `yWireVset`. -/
lemma yWireVset_def {I : Type} (Y : I → BlackBox.{u}) (w : YWire Y) :
    yWireVset Y w =
      match w with
      | .inl p => (Y p.1).inpVset p.2
      | .inr p => (Y p.1).outpVset p.2 := rfl

@[simp, grind =] lemma yWireVset_inl {I : Type} (Y : I → BlackBox.{u}) (p : Σ i : I, (Y i).inp) :
    yWireVset Y (.inl p) = (Y p.1).inpVset p.2 := rfl

@[simp, grind =] lemma yWireVset_inr {I : Type} (Y : I → BlackBox.{u}) (p : Σ i : I, (Y i).outp) :
    yWireVset Y (.inr p) = (Y p.1).outpVset p.2 := rfl

section Morphisms

variable {K I : Type} [Finite K] [Finite I]
variable {X : K → BlackBox.{u}} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}

/-- The bottom horizontal pushout map `e = s_ψ|_{in(Y)} ⨿ id_{out(Y)}` from `YWire Y` into
`SupWire Y Z ψ.Delay`. -/
def pushoutE (_φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z) :
    YWire Y → SupWire Y Z ψ.Delay
  | .inl p => ψ.s (.inr (.inl p))
  | .inr p => .inr (.inl p)

/-- Definitional expansion of `pushoutE`. -/
lemma pushoutE_def (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (w : YWire Y) :
    pushoutE φ ψ w =
      match w with
      | .inl p => ψ.s (.inr (.inl p))
      | .inr p => .inr (.inl p) := rfl

@[simp, grind =] lemma pushoutE_inl (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (p : Σ i : I, (Y i).inp) :
    pushoutE φ ψ (.inl p) = ψ.s (.inr (.inl p)) := rfl

@[simp, grind =] lemma pushoutE_inr (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (p : Σ i : I, (Y i).outp) :
    pushoutE φ ψ (.inr p) = .inr (.inl p) := rfl

/-- The left vertical pushout map `g = id_{in(Y)} ⨿ s_φ|_{out(Y)}` from `YWire Y` into
`SupWire X (BlackBox.tensor Y) φ.Delay`. -/
def pushoutG (φ : WiringDiagramRep X (BlackBox.tensor Y)) (_ψ : WiringDiagramRep Y Z) :
    YWire Y → SupWire X (BlackBox.tensor Y) φ.Delay
  | .inl p => .inl p
  | .inr p => .inr (φ.sOut p)

/-- Definitional expansion of `pushoutG`. -/
lemma pushoutG_def (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (w : YWire Y) :
    pushoutG φ ψ w =
      match w with
      | .inl p => .inl p
      | .inr p => .inr (φ.sOut p) := rfl

@[simp, grind =] lemma pushoutG_inl (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (p : Σ i : I, (Y i).inp) :
    pushoutG φ ψ (.inl p) = .inl p := rfl

@[simp, grind =] lemma pushoutG_inr (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (p : Σ i : I, (Y i).outp) :
    pushoutG φ ψ (.inr p) = .inr (φ.sOut p) := rfl

/-- Internal-supply image of `InSupWire Y ψ.Delay` under the right vertical pushout map `f`,
witnessing non-instantaneity of the composite supplier assignment. -/
def pushoutFInr (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z) :
    InSupWire Y ψ.Delay → InSupWire X (φ.Delay ⊕ ψ.Delay)
  | .inl p => mapInSupWire Sum.inl (φ.sOut p)
  | .inr d => .inr (.inr d)

/-- Definitional expansion of `pushoutFInr`. -/
lemma pushoutFInr_def (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (w : InSupWire Y ψ.Delay) :
    pushoutFInr φ ψ w =
      match w with
      | .inl p => mapInSupWire Sum.inl (φ.sOut p)
      | .inr d => .inr (.inr d) := rfl

@[simp, grind =] lemma pushoutFInr_inl (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (p : Σ i : I, (Y i).outp) :
    pushoutFInr φ ψ (.inl p) = mapInSupWire Sum.inl (φ.sOut p) := rfl

@[simp, grind =] lemma pushoutFInr_inr (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (d : ψ.Delay) :
    pushoutFInr φ ψ (.inr d) = .inr (.inr d) := rfl

/-- The right vertical pushout map `f = id_{in(Z)} ⨿ s_φ|_{out(Y)} ⨿ id_{Del(ψ)}` from
`SupWire Y Z ψ.Delay` into `SupWire X Z (φ.Delay ⊕ ψ.Delay)`. -/
def pushoutF (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z) :
    SupWire Y Z ψ.Delay → SupWire X Z (φ.Delay ⊕ ψ.Delay)
  | .inl x => .inl x
  | .inr (.inl p) => .inr (mapInSupWire Sum.inl (φ.sOut p))
  | .inr (.inr d) => .inr (.inr (.inr d))

/-- Definitional expansion of `pushoutF`. -/
lemma pushoutF_def (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (w : SupWire Y Z ψ.Delay) :
    pushoutF φ ψ w =
      match w with
      | .inl x => .inl x
      | .inr (.inl p) => .inr (mapInSupWire Sum.inl (φ.sOut p))
      | .inr (.inr d) => .inr (.inr (.inr d)) := rfl

@[simp, grind =] lemma pushoutF_inl (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (x : Z.inp) :
    pushoutF φ ψ (.inl x) = .inl x := rfl

@[simp, grind =] lemma pushoutF_inr_inl (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (p : Σ i : I, (Y i).outp) :
    pushoutF φ ψ (.inr (.inl p)) = .inr (mapInSupWire Sum.inl (φ.sOut p)) := rfl

@[simp, grind =] lemma pushoutF_inr_inr (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (d : ψ.Delay) :
    pushoutF φ ψ (.inr (.inr d)) = .inr (.inr (.inr d)) := rfl

@[simp, grind =] lemma pushoutF_inr (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (w : InSupWire Y ψ.Delay) :
    pushoutF φ ψ (.inr w) = .inr (pushoutFInr φ ψ w) := by
  cases w <;> rfl

/-- The top horizontal pushout map `h = (f ∘ s_ψ)|_{in(Y)} ⨿ id_{out(X)} ⨿ id_{Del(φ)}` from
`SupWire X (BlackBox.tensor Y) φ.Delay` into `SupWire X Z (φ.Delay ⊕ ψ.Delay)`. -/
def pushoutH (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z) :
    SupWire X (BlackBox.tensor Y) φ.Delay → SupWire X Z (φ.Delay ⊕ ψ.Delay)
  | .inl p => pushoutF φ ψ (ψ.s (.inr (.inl p)))
  | .inr (.inl p) => .inr (.inl p)
  | .inr (.inr d) => .inr (.inr (.inl d))

/-- Definitional expansion of `pushoutH`. -/
lemma pushoutH_def (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (w : SupWire X (BlackBox.tensor Y) φ.Delay) :
    pushoutH φ ψ w =
      match w with
      | .inl p => pushoutF φ ψ (ψ.s (.inr (.inl p)))
      | .inr (.inl p) => .inr (.inl p)
      | .inr (.inr d) => .inr (.inr (.inl d)) := rfl

@[simp, grind =] lemma pushoutH_inl (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (p : (BlackBox.tensor Y).inp) :
    pushoutH φ ψ (.inl p) = pushoutF φ ψ (ψ.s (.inr (.inl p))) := rfl

@[simp, grind =] lemma pushoutH_inr_inl (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (p : Σ k : K, (X k).outp) :
    pushoutH φ ψ (.inr (.inl p)) = .inr (.inl p) := rfl

@[simp, grind =] lemma pushoutH_inr_inr (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (d : φ.Delay) :
    pushoutH φ ψ (.inr (.inr d)) = .inr (.inr (.inl d)) := rfl

@[simp, grind =] lemma pushoutH_inr (φ : WiringDiagramRep X (BlackBox.tensor Y))
    (ψ : WiringDiagramRep Y Z) (w : InSupWire X φ.Delay) :
    pushoutH φ ψ (.inr w) = .inr (mapInSupWire Sum.inl w) := by
  cases w <;> rfl

/-- Commutativity of the pushout square `f ∘ e = h ∘ g`. -/
lemma pushout_comm (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (w : YWire Y) : pushoutF φ ψ (pushoutE φ ψ w) = pushoutH φ ψ (pushoutG φ ψ w) := by
  cases w with
  | inl p => rfl
  | inr p => rw [pushoutE_inr, pushoutF_inr_inl, pushoutG_inr, pushoutH_inr]

/-- Value-set compatibility of `pushoutE`. -/
lemma pushoutE_vset (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (w : YWire Y) : supVset Y Z ψ.vsetDelay (pushoutE φ ψ w) = yWireVset Y w := by
  cases w with
  | inl p => exact ψ.vset_comp (.inr (.inl p))
  | inr p => rfl

/-- Value-set compatibility of `pushoutG`. -/
lemma pushoutG_vset (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (w : YWire Y) :
    supVset X (BlackBox.tensor Y) φ.vsetDelay (pushoutG φ ψ w) = yWireVset Y w := by
  cases w with
  | inl p =>
    exact (supVset_inl X (BlackBox.tensor Y) φ.vsetDelay p).trans
      (BlackBox.tensor_inpVset Y p.1 p.2)
  | inr p =>
    exact (supVset_inr X (BlackBox.tensor Y) φ.vsetDelay (φ.sOut p)).trans
      ((φ.sOut_vset p).trans (BlackBox.tensor_outpVset Y p.1 p.2))

/-- Value-set compatibility of `pushoutFInr`. -/
lemma pushoutFInr_vset (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (w : InSupWire Y ψ.Delay) :
    inSupVset X (Sum.elim φ.vsetDelay ψ.vsetDelay) (pushoutFInr φ ψ w) =
      inSupVset Y ψ.vsetDelay w := by
  cases w with
  | inl p =>
    exact (inSupVset_mapInSupWire φ.vsetDelay (Sum.elim φ.vsetDelay ψ.vsetDelay)
      Sum.inl (fun _ ↦ rfl) (φ.sOut p)).trans
      ((φ.sOut_vset p).trans (BlackBox.tensor_outpVset Y p.1 p.2))
  | inr d => rfl

/-- Value-set compatibility of `pushoutF`. -/
lemma pushoutF_vset (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (w : SupWire Y Z ψ.Delay) :
    supVset X Z (Sum.elim φ.vsetDelay ψ.vsetDelay) (pushoutF φ ψ w) =
      supVset Y Z ψ.vsetDelay w := by
  cases w with
  | inl x => rfl
  | inr y => rw [pushoutF_inr, supVset_inr, supVset_inr, pushoutFInr_vset]

/-- Value-set compatibility of `pushoutH`. -/
lemma pushoutH_vset (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z)
    (w : SupWire X (BlackBox.tensor Y) φ.Delay) :
    supVset X Z (Sum.elim φ.vsetDelay ψ.vsetDelay) (pushoutH φ ψ w) =
      supVset X (BlackBox.tensor Y) φ.vsetDelay w := by
  cases w with
  | inl p =>
    exact (pushoutF_vset φ ψ (ψ.s (.inr (.inl p)))).trans
      ((ψ.vset_comp (.inr (.inl p))).trans (BlackBox.tensor_inpVset Y p.1 p.2).symm)
  | inr y =>
    cases y with
    | inl k => rfl
    | inr d => rfl

/-- Pushout lemma (`lemma:pushout lemma`): the square formed by `pushoutE`, `pushoutG`,
`pushoutF`, and `pushoutH` is a pushout in `Type 0`. -/
theorem pushout_lemma (φ : WiringDiagramRep X (BlackBox.tensor Y)) (ψ : WiringDiagramRep Y Z) :
    CategoryTheory.IsPushout
      (↾(pushoutE φ ψ)) (↾(pushoutG φ ψ))
      (↾(pushoutF φ ψ)) (↾(pushoutH φ ψ)) := by
  refine CategoryTheory.IsPushout.mk' ?_ ?_ ?_
  · ext w
    exact pushout_comm φ ψ w
  · intro Q α₁ α₂ h₁ h₂
    ext w
    rcases w with x | (k | (dφ | dψ))
    · exact types_congr_hom h₁ (.inl x)
    · exact types_congr_hom h₂ (.inr (.inl k))
    · exact types_congr_hom h₂ (.inr (.inr dφ))
    · exact types_congr_hom h₁ (.inr (.inr dψ))
  · intro Q a b w
    let αFun : SupWire X Z (φ.Delay ⊕ ψ.Delay) → Q
      | .inl x => a (.inl x)
      | .inr (.inl k) => b (.inr (.inl k))
      | .inr (.inr (.inl dφ)) => b (.inr (.inr dφ))
      | .inr (.inr (.inr dψ)) => a (.inr (.inr dψ))
    have hα_in : ∀ y : InSupWire X φ.Delay,
        αFun (.inr (mapInSupWire Sum.inl y)) = b (.inr y) := by
      rintro (k | dφ) <;> rfl
    have hF : ↾(pushoutF φ ψ) ≫ ↾αFun = a := by
      ext u
      rcases u with x | (p | dψ)
      · rfl
      · change αFun (pushoutF φ ψ (.inr (.inl p))) = a (.inr (.inl p))
        rw [pushoutF_inr_inl, hα_in]
        exact (types_congr_hom w (.inr p)).symm
      · rfl
    have hH : ↾(pushoutH φ ψ) ≫ ↾αFun = b := by
      ext v
      rcases v with p | (k | dφ)
      · change αFun (pushoutF φ ψ (ψ.s (.inr (.inl p)))) = b (.inl p)
        have hcomp := types_congr_hom hF (ψ.s (.inr (.inl p)))
        have hcomm := types_congr_hom w (.inl p)
        exact hcomp.trans hcomm
      · rfl
      · rfl
    exact ⟨↾αFun, hF, hH⟩

end Morphisms

end PushoutSpan

section Composition

section CompTensor

variable {K I : Type} [Finite K] [Finite I]
variable {X : K → BlackBox.{u}} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}

/-- Composition of a wiring diagram representative `ψ : Y → Z` with
`φ : (⨂ k, X k) → (⨂ i, Y i)`, with delay set `φ.Delay ⊕ ψ.Delay` and supplier assignment
defined via the pushout maps `pushoutF` and `pushoutH`. -/
def compTensorRep (ψ : WiringDiagramRep Y Z)
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) : WiringDiagramRep X Z where
  Delay := φ.Delay ⊕ ψ.Delay
  vsetDelay := Sum.elim φ.vsetDelay ψ.vsetDelay
  s
    | .inl z => pushoutF φ ψ (ψ.s (.inl z))
    | .inr (.inl x) => pushoutH φ ψ (φ.s (.inr (.inl x)))
    | .inr (.inr (.inl dφ)) => pushoutH φ ψ (φ.s (.inr (.inr dφ)))
    | .inr (.inr (.inr dψ)) => pushoutF φ ψ (ψ.s (.inr (.inr dψ)))
  vset_comp d := by
    rcases d with z | (x | (dφ | dψ))
    · exact (pushoutF_vset φ ψ (ψ.s (.inl z))).trans (ψ.vset_comp (.inl z))
    · exact (pushoutH_vset φ ψ (φ.s (.inr (.inl x)))).trans (φ.vset_comp (.inr (.inl x)))
    · exact (pushoutH_vset φ ψ (φ.s (.inr (.inr dφ)))).trans (φ.vset_comp (.inr (.inr dφ)))
    · exact (pushoutF_vset φ ψ (ψ.s (.inr (.inr dψ)))).trans (ψ.vset_comp (.inr (.inr dψ)))
  non_inst z :=
    ⟨pushoutFInr φ ψ (ψ.sOut z),
      (congrArg (pushoutF φ ψ) (ψ.s_inl_eq z)).trans (pushoutF_inr φ ψ (ψ.sOut z))⟩

@[simp, grind =] lemma compTensorRep_delay (ψ : WiringDiagramRep Y Z)
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) :
    (compTensorRep ψ φ).Delay = (φ.Delay ⊕ ψ.Delay) := rfl

@[simp, grind =] lemma compTensorRep_vsetDelay (ψ : WiringDiagramRep Y Z)
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) :
    (compTensorRep ψ φ).vsetDelay = Sum.elim φ.vsetDelay ψ.vsetDelay := rfl

@[simp, grind =] lemma compTensorRep_s_inl (ψ : WiringDiagramRep Y Z)
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (z : Z.outp) :
    (compTensorRep ψ φ).s (.inl z) = pushoutF φ ψ (ψ.s (.inl z)) := rfl

@[simp, grind =] lemma compTensorRep_s_inr_inl (ψ : WiringDiagramRep Y Z)
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (x : Σ k : K, (X k).inp) :
    (compTensorRep ψ φ).s (.inr (.inl x)) = pushoutH φ ψ (φ.s (.inr (.inl x))) := rfl

@[simp, grind =] lemma compTensorRep_s_inr_inr_inl (ψ : WiringDiagramRep Y Z)
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (dφ : φ.Delay) :
    (compTensorRep ψ φ).s (.inr (.inr (.inl dφ))) = pushoutH φ ψ (φ.s (.inr (.inr dφ))) := rfl

@[simp, grind =] lemma compTensorRep_s_inr_inr_inr (ψ : WiringDiagramRep Y Z)
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (dψ : ψ.Delay) :
    (compTensorRep ψ φ).s (.inr (.inr (.inr dψ))) = pushoutF φ ψ (ψ.s (.inr (.inr dψ))) := rfl

@[simp, grind =] lemma compTensorRep_sOut (ψ : WiringDiagramRep Y Z)
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) (z : Z.outp) :
    (compTensorRep ψ φ).sOut z = pushoutFInr φ ψ (ψ.sOut z) :=
  Sum.inr.inj (((compTensorRep ψ φ).s_inl_eq z).symm.trans
    ((congrArg (pushoutF φ ψ) (ψ.s_inl_eq z)).trans (pushoutF_inr φ ψ (ψ.sOut z))))

private lemma pushoutF_mapSupWire
    {φ₁ φ₂ : WiringDiagramRep X (BlackBox.tensor Y)}
    {ψ₁ ψ₂ : WiringDiagramRep Y Z}
    (eφ : φ₁.Delay ≃ φ₂.Delay) (eψ : ψ₁.Delay ≃ ψ₂.Delay)
    (hsφ : ∀ d, mapSupWire (Y := X) (Z := BlackBox.tensor Y) eφ (φ₁.s d) =
      φ₂.s (mapDemWire eφ d))
    (w : SupWire Y Z ψ₁.Delay) :
    mapSupWire (Y := X) (Z := Z) (Sum.map ⇑eφ ⇑eψ) (pushoutF φ₁ ψ₁ w) =
      pushoutF φ₂ ψ₂ (mapSupWire eψ w) := by
  rcases w with x | (p | dψ)
  · rfl
  · refine congrArg Sum.inr ?_
    exact (mapInSupWire_comp (Sum.map ⇑eφ ⇑eψ) Sum.inl (φ₁.sOut p)).trans
      ((mapInSupWire_comp Sum.inl (⇑eφ) (φ₁.sOut p)).symm.trans
        (congrArg (mapInSupWire Sum.inl) (WiringDiagramRep.Equiv.sOut_eq eφ hsφ p).symm))
  · rfl

private lemma pushoutH_mapSupWire
    {φ₁ φ₂ : WiringDiagramRep X (BlackBox.tensor Y)}
    {ψ₁ ψ₂ : WiringDiagramRep Y Z}
    (eφ : φ₁.Delay ≃ φ₂.Delay) (eψ : ψ₁.Delay ≃ ψ₂.Delay)
    (hsφ : ∀ d, mapSupWire (Y := X) (Z := BlackBox.tensor Y) eφ (φ₁.s d) =
      φ₂.s (mapDemWire eφ d))
    (hsψ : ∀ d, mapSupWire (Y := Y) (Z := Z) eψ (ψ₁.s d) = ψ₂.s (mapDemWire eψ d))
    (w : SupWire X (BlackBox.tensor Y) φ₁.Delay) :
    mapSupWire (Y := X) (Z := Z) (Sum.map ⇑eφ ⇑eψ) (pushoutH φ₁ ψ₁ w) =
      pushoutH φ₂ ψ₂ (mapSupWire eφ w) := by
  rcases w with p | (k | dφ)
  · exact (pushoutF_mapSupWire eφ eψ hsφ (ψ₁.s (.inr (.inl p)))).trans
      (congrArg (pushoutF φ₂ ψ₂) (hsψ (.inr (.inl p))))
  · rfl
  · rfl

/-- Composition of representatives preserves delay-node isomorphism equivalence. -/
lemma compTensorRep_congr {ψ₁ ψ₂ : WiringDiagramRep Y Z}
    {φ₁ φ₂ : WiringDiagramRep X (BlackBox.tensor Y)}
    (hψ : ψ₁.Equiv ψ₂) (hφ : φ₁.Equiv φ₂) :
    (compTensorRep ψ₁ φ₁).Equiv (compTensorRep ψ₂ φ₂) := by
  obtain ⟨eψ, hvψ, hsψ⟩ := hψ
  obtain ⟨eφ, hvφ, hsφ⟩ := hφ
  refine ⟨_root_.Equiv.sumCongr eφ eψ, ?_, ?_⟩
  · rintro (dφ | dψ)
    · exact hvφ dφ
    · exact hvψ dψ
  · change ∀ d : DemWire X Z (φ₁.Delay ⊕ ψ₁.Delay),
      mapSupWire (Y := X) (Z := Z) (Sum.map ⇑eφ ⇑eψ) ((compTensorRep ψ₁ φ₁).s d) =
        (compTensorRep ψ₂ φ₂).s (mapDemWire (Sum.map ⇑eφ ⇑eψ) d)
    intro d
    rcases d with z | (x | (dφ | dψ))
    · exact (pushoutF_mapSupWire eφ eψ hsφ (ψ₁.s (.inl z))).trans
        (congrArg (pushoutF φ₂ ψ₂) (hsψ (.inl z)))
    · exact (pushoutH_mapSupWire eφ eψ hsφ hsψ (φ₁.s (.inr (.inl x)))).trans
        (congrArg (pushoutH φ₂ ψ₂) (hsφ (.inr (.inl x))))
    · exact (pushoutH_mapSupWire eφ eψ hsφ hsψ (φ₁.s (.inr (.inr dφ)))).trans
        (congrArg (pushoutH φ₂ ψ₂) (hsφ (.inr (.inr dφ))))
    · exact (pushoutF_mapSupWire eφ eψ hsφ (ψ₁.s (.inr (.inr dψ)))).trans
        (congrArg (pushoutF φ₂ ψ₂) (hsψ (.inr (.inr dψ))))

/-- Composition of quotient wiring diagrams `ψ : Y → Z` and `φ : (⨂ k, X k) → (⨂ i, Y i)`. -/
def compTensor (ψ : WiringDiagram Y Z) (φ : WiringDiagram X (BlackBox.tensor Y)) :
    WiringDiagram X Z :=
  WiringDiagram.lift₂ (fun rψ rφ ↦ WiringDiagram.mk (compTensorRep rψ rφ))
    (fun _ _ _ _ hψ hφ ↦ WiringDiagram.sound (compTensorRep_congr hψ hφ)) ψ φ

/-- Definitional expansion of `compTensor`. -/
lemma compTensor_def (ψ : WiringDiagram Y Z) (φ : WiringDiagram X (BlackBox.tensor Y)) :
    compTensor ψ φ =
      WiringDiagram.lift₂ (fun rψ rφ ↦ WiringDiagram.mk (compTensorRep rψ rφ))
        (fun _ _ _ _ hψ hφ ↦ WiringDiagram.sound (compTensorRep_congr hψ hφ)) ψ φ := rfl

@[simp] lemma compTensor_mk (ψ : WiringDiagramRep Y Z)
    (φ : WiringDiagramRep X (BlackBox.tensor Y)) :
    compTensor (WiringDiagram.mk ψ) (WiringDiagram.mk φ) =
      WiringDiagram.mk (compTensorRep ψ φ) := rfl

end CompTensor

/-- Operadic composition `comp ψ φ` in `𝒲` (Announcement 2.2.8), composing `ψ : Y → Z` with
an `I`-indexed family `φ i : X i → Y i`. -/
noncomputable def comp {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {X : (i : I) → J i → BlackBox.{u}}
    (ψ : WiringDiagram Y Z) (φ : ∀ i, WiringDiagram (X i) (Y i)) :
    WiringDiagram (fun p : Σ i, J i ↦ X p.1 p.2) Z :=
  compTensor ψ (WiringDiagram.tensor φ)

/-- Definitional expansion of `comp`. -/
lemma comp_def {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {X : (i : I) → J i → BlackBox.{u}}
    (ψ : WiringDiagram Y Z) (φ : ∀ i, WiringDiagram (X i) (Y i)) :
    comp ψ φ = compTensor ψ (WiringDiagram.tensor φ) := rfl

@[simp] lemma comp_mk {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {X : (i : I) → J i → BlackBox.{u}}
    (ψ : WiringDiagramRep Y Z) (φ : ∀ i, WiringDiagramRep (X i) (Y i)) :
    comp (WiringDiagram.mk ψ) (fun i ↦ WiringDiagram.mk (φ i)) =
      WiringDiagram.mk (compTensorRep ψ (WiringDiagramRep.tensor φ)) := by
  rw [comp_def, WiringDiagram.tensor_mk, compTensor_mk]

/-- Unary composition `comp₁ ψ φ : X → Z` of unary wiring diagrams `ψ : Y → Z` and
`φ : X → Y`. -/
noncomputable def comp₁ {X Y Z : BlackBox.{u}}
    (ψ : WiringDiagram₁ Y Z) (φ : WiringDiagram₁ X Y) : WiringDiagram₁ X Z :=
  WiringDiagram.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
    (comp ψ (fun _ ↦ φ))

/-- Definitional expansion of `comp₁`. -/
lemma comp₁_def {X Y Z : BlackBox.{u}} (ψ : WiringDiagram₁ Y Z) (φ : WiringDiagram₁ X Y) :
    comp₁ ψ φ =
      WiringDiagram.reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm
        (comp ψ (fun _ ↦ φ)) := rfl

@[simp] lemma comp₁_mk {X Y Z : BlackBox.{u}} (ψ : WDRep₁ Y Z) (φ : WDRep₁ X Y) :
    comp₁ (WiringDiagram.mk ψ) (WiringDiagram.mk φ) =
      WiringDiagram.mk
        ((compTensorRep ψ (WiringDiagramRep.tensor (fun _ : PUnit ↦ φ))).reindex
          (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)).symm) := by
  rw [comp₁_def, comp_mk, WiringDiagram.reindex_mk]

end Composition

section FibonacciExample

/-- Explicit representative for the composite Fibonacci wiring diagram `ω : fibX → fibZ` with
singleton delay set `{d_ψ}` valued in `natPointed` and supplier assignment
`c_Z ↦ d_ψ`, `a_X ↦ d_ψ`, `b_X ↦ c_X`, `d_ψ ↦ c_X` (Section 2.3, `main.tex:1446`). -/
def fibOmegaRep : WDRep₁ fibX fibZ where
  Delay := PUnit
  vsetDelay _ := natPointed
  s
    | .inl .c => .inr (.inr PUnit.unit)
    | .inr (.inl ⟨_, .a⟩) => .inr (.inr PUnit.unit)
    | .inr (.inl ⟨_, .b⟩) => .inr (.inl ⟨PUnit.unit, .c⟩)
    | .inr (.inr _) => .inr (.inl ⟨PUnit.unit, .c⟩)
  vset_comp
    | .inl .c => rfl
    | .inr (.inl ⟨_, .a⟩) => rfl
    | .inr (.inl ⟨_, .b⟩) => rfl
    | .inr (.inr _) => rfl
  non_inst
    | .c => ⟨.inr PUnit.unit, rfl⟩

@[simp, grind =] lemma fibOmegaRep_delay : fibOmegaRep.Delay = PUnit := rfl

@[simp, grind =] lemma fibOmegaRep_vsetDelay (d : PUnit) :
    fibOmegaRep.vsetDelay d = natPointed := rfl

@[simp, grind =] lemma fibOmegaRep_s_inl :
    fibOmegaRep.s (.inl .c) = .inr (.inr PUnit.unit) := rfl

@[simp, grind =] lemma fibOmegaRep_s_inr_inl_a (u : PUnit) :
    fibOmegaRep.s (.inr (.inl ⟨u, .a⟩)) = .inr (.inr PUnit.unit) := rfl

@[simp, grind =] lemma fibOmegaRep_s_inr_inl_b (u : PUnit) :
    fibOmegaRep.s (.inr (.inl ⟨u, .b⟩)) = .inr (.inl ⟨PUnit.unit, .c⟩) := rfl

@[simp, grind =] lemma fibOmegaRep_s_inr_inr (d : PUnit) :
    fibOmegaRep.s (.inr (.inr d)) = .inr (.inl ⟨PUnit.unit, .c⟩) := rfl

@[simp, grind =] lemma fibOmegaRep_sOut : fibOmegaRep.sOut .c = .inr PUnit.unit :=
  Sum.inr.inj (fibOmegaRep.s_inl_eq .c).symm

/-- Composite Fibonacci wiring diagram `ω := fibPsi ∘ fibPhi : fibX → fibZ`. -/
noncomputable def fibOmega : WiringDiagram₁ fibX fibZ := comp₁ fibPsi fibPhi

/-- Definitional expansion of `fibOmega`. -/
lemma fibOmega_def : fibOmega = comp₁ fibPsi fibPhi := rfl

private lemma reindexInSupEquiv_symm_inl_apply {I I' : Type} {Y : I → BlackBox.{u}}
    (e : I' ≃ I) (D : Type) (i' : I') (b : (Y (e i')).outp) :
    (reindexInSupEquiv (Y := Y) e D).symm (.inl ⟨e i', b⟩) = .inl ⟨i', b⟩ :=
  (reindexInSupEquiv e D).symm_apply_eq.mpr (reindexInSupEquiv_inl e D i' b).symm

/-- Verification of the Section 2.3 Fibonacci composition display (`main.tex:1446`):
`comp₁ fibPsi fibPhi` equals the explicit quotient wiring diagram `WiringDiagram.mk fibOmegaRep`. -/
theorem fibOmega_eq_mk : fibOmega = WiringDiagram.mk fibOmegaRep := by
  rw [fibOmega_def, fibPsi_def, fibPhi_def, comp₁_mk]
  apply WiringDiagram.sound
  let e : ((Σ _ : PUnit, PEmpty) ⊕ PUnit) ≃ PUnit :=
    { toFun := fun
        | .inl ⟨_, d⟩ => PEmpty.elim d
        | .inr d => d
      invFun := fun d ↦ .inr d
      left_inv := fun
        | .inl ⟨_, d⟩ => PEmpty.elim d
        | .inr _ => rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨e, ?_, ?_⟩
  · rintro (⟨_, d⟩ | d)
    · exact PEmpty.elim d
    · rfl
  · let e₀ := Equiv.uniqueSigma (α := PUnit) (fun _ ↦ PUnit)
    let rφ := WiringDiagramRep.tensor (fun _ : PUnit ↦ fibPhiRep)
    let rω := (compTensorRep fibPsiRep rφ).reindex e₀.symm
    change ∀ d : DemWire (fun _ : PUnit ↦ fibX) fibZ ((Σ _ : PUnit, PEmpty) ⊕ PUnit),
      mapSupWire (Y := fun _ : PUnit ↦ fibX) (Z := fibZ) (⇑e) (rω.s d) =
        fibOmegaRep.s (mapDemWire (⇑e) d)
    intro d
    rcases d with z | (⟨u, x⟩ | (⟨u, dφ⟩ | dψ))
    · cases z
      have h1 : (compTensorRep fibPsiRep rφ).s (.inl .c) = .inr (.inr (.inr PUnit.unit)) :=
        (compTensorRep_s_inl fibPsiRep rφ .c).trans
          ((congrArg (pushoutF rφ fibPsiRep) fibPsiRep_s_inl).trans
            (pushoutF_inr_inr rφ fibPsiRep PUnit.unit))
      have h2 : rω.s (.inl .c) = .inr (.inr (.inr PUnit.unit)) :=
        (WiringDiagramRep.reindex_s e₀.symm (compTensorRep fibPsiRep rφ) (.inl .c)).trans
          ((congrArg (reindexSupEquiv e₀.symm _).symm h1).trans
            ((reindexSupEquiv_symm_inr e₀.symm _ _).trans
              (congrArg Sum.inr (reindexInSupEquiv_symm_inr e₀.symm _ _))))
      exact (congrArg (mapSupWire (⇑e)) h2).trans rfl
    · cases u
      cases x
      · have hφ : rφ.s (.inr (.inl ⟨⟨PUnit.unit, PUnit.unit⟩, FibXInp.a⟩)) =
            .inl ⟨PUnit.unit, FibYInp.a⟩ :=
          (WiringDiagramRep.tensor_s_inr_inl (fun _ : PUnit ↦ fibPhiRep)
            PUnit.unit PUnit.unit FibXInp.a).trans
            ((congrArg (tensorSupEquiv _).symm
              (congrArg (Sigma.mk PUnit.unit) (fibPhiRep_s_inr_inl_a PUnit.unit))).trans
              (tensorSupEquiv_symm_inl (X := fun _ _ ↦ fibX) (Y := fun _ ↦ fibY)
                _ PUnit.unit FibYInp.a))
        have h1 : (compTensorRep fibPsiRep rφ).s
            (.inr (.inl ⟨⟨PUnit.unit, PUnit.unit⟩, FibXInp.a⟩)) =
            .inr (.inr (.inr PUnit.unit)) :=
          (compTensorRep_s_inr_inl fibPsiRep rφ ⟨⟨PUnit.unit, PUnit.unit⟩, FibXInp.a⟩).trans
            ((congrArg (pushoutH rφ fibPsiRep) hφ).trans
              ((pushoutH_inl rφ fibPsiRep ⟨PUnit.unit, FibYInp.a⟩).trans
                ((congrArg (pushoutF rφ fibPsiRep) (fibPsiRep_s_inr_inl PUnit.unit)).trans
                  (pushoutF_inr_inr rφ fibPsiRep PUnit.unit))))
        have h2 : rω.s (.inr (.inl ⟨PUnit.unit, FibXInp.a⟩)) = .inr (.inr (.inr PUnit.unit)) :=
          (WiringDiagramRep.reindex_s e₀.symm (compTensorRep fibPsiRep rφ)
            (.inr (.inl ⟨PUnit.unit, FibXInp.a⟩))).trans
            ((congrArg (reindexSupEquiv e₀.symm _).symm h1).trans
              ((reindexSupEquiv_symm_inr e₀.symm _ _).trans
                (congrArg Sum.inr (reindexInSupEquiv_symm_inr e₀.symm _ _))))
        exact (congrArg (mapSupWire (⇑e)) h2).trans rfl
      · have hφ : rφ.s (.inr (.inl ⟨⟨PUnit.unit, PUnit.unit⟩, FibXInp.b⟩)) =
            .inr (.inl ⟨⟨PUnit.unit, PUnit.unit⟩, FibXOutp.c⟩) :=
          (WiringDiagramRep.tensor_s_inr_inl (fun _ : PUnit ↦ fibPhiRep)
            PUnit.unit PUnit.unit FibXInp.b).trans
            ((congrArg (tensorSupEquiv _).symm
              (congrArg (Sigma.mk PUnit.unit) (fibPhiRep_s_inr_inl_b PUnit.unit))).trans
              ((tensorSupEquiv_symm_inr _ PUnit.unit _).trans
                (congrArg Sum.inr
                  (tensorInSupEquiv_symm_inl (I := PUnit) (J := fun _ ↦ PUnit)
                    (X := fun _ _ ↦ fibX) (fun _ : PUnit ↦ fibPhiRep.Delay)
                    PUnit.unit PUnit.unit FibXOutp.c))))
        have h1 : (compTensorRep fibPsiRep rφ).s
            (.inr (.inl ⟨⟨PUnit.unit, PUnit.unit⟩, FibXInp.b⟩)) =
            .inr (.inl ⟨e₀.symm PUnit.unit, FibXOutp.c⟩) :=
          (compTensorRep_s_inr_inl fibPsiRep rφ ⟨⟨PUnit.unit, PUnit.unit⟩, FibXInp.b⟩).trans
            ((congrArg (pushoutH rφ fibPsiRep) hφ).trans
              (pushoutH_inr_inl rφ fibPsiRep ⟨⟨PUnit.unit, PUnit.unit⟩, FibXOutp.c⟩))
        have h2 : rω.s (.inr (.inl ⟨PUnit.unit, FibXInp.b⟩)) =
            .inr (.inl ⟨PUnit.unit, FibXOutp.c⟩) :=
          (WiringDiagramRep.reindex_s e₀.symm (compTensorRep fibPsiRep rφ)
            (.inr (.inl ⟨PUnit.unit, FibXInp.b⟩))).trans
            ((congrArg (reindexSupEquiv e₀.symm _).symm h1).trans
              ((reindexSupEquiv_symm_inr e₀.symm _ _).trans
                (congrArg Sum.inr
                  (reindexInSupEquiv_symm_inl_apply (Y := fun _ : Σ _ : PUnit, PUnit ↦ fibX)
                    e₀.symm (compTensorRep fibPsiRep rφ).Delay PUnit.unit FibXOutp.c))))
        exact (congrArg (mapSupWire (⇑e)) h2).trans rfl
    · exact PEmpty.elim dφ
    · cases dψ
      have hφ : rφ.sOut ⟨PUnit.unit, FibYOutp.c⟩ = .inl ⟨e₀.symm PUnit.unit, FibXOutp.c⟩ :=
        (WiringDiagramRep.tensor_sOut (fun _ : PUnit ↦ fibPhiRep) ⟨PUnit.unit, FibYOutp.c⟩).trans
          ((congrArg (tensorInSupEquiv _).symm
            (congrArg (Sigma.mk PUnit.unit) fibPhiRep_sOut)).trans
            (tensorInSupEquiv_symm_inl (I := PUnit) (J := fun _ ↦ PUnit)
              (X := fun _ _ ↦ fibX) (fun _ : PUnit ↦ fibPhiRep.Delay)
              PUnit.unit PUnit.unit FibXOutp.c))
      have h1 : (compTensorRep fibPsiRep rφ).s (.inr (.inr (.inr PUnit.unit))) =
          .inr (.inl ⟨e₀.symm PUnit.unit, FibXOutp.c⟩) :=
        (compTensorRep_s_inr_inr_inr fibPsiRep rφ PUnit.unit).trans
          ((congrArg (pushoutF rφ fibPsiRep) (fibPsiRep_s_inr_inr PUnit.unit)).trans
            ((pushoutF_inr_inl rφ fibPsiRep ⟨PUnit.unit, FibYOutp.c⟩).trans
              (congrArg Sum.inr (congrArg (mapInSupWire Sum.inl) hφ))))
      have h2 : rω.s (.inr (.inr (.inr PUnit.unit))) = .inr (.inl ⟨PUnit.unit, FibXOutp.c⟩) :=
        (WiringDiagramRep.reindex_s e₀.symm (compTensorRep fibPsiRep rφ)
          (.inr (.inr (.inr PUnit.unit)))).trans
          ((congrArg (reindexSupEquiv e₀.symm _).symm h1).trans
            ((reindexSupEquiv_symm_inr e₀.symm _ _).trans
              (congrArg Sum.inr
                (reindexInSupEquiv_symm_inl_apply (Y := fun _ : Σ _ : PUnit, PUnit ↦ fibX)
                  e₀.symm (compTensorRep fibPsiRep rφ).Delay PUnit.unit FibXOutp.c))))
      exact (congrArg (mapSupWire (⇑e)) h2).trans rfl

end FibonacciExample

end Papers.arxiv_1307_6894
