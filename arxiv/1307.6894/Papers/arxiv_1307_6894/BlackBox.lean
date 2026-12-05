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

public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.CategoryTheory.Category.Pointed

import Mathlib.Data.Quot
import Mathlib.Logic.Equiv.Sum

/-!
# Black Boxes and Temporal Wiring Diagrams

This module formalizes the objects (`BlackBox`) and morphisms (`WiringDiagram`) of the operad
$\mathcal{W}$ of directed temporal wiring diagrams from Rupel and Spivak's paper
*The operad of temporal wiring diagrams: formalizing a graphical language for discrete-time
processes* (`arXiv:1307.6894v1`), together with wire sets, value-set assignments, identity
morphisms, bijection reindexing, tensor products, and the paper's concrete examples.

## Main declarations

- `BlackBox`, `BlackBox.inpVset`, `BlackBox.outpVset`, `BlackBox.tensor`: black boxes with
  finite input/output wire sets and pointed value-set assignments, plus their indexed tensor
  product.
- `InDemWire`, `InSupWire`, `DemWire`, `SupWire`, `inDemVset`, `inSupVset`, `demVset`, `supVset`:
  internal and total demand/supply wire types and induced pointed value-set maps.
- `WiringDiagramRep`, `WiringDiagramRep.sOut`, `WiringDiagramRep.Equiv`, `wdSetoid`,
  `WiringDiagram`, `WiringDiagram₁`: representative wiring-diagram tuples, non-instantaneity
  extraction, delay-node isomorphism equivalence, and the quotient type of wiring diagrams.
- `WiringDiagramRep.id`, `WiringDiagram.id`, `WiringDiagramRep.reindex`, `WiringDiagram.reindex`,
  `WiringDiagramRep.tensor`, `WiringDiagram.tensor`: identity, symmetric reindexing, and tensor
  product operations on wiring diagrams.
- `exBlackBox`, `cookieDiagram`, `natPointed`, `fibX`, `fibY`, `fibZ`, `fibPhi`, `fibPsi`:
  the paper's black-box, cookie-recipe, and Fibonacci grounding examples.

## Source correspondence

From `main.tex` (`arXiv:1307.6894v1`):

- Announcement 2.2.1 (Objects of $\mathcal{W}$, `line 788`): `BlackBox`, `BlackBox.inpVset`,
  `BlackBox.outpVset`.
- Example 2.2.2 (`line 797`): `exBlackBox`.
- Announcement 2.2.3 (Morphisms of $\mathcal{W}$, `line 898`): `InDemWire`, `InSupWire`, `DemWire`,
  `SupWire`, `inDemVset`, `inSupVset`, `demVset`, `supVset`, `WiringDiagramRep`,
  `WiringDiagramRep.sOut`, `WiringDiagramRep.Equiv`, `wdSetoid`, `WiringDiagram`.
- Remark 2.2.4 (`line 941`): `BlackBox.tensor`, `WiringDiagramRep.tensor`, `WiringDiagram.tensor`.
- Example 2.2.5 (Section 1 cookie-recipe diagram, `line 956`): `cookieX₁`, `cookieX₂`, `cookieX₃`,
  `cookieY`, `cookieDiagramRep`, `cookieDiagram`.
- Announcement 2.2.6 (Identity morphisms in $\mathcal{W}$, `line 1051`): `WiringDiagramRep.id`,
  `WiringDiagram.id`.
- Section 2.3 Fibonacci grounding objects and morphisms (`lines 1324, 1343`): `natPointed`,
  `fibX`, `fibY`, `fibZ`, `fibPhiRep`, `fibPhi`, `fibPsiRep`, `fibPsi`.
-/

@[expose] public section

namespace Papers.arxiv_1307_6894

open CategoryTheory

universe u

section BlackBox

/-- A black box `X` consists of finite sets of input wires `X.inp` and output wires `X.outp`,
together with a pointed value-set assignment `X.vset : X.inp ⊕ X.outp → Pointed.{u}` assigning
a pointed set (with distinguished default value) to each wire. -/
@[ext]
structure BlackBox : Type (u + 1) where
  /-- The finite set of input wires entering the black box. -/
  inp : Type
  /-- The finite set of output wires leaving the black box. -/
  outp : Type
  /-- Finiteness of the input wire set. -/
  [finite_inp : Finite inp]
  /-- Finiteness of the output wire set. -/
  [finite_outp : Finite outp]
  /-- The pointed set of values assigned to each input or output wire. -/
  vset : inp ⊕ outp → Pointed.{u}

namespace BlackBox

/-- Finiteness of a black box's input wire set. -/
instance instFiniteInp (X : BlackBox.{u}) : Finite X.inp := X.finite_inp

/-- Finiteness of a black box's output wire set. -/
instance instFiniteOutp (X : BlackBox.{u}) : Finite X.outp := X.finite_outp

/-- Value set assigned to an input wire `i : X.inp`. -/
def inpVset (X : BlackBox.{u}) (i : X.inp) : Pointed.{u} := X.vset (.inl i)

/-- Definitional expansion of `BlackBox.inpVset`. -/
lemma inpVset_def (X : BlackBox.{u}) (i : X.inp) : X.inpVset i = X.vset (.inl i) := rfl

/-- Value set assigned to an output wire `o : X.outp`. -/
def outpVset (X : BlackBox.{u}) (o : X.outp) : Pointed.{u} := X.vset (.inr o)

/-- Definitional expansion of `BlackBox.outpVset`. -/
lemma outpVset_def (X : BlackBox.{u}) (o : X.outp) : X.outpVset o = X.vset (.inr o) := rfl

/-- Indexed tensor product of black boxes `Y : I → BlackBox.{u}` over a finite index set `I`,
taking disjoint unions of input and output wire sets with the induced value-set assignment. -/
def tensor {I : Type} [Finite I] (Y : I → BlackBox.{u}) : BlackBox.{u} where
  inp := Σ i : I, (Y i).inp
  outp := Σ i : I, (Y i).outp
  vset
    | .inl ⟨i, a⟩ => (Y i).inpVset a
    | .inr ⟨i, b⟩ => (Y i).outpVset b

/-- Definitional expansion of `BlackBox.tensor`. -/
lemma tensor_def {I : Type} [Finite I] (Y : I → BlackBox.{u}) :
    tensor Y =
      { inp := Σ i : I, (Y i).inp
        outp := Σ i : I, (Y i).outp
        vset := fun
          | .inl ⟨i, a⟩ => (Y i).inpVset a
          | .inr ⟨i, b⟩ => (Y i).outpVset b } := rfl

/-- Input wire set of `BlackBox.tensor Y`. -/
@[simp, grind =] lemma tensor_inp {I : Type} [Finite I] (Y : I → BlackBox.{u}) :
    (tensor Y).inp = Σ i : I, (Y i).inp := rfl

/-- Output wire set of `BlackBox.tensor Y`. -/
@[simp, grind =] lemma tensor_outp {I : Type} [Finite I] (Y : I → BlackBox.{u}) :
    (tensor Y).outp = Σ i : I, (Y i).outp := rfl

/-- Value set of an input wire in `BlackBox.tensor Y`. -/
@[simp, grind =] lemma tensor_vset_inl {I : Type} [Finite I] (Y : I → BlackBox.{u})
    (p : Σ i : I, (Y i).inp) :
    (tensor Y).vset (.inl p) = (Y p.1).inpVset p.2 := rfl

/-- Value set of an output wire in `BlackBox.tensor Y`. -/
@[simp, grind =] lemma tensor_vset_inr {I : Type} [Finite I] (Y : I → BlackBox.{u})
    (p : Σ i : I, (Y i).outp) :
    (tensor Y).vset (.inr p) = (Y p.1).outpVset p.2 := rfl

/-- Input value set of `BlackBox.tensor Y` at `⟨i, a⟩`. -/
@[simp, grind =] lemma tensor_inpVset {I : Type} [Finite I] (Y : I → BlackBox.{u})
    (i : I) (a : (Y i).inp) :
    (tensor Y).inpVset (Sigma.mk i a) = (Y i).inpVset a := rfl

/-- Output value set of `BlackBox.tensor Y` at `⟨i, b⟩`. -/
@[simp, grind =] lemma tensor_outpVset {I : Type} [Finite I] (Y : I → BlackBox.{u})
    (i : I) (b : (Y i).outp) :
    (tensor Y).outpVset (Sigma.mk i b) = (Y i).outpVset b := rfl

end BlackBox

/-- Input wire set `{1}` for the illustrative black box example. -/
inductive ExBlackBoxInp : Type | w1 deriving DecidableEq

/-- Output wire set `{2, 3}` for the illustrative black box example. -/
inductive ExBlackBoxOutp : Type | w2 | w3 deriving DecidableEq

instance instFiniteExBlackBoxInp : Finite ExBlackBoxInp :=
  Finite.of_equiv PUnit ⟨fun _ ↦ .w1, fun _ ↦ .unit, fun _ ↦ rfl, fun | .w1 => rfl⟩

instance instFiniteExBlackBoxOutp : Finite ExBlackBoxOutp :=
  Finite.of_equiv Bool ⟨fun b ↦ bif b then .w3 else .w2,
    fun | .w2 => false | .w3 => true, fun | false => rfl | true => rfl,
    fun | .w2 => rfl | .w3 => rfl⟩

/-- Illustrative black box `({1}, {2, 3}, vset)` carrying `ℕ ⨿ {*}` on wires `1, 2` and
`{a, b, c} ⨿ {*}` (modeled by `Fin 3 ⨿ {*}`) on wire `3`. -/
def exBlackBox : BlackBox.{0} where
  inp := ExBlackBoxInp
  outp := ExBlackBoxOutp
  vset
    | .inl .w1 => typeToPointed.obj ℕ
    | .inr .w2 => typeToPointed.obj ℕ
    | .inr .w3 => typeToPointed.obj (Fin 3)

@[simp, grind =] lemma exBlackBox_vset_w1 :
    exBlackBox.vset (.inl .w1) = typeToPointed.obj ℕ := rfl

@[simp, grind =] lemma exBlackBox_vset_w2 :
    exBlackBox.vset (.inr .w2) = typeToPointed.obj ℕ := rfl

@[simp, grind =] lemma exBlackBox_vset_w3 :
    exBlackBox.vset (.inr .w3) = typeToPointed.obj (Fin 3) := rfl

end BlackBox

section Wires

/-- Internal demand wires `(∐ i, in(Y i)) ⨿ Delay` for a wiring diagram from `Y`. -/
def InDemWire {I : Type} (Y : I → BlackBox.{u}) (Delay : Type) : Type :=
  (Σ i : I, (Y i).inp) ⊕ Delay

/-- Internal supply wires `(∐ i, out(Y i)) ⨿ Delay` for a wiring diagram from `Y`. -/
def InSupWire {I : Type} (Y : I → BlackBox.{u}) (Delay : Type) : Type :=
  (Σ i : I, (Y i).outp) ⊕ Delay

/-- Total demand wires `out(Z) ⨿ (∐ i, in(Y i)) ⨿ Delay` of a wiring diagram `Y → Z`. -/
def DemWire {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u}) (Delay : Type) : Type :=
  Z.outp ⊕ InDemWire Y Delay

/-- Total supply wires `in(Z) ⨿ (∐ i, out(Y i)) ⨿ Delay` of a wiring diagram `Y → Z`. -/
def SupWire {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u}) (Delay : Type) : Type :=
  Z.inp ⊕ InSupWire Y Delay

/-- Definitional expansion of `InDemWire`. -/
lemma InDemWire_def {I : Type} (Y : I → BlackBox.{u}) (Delay : Type) :
    InDemWire Y Delay = ((Σ i : I, (Y i).inp) ⊕ Delay) := rfl

/-- Definitional expansion of `InSupWire`. -/
lemma InSupWire_def {I : Type} (Y : I → BlackBox.{u}) (Delay : Type) :
    InSupWire Y Delay = ((Σ i : I, (Y i).outp) ⊕ Delay) := rfl

/-- Definitional expansion of `DemWire`. -/
lemma DemWire_def {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u}) (Delay : Type) :
    DemWire Y Z Delay = (Z.outp ⊕ (Σ i : I, (Y i).inp) ⊕ Delay) := rfl

/-- Definitional expansion of `SupWire`. -/
lemma SupWire_def {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u}) (Delay : Type) :
    SupWire Y Z Delay = (Z.inp ⊕ (Σ i : I, (Y i).outp) ⊕ Delay) := rfl

instance instFiniteInDemWire {I : Type} [Finite I] (Y : I → BlackBox.{u}) (Delay : Type)
    [Finite Delay] : Finite (InDemWire Y Delay) :=
  inferInstanceAs (Finite ((Σ i : I, (Y i).inp) ⊕ Delay))

instance instFiniteInSupWire {I : Type} [Finite I] (Y : I → BlackBox.{u}) (Delay : Type)
    [Finite Delay] : Finite (InSupWire Y Delay) :=
  inferInstanceAs (Finite ((Σ i : I, (Y i).outp) ⊕ Delay))

instance instFiniteDemWire {I : Type} [Finite I] (Y : I → BlackBox.{u}) (Z : BlackBox.{u})
    (Delay : Type) [Finite Delay] : Finite (DemWire Y Z Delay) :=
  inferInstanceAs (Finite (Z.outp ⊕ InDemWire Y Delay))

instance instFiniteSupWire {I : Type} [Finite I] (Y : I → BlackBox.{u}) (Z : BlackBox.{u})
    (Delay : Type) [Finite Delay] : Finite (SupWire Y Z Delay) :=
  inferInstanceAs (Finite (Z.inp ⊕ InSupWire Y Delay))

/-- Induced pointed value-set assignment on `InDemWire Y Delay`. -/
def inDemVset {I : Type} (Y : I → BlackBox.{u}) {Delay : Type}
    (vD : Delay → Pointed.{u}) : InDemWire Y Delay → Pointed.{u}
  | .inl ⟨i, a⟩ => (Y i).inpVset a
  | .inr d => vD d

/-- Definitional expansion of `inDemVset`. -/
lemma inDemVset_def {I : Type} (Y : I → BlackBox.{u}) {Delay : Type}
    (vD : Delay → Pointed.{u}) (w : InDemWire Y Delay) :
    inDemVset Y vD w = match w with | .inl ⟨i, a⟩ => (Y i).inpVset a | .inr d => vD d := rfl
@[simp, grind =] lemma inDemVset_inl {I : Type} (Y : I → BlackBox.{u}) {Delay : Type}
    (vD : Delay → Pointed.{u}) (p : Σ i : I, (Y i).inp) :
    inDemVset Y vD (.inl p) = (Y p.1).inpVset p.2 := rfl
@[simp, grind =] lemma inDemVset_inr {I : Type} (Y : I → BlackBox.{u}) {Delay : Type}
    (vD : Delay → Pointed.{u}) (d : Delay) : inDemVset Y vD (.inr d) = vD d := rfl

/-- Induced pointed value-set assignment on `InSupWire Y Delay`. -/
def inSupVset {I : Type} (Y : I → BlackBox.{u}) {Delay : Type}
    (vD : Delay → Pointed.{u}) : InSupWire Y Delay → Pointed.{u}
  | .inl ⟨i, b⟩ => (Y i).outpVset b
  | .inr d => vD d

/-- Definitional expansion of `inSupVset`. -/
lemma inSupVset_def {I : Type} (Y : I → BlackBox.{u}) {Delay : Type}
    (vD : Delay → Pointed.{u}) (w : InSupWire Y Delay) :
    inSupVset Y vD w = match w with | .inl ⟨i, b⟩ => (Y i).outpVset b | .inr d => vD d := rfl
@[simp, grind =] lemma inSupVset_inl {I : Type} (Y : I → BlackBox.{u}) {Delay : Type}
    (vD : Delay → Pointed.{u}) (p : Σ i : I, (Y i).outp) :
    inSupVset Y vD (.inl p) = (Y p.1).outpVset p.2 := rfl
@[simp, grind =] lemma inSupVset_inr {I : Type} (Y : I → BlackBox.{u}) {Delay : Type}
    (vD : Delay → Pointed.{u}) (d : Delay) : inSupVset Y vD (.inr d) = vD d := rfl

/-- Induced pointed value-set assignment on `DemWire Y Z Delay`. -/
def demVset {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u}) {Delay : Type}
    (vD : Delay → Pointed.{u}) : DemWire Y Z Delay → Pointed.{u}
  | .inl z => Z.outpVset z
  | .inr y => inDemVset Y vD y

/-- Definitional expansion of `demVset`. -/
lemma demVset_def {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u}) {Delay : Type}
    (vD : Delay → Pointed.{u}) (w : DemWire Y Z Delay) :
    demVset Y Z vD w = match w with | .inl z => Z.outpVset z | .inr y => inDemVset Y vD y := rfl
@[simp, grind =] lemma demVset_inl {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u})
    {Delay : Type} (vD : Delay → Pointed.{u}) (z : Z.outp) :
    demVset Y Z vD (.inl z) = Z.outpVset z := rfl
@[simp, grind =] lemma demVset_inr {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u})
    {Delay : Type} (vD : Delay → Pointed.{u}) (y : InDemWire Y Delay) :
    demVset Y Z vD (.inr y) = inDemVset Y vD y := rfl
lemma demVset_inr_inl {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u})
    {Delay : Type} (vD : Delay → Pointed.{u}) (p : Σ i : I, (Y i).inp) :
    demVset Y Z vD (.inr (.inl p)) = (Y p.1).inpVset p.2 := rfl
lemma demVset_inr_inr {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u})
    {Delay : Type} (vD : Delay → Pointed.{u}) (d : Delay) :
    demVset Y Z vD (.inr (.inr d)) = vD d := rfl

/-- Induced pointed value-set assignment on `SupWire Y Z Delay`. -/
def supVset {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u}) {Delay : Type}
    (vD : Delay → Pointed.{u}) : SupWire Y Z Delay → Pointed.{u}
  | .inl x => Z.inpVset x
  | .inr y => inSupVset Y vD y

/-- Definitional expansion of `supVset`. -/
lemma supVset_def {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u}) {Delay : Type}
    (vD : Delay → Pointed.{u}) (w : SupWire Y Z Delay) :
    supVset Y Z vD w = match w with | .inl x => Z.inpVset x | .inr y => inSupVset Y vD y := rfl
@[simp, grind =] lemma supVset_inl {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u})
    {Delay : Type} (vD : Delay → Pointed.{u}) (x : Z.inp) :
    supVset Y Z vD (.inl x) = Z.inpVset x := rfl
@[simp, grind =] lemma supVset_inr {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u})
    {Delay : Type} (vD : Delay → Pointed.{u}) (y : InSupWire Y Delay) :
    supVset Y Z vD (.inr y) = inSupVset Y vD y := rfl
lemma supVset_inr_inl {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u})
    {Delay : Type} (vD : Delay → Pointed.{u}) (p : Σ i : I, (Y i).outp) :
    supVset Y Z vD (.inr (.inl p)) = (Y p.1).outpVset p.2 := rfl
lemma supVset_inr_inr {I : Type} (Y : I → BlackBox.{u}) (Z : BlackBox.{u})
    {Delay : Type} (vD : Delay → Pointed.{u}) (d : Delay) :
    supVset Y Z vD (.inr (.inr d)) = vD d := rfl

/-- Functorial action on `InDemWire` induced by a map `f : D₁ → D₂` on delay nodes. -/
def mapInDemWire {I : Type} {Y : I → BlackBox.{u}} {D₁ D₂ : Type} (f : D₁ → D₂) :
    InDemWire Y D₁ → InDemWire Y D₂ := Sum.map id f

/-- Definitional expansion of `mapInDemWire`. -/
lemma mapInDemWire_def {I : Type} {Y : I → BlackBox.{u}} {D₁ D₂ : Type} (f : D₁ → D₂) :
    mapInDemWire (Y := Y) f = Sum.map id f := rfl
@[simp, grind =] lemma mapInDemWire_inl {I : Type} {Y : I → BlackBox.{u}} {D₁ D₂ : Type}
    (f : D₁ → D₂) (p : Σ i : I, (Y i).inp) : mapInDemWire (Y := Y) f (.inl p) = .inl p := rfl
@[simp, grind =] lemma mapInDemWire_inr {I : Type} {Y : I → BlackBox.{u}} {D₁ D₂ : Type}
    (f : D₁ → D₂) (d : D₁) : mapInDemWire (Y := Y) f (.inr d) = .inr (f d) := rfl
@[simp, grind =] lemma mapInDemWire_id {I : Type} {Y : I → BlackBox.{u}} {D : Type}
    (w : InDemWire Y D) : mapInDemWire (Y := Y) id w = w := by cases w <;> rfl
@[simp, grind =] lemma mapInDemWire_comp {I : Type} {Y : I → BlackBox.{u}} {D₁ D₂ D₃ : Type}
    (g : D₂ → D₃) (f : D₁ → D₂) (w : InDemWire Y D₁) :
    mapInDemWire (Y := Y) g (mapInDemWire f w) = mapInDemWire (g ∘ f) w := by cases w <;> rfl

/-- Functorial action on `InSupWire` induced by a map `f : D₁ → D₂` on delay nodes. -/
def mapInSupWire {I : Type} {Y : I → BlackBox.{u}} {D₁ D₂ : Type} (f : D₁ → D₂) :
    InSupWire Y D₁ → InSupWire Y D₂ := Sum.map id f

/-- Definitional expansion of `mapInSupWire`. -/
lemma mapInSupWire_def {I : Type} {Y : I → BlackBox.{u}} {D₁ D₂ : Type} (f : D₁ → D₂) :
    mapInSupWire (Y := Y) f = Sum.map id f := rfl
@[simp, grind =] lemma mapInSupWire_inl {I : Type} {Y : I → BlackBox.{u}} {D₁ D₂ : Type}
    (f : D₁ → D₂) (p : Σ i : I, (Y i).outp) : mapInSupWire (Y := Y) f (.inl p) = .inl p := rfl
@[simp, grind =] lemma mapInSupWire_inr {I : Type} {Y : I → BlackBox.{u}} {D₁ D₂ : Type}
    (f : D₁ → D₂) (d : D₁) : mapInSupWire (Y := Y) f (.inr d) = .inr (f d) := rfl
@[simp, grind =] lemma mapInSupWire_id {I : Type} {Y : I → BlackBox.{u}} {D : Type}
    (w : InSupWire Y D) : mapInSupWire (Y := Y) id w = w := by cases w <;> rfl
@[simp, grind =] lemma mapInSupWire_comp {I : Type} {Y : I → BlackBox.{u}} {D₁ D₂ D₃ : Type}
    (g : D₂ → D₃) (f : D₁ → D₂) (w : InSupWire Y D₁) :
    mapInSupWire (Y := Y) g (mapInSupWire f w) = mapInSupWire (g ∘ f) w := by cases w <;> rfl

/-- Functorial action on `DemWire` induced by a map `f : D₁ → D₂` on delay nodes. -/
def mapDemWire {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {D₁ D₂ : Type}
    (f : D₁ → D₂) : DemWire Y Z D₁ → DemWire Y Z D₂ := Sum.map id (mapInDemWire f)

/-- Definitional expansion of `mapDemWire`. -/
lemma mapDemWire_def {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {D₁ D₂ : Type}
    (f : D₁ → D₂) : mapDemWire (Y := Y) (Z := Z) f = Sum.map id (mapInDemWire f) := rfl
@[simp, grind =] lemma mapDemWire_inl {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    {D₁ D₂ : Type} (f : D₁ → D₂) (z : Z.outp) :
    mapDemWire (Y := Y) (Z := Z) f (.inl z) = .inl z := rfl
@[simp, grind =] lemma mapDemWire_inr {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    {D₁ D₂ : Type} (f : D₁ → D₂) (y : InDemWire Y D₁) :
    mapDemWire (Y := Y) (Z := Z) f (.inr y) = .inr (mapInDemWire f y) := rfl
@[simp, grind =] lemma mapDemWire_id {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    {D : Type} (w : DemWire Y Z D) : mapDemWire (Y := Y) (Z := Z) id w = w := by
  cases w with | inl _ => rfl | inr y => simp; rfl
@[simp, grind =] lemma mapDemWire_comp {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    {D₁ D₂ D₃ : Type} (g : D₂ → D₃) (f : D₁ → D₂) (w : DemWire Y Z D₁) :
    mapDemWire (Y := Y) (Z := Z) g (mapDemWire f w) = mapDemWire (g ∘ f) w := by
  cases w with | inl _ => rfl | inr y => simp; rfl

/-- Functorial action on `SupWire` induced by a map `f : D₁ → D₂` on delay nodes. -/
def mapSupWire {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {D₁ D₂ : Type}
    (f : D₁ → D₂) : SupWire Y Z D₁ → SupWire Y Z D₂ := Sum.map id (mapInSupWire f)

/-- Definitional expansion of `mapSupWire`. -/
lemma mapSupWire_def {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {D₁ D₂ : Type}
    (f : D₁ → D₂) : mapSupWire (Y := Y) (Z := Z) f = Sum.map id (mapInSupWire f) := rfl
@[simp, grind =] lemma mapSupWire_inl {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    {D₁ D₂ : Type} (f : D₁ → D₂) (x : Z.inp) :
    mapSupWire (Y := Y) (Z := Z) f (.inl x) = .inl x := rfl
@[simp, grind =] lemma mapSupWire_inr {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    {D₁ D₂ : Type} (f : D₁ → D₂) (y : InSupWire Y D₁) :
    mapSupWire (Y := Y) (Z := Z) f (.inr y) = .inr (mapInSupWire f y) := rfl
@[simp, grind =] lemma mapSupWire_id {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    {D : Type} (w : SupWire Y Z D) : mapSupWire (Y := Y) (Z := Z) id w = w := by
  cases w with | inl _ => rfl | inr y => simp; rfl
@[simp, grind =] lemma mapSupWire_comp {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    {D₁ D₂ D₃ : Type} (g : D₂ → D₃) (f : D₁ → D₂) (w : SupWire Y Z D₁) :
    mapSupWire (Y := Y) (Z := Z) g (mapSupWire f w) = mapSupWire (g ∘ f) w := by
  cases w with | inl _ => rfl | inr y => simp; rfl

lemma inDemVset_mapInDemWire {I : Type} {Y : I → BlackBox.{u}} {D₁ D₂ : Type}
    (v₁ : D₁ → Pointed.{u}) (v₂ : D₂ → Pointed.{u}) (f : D₁ → D₂)
    (hf : ∀ d, v₂ (f d) = v₁ d) (w : InDemWire Y D₁) :
    inDemVset Y v₂ (mapInDemWire f w) = inDemVset Y v₁ w := by
  cases w with | inl _ => rfl | inr d => exact hf d

lemma inSupVset_mapInSupWire {I : Type} {Y : I → BlackBox.{u}} {D₁ D₂ : Type}
    (v₁ : D₁ → Pointed.{u}) (v₂ : D₂ → Pointed.{u}) (f : D₁ → D₂)
    (hf : ∀ d, v₂ (f d) = v₁ d) (w : InSupWire Y D₁) :
    inSupVset Y v₂ (mapInSupWire f w) = inSupVset Y v₁ w := by
  cases w with | inl _ => rfl | inr d => exact hf d

lemma demVset_mapDemWire {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {D₁ D₂ : Type}
    (v₁ : D₁ → Pointed.{u}) (v₂ : D₂ → Pointed.{u}) (f : D₁ → D₂)
    (hf : ∀ d, v₂ (f d) = v₁ d) (w : DemWire Y Z D₁) :
    demVset Y Z v₂ (mapDemWire f w) = demVset Y Z v₁ w := by
  cases w with | inl _ => rfl | inr y => exact inDemVset_mapInDemWire v₁ v₂ f hf y

lemma supVset_mapSupWire {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} {D₁ D₂ : Type}
    (v₁ : D₁ → Pointed.{u}) (v₂ : D₂ → Pointed.{u}) (f : D₁ → D₂)
    (hf : ∀ d, v₂ (f d) = v₁ d) (w : SupWire Y Z D₁) :
    supVset Y Z v₂ (mapSupWire f w) = supVset Y Z v₁ w := by
  cases w with | inl _ => rfl | inr y => exact inSupVset_mapInSupWire v₁ v₂ f hf y

end Wires

section WiringDiagram

/-- Representative tuple `(Delay, vsetDelay, s)` of a temporal wiring diagram `Y → Z`,
recording a finite set of delay nodes, their pointed value sets, and a value-set-compatible
supplier assignment satisfying non-instantaneity. -/
@[ext]
structure WiringDiagramRep {I : Type} [Finite I] (Y : I → BlackBox.{u}) (Z : BlackBox.{u}) :
    Type (u + 1) where
  /-- The finite set of delay nodes inside the wiring diagram. -/
  Delay : Type
  /-- Finiteness of the set of delay nodes. -/
  [finite_delay : Finite Delay]
  /-- Pointed value-set assignment on each delay node. -/
  vsetDelay : Delay → Pointed.{u}
  /-- Supplier assignment mapping each demand wire to a supply wire. -/
  s : DemWire Y Z Delay → SupWire Y Z Delay
  /-- Value-set compatibility: each demand wire and its assigned supplier carry the same
  pointed value set. -/
  vset_comp : ∀ d, supVset Y Z vsetDelay (s d) = demVset Y Z vsetDelay d
  /-- Non-instantaneity: no exterior output wire of `Z` is supplied directly by an exterior
  input wire of `Z`. -/
  non_inst : ∀ z : Z.outp, ∃ y : InSupWire Y Delay, s (.inl z) = .inr y

namespace WiringDiagramRep

variable {I : Type} [Finite I] {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}

/-- Finiteness of the delay node set of a wiring diagram representative. -/
instance instFiniteDelay (r : WiringDiagramRep Y Z) : Finite r.Delay := r.finite_delay

/-- Constructive extraction of the internal supply wire supplying an exterior output `z : Z.outp`,
witnessing the non-instantaneity condition `r.s (.inl z) = .inr (r.sOut z)`. -/
def sOut (r : WiringDiagramRep Y Z) (z : Z.outp) : InSupWire Y r.Delay :=
  match h : r.s (.inl z) with
  | .inr y => y
  | .inl _ => False.elim (by obtain ⟨y, hy⟩ := r.non_inst z; rw [h] at hy; cases hy)

@[simp, grind =] lemma s_inl_eq (r : WiringDiagramRep Y Z) (z : Z.outp) :
    r.s (.inl z) = .inr (r.sOut z) := by
  dsimp only [sOut]
  split
  · assumption
  · exfalso; obtain ⟨y, hy⟩ := r.non_inst z; rename_i h; rw [h] at hy; cases hy

@[simp, grind =] lemma sOut_vset (r : WiringDiagramRep Y Z) (z : Z.outp) :
    inSupVset Y r.vsetDelay (r.sOut z) = Z.outpVset z := by
  have hv := r.vset_comp (.inl z)
  rw [r.s_inl_eq z] at hv
  simpa using hv

/-- Isomorphism equivalence between two wiring diagram representatives: a bijection between
their delay node sets commuting with value-set assignments and supplier assignments. -/
def Equiv (r₁ r₂ : WiringDiagramRep Y Z) : Prop :=
  ∃ e : r₁.Delay ≃ r₂.Delay,
    (∀ d, r₂.vsetDelay (e d) = r₁.vsetDelay d) ∧
    (∀ d, mapSupWire e (r₁.s d) = r₂.s (mapDemWire e d))

/-- Definitional expansion of `WiringDiagramRep.Equiv`. -/
lemma Equiv_def (r₁ r₂ : WiringDiagramRep Y Z) :
    r₁.Equiv r₂ ↔
      ∃ e : r₁.Delay ≃ r₂.Delay,
        (∀ d, r₂.vsetDelay (e d) = r₁.vsetDelay d) ∧
        (∀ d, mapSupWire e (r₁.s d) = r₂.s (mapDemWire e d)) := Iff.rfl

lemma Equiv.refl (r : WiringDiagramRep Y Z) : r.Equiv r :=
  ⟨_root_.Equiv.refl r.Delay, fun _ ↦ rfl, fun d ↦ by simp⟩

lemma Equiv.symm {r₁ r₂ : WiringDiagramRep Y Z} (h : r₁.Equiv r₂) : r₂.Equiv r₁ := by
  obtain ⟨e, hv, hs⟩ := h
  refine ⟨e.symm, fun d ↦ ?_, fun d ↦ ?_⟩
  · simpa using (hv (e.symm d)).symm
  · have hstep := congrArg (mapSupWire (Y := Y) (Z := Z) e.symm)
      (hs (mapDemWire (Y := Y) (Z := Z) e.symm d))
    have hL : mapSupWire (Y := Y) (Z := Z) e.symm
        (mapSupWire e (r₁.s (mapDemWire e.symm d))) = r₁.s (mapDemWire e.symm d) := by
      rw [mapSupWire_comp, show (⇑e.symm ∘ ⇑e) = id from funext e.symm_apply_apply, mapSupWire_id]
    have hR : mapDemWire (Y := Y) (Z := Z) e (mapDemWire e.symm d) = d := by
      rw [mapDemWire_comp, show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply, mapDemWire_id]
    rw [hL, hR] at hstep
    exact hstep.symm

lemma Equiv.trans {r₁ r₂ r₃ : WiringDiagramRep Y Z} (h₁ : r₁.Equiv r₂) (h₂ : r₂.Equiv r₃) :
    r₁.Equiv r₃ := by
  obtain ⟨e₁, hv₁, hs₁⟩ := h₁
  obtain ⟨e₂, hv₂, hs₂⟩ := h₂
  refine ⟨e₁.trans e₂, fun d ↦ by simp [hv₂, hv₁], fun d ↦ ?_⟩
  change mapSupWire (⇑e₂ ∘ ⇑e₁) (r₁.s d) = r₃.s (mapDemWire (⇑e₂ ∘ ⇑e₁) d)
  rw [← mapSupWire_comp, hs₁, hs₂, mapDemWire_comp]

lemma Equiv.equivalence : Equivalence (Equiv (Y := Y) (Z := Z)) :=
  ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

lemma Equiv.sOut_eq {r₁ r₂ : WiringDiagramRep Y Z} (e : r₁.Delay ≃ r₂.Delay)
    (hs : ∀ d, mapSupWire (Y := Y) (Z := Z) e (r₁.s d) = r₂.s (mapDemWire e d))
    (z : Z.outp) : r₂.sOut z = mapInSupWire e (r₁.sOut z) := by
  have h := hs (.inl z)
  simp only [r₁.s_inl_eq, mapSupWire_inr, mapDemWire_inl, r₂.s_inl_eq] at h
  exact (Sum.inr.inj h).symm

end WiringDiagramRep

/-- Setoid of delay-node isomorphism equivalence on `WiringDiagramRep Y Z`. -/
def wdSetoid {I : Type} [Finite I] (Y : I → BlackBox.{u}) (Z : BlackBox.{u}) :
    Setoid (WiringDiagramRep Y Z) where
  r := WiringDiagramRep.Equiv
  iseqv := WiringDiagramRep.Equiv.equivalence

/-- Definitional expansion of `wdSetoid`. -/
lemma wdSetoid_apply {I : Type} [Finite I] (Y : I → BlackBox.{u}) (Z : BlackBox.{u})
    (r₁ r₂ : WiringDiagramRep Y Z) : wdSetoid Y Z r₁ r₂ ↔ r₁.Equiv r₂ := Iff.rfl

/-- Temporal wiring diagrams `Y → Z` (morphisms in the operad `𝒲`), defined as isomorphism
classes of wiring diagram representatives modulo delay-node bijections. -/
def WiringDiagram {I : Type} [Finite I] (Y : I → BlackBox.{u}) (Z : BlackBox.{u}) :
    Type (u + 1) :=
  Quotient (wdSetoid Y Z)

/-- Unary wiring diagram representatives `X → Y` indexed over `PUnit`. -/
abbrev WDRep₁ (X Y : BlackBox.{u}) : Type (u + 1) :=
  WiringDiagramRep (fun _ : PUnit ↦ X) Y

/-- Quotient unary wiring diagrams `X → Y` indexed over `PUnit`. -/
abbrev WiringDiagram₁ (X Y : BlackBox.{u}) : Type (u + 1) :=
  WiringDiagram (fun _ : PUnit ↦ X) Y

namespace WiringDiagram

variable {I : Type} [Finite I] {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}

/-- Quotient projection sending a wiring diagram representative to its isomorphism class. -/
def mk (r : WiringDiagramRep Y Z) : WiringDiagram Y Z := Quotient.mk (wdSetoid Y Z) r

lemma sound {r₁ r₂ : WiringDiagramRep Y Z} (h : r₁.Equiv r₂) :
    (mk r₁ : WiringDiagram Y Z) = mk r₂ := Quotient.sound h

lemma exact {r₁ r₂ : WiringDiagramRep Y Z} (h : (mk r₁ : WiringDiagram Y Z) = mk r₂) :
    r₁.Equiv r₂ := Quotient.exact h

lemma eq_iff {r₁ r₂ : WiringDiagramRep Y Z} :
    (mk r₁ : WiringDiagram Y Z) = mk r₂ ↔ r₁.Equiv r₂ := Quotient.eq

@[elab_as_elim]
lemma ind {motive : WiringDiagram Y Z → Prop} (h : ∀ r, motive (mk r))
    (θ : WiringDiagram Y Z) : motive θ := Quotient.ind h θ

@[elab_as_elim]
lemma ind₂ {I₁ I₂ : Type} [Finite I₁] [Finite I₂]
    {Y₁ : I₁ → BlackBox.{u}} {Z₁ : BlackBox.{u}}
    {Y₂ : I₂ → BlackBox.{u}} {Z₂ : BlackBox.{u}}
    {motive : WiringDiagram Y₁ Z₁ → WiringDiagram Y₂ Z₂ → Prop}
    (h : ∀ r₁ r₂, motive (mk r₁) (mk r₂))
    (θ₁ : WiringDiagram Y₁ Z₁) (θ₂ : WiringDiagram Y₂ Z₂) : motive θ₁ θ₂ := by
  induction θ₁ using WiringDiagram.ind with
  | h r₁ =>
    induction θ₂ using WiringDiagram.ind with
    | h r₂ => exact h r₁ r₂

/-- Lift a function on representatives invariant under `Equiv` to `WiringDiagram`. -/
def lift {α : Sort*} (f : WiringDiagramRep Y Z → α)
    (hf : ∀ r₁ r₂, r₁.Equiv r₂ → f r₁ = f r₂) : WiringDiagram Y Z → α :=
  Quotient.lift f hf

@[simp] lemma lift_mk {α : Sort*} (f : WiringDiagramRep Y Z → α)
    (hf : ∀ r₁ r₂, r₁.Equiv r₂ → f r₁ = f r₂) (r : WiringDiagramRep Y Z) :
    lift f hf (mk r) = f r := rfl

/-- `liftOn` on `WiringDiagram`. -/
def liftOn {α : Sort*} (θ : WiringDiagram Y Z) (f : WiringDiagramRep Y Z → α)
    (hf : ∀ r₁ r₂, r₁.Equiv r₂ → f r₁ = f r₂) : α :=
  Quotient.liftOn θ f hf

@[simp] lemma liftOn_mk {α : Sort*} (r : WiringDiagramRep Y Z) (f : WiringDiagramRep Y Z → α)
    (hf : ∀ r₁ r₂, r₁.Equiv r₂ → f r₁ = f r₂) : liftOn (mk r) f hf = f r := rfl

/-- Binary lift from representatives invariant under `Equiv` to `WiringDiagram`. -/
def lift₂ {I₁ I₂ : Type} [Finite I₁] [Finite I₂]
    {Y₁ : I₁ → BlackBox.{u}} {Z₁ : BlackBox.{u}}
    {Y₂ : I₂ → BlackBox.{u}} {Z₂ : BlackBox.{u}} {α : Sort*}
    (f : WiringDiagramRep Y₁ Z₁ → WiringDiagramRep Y₂ Z₂ → α)
    (hf : ∀ a₁ b₁ a₂ b₂, a₁.Equiv a₂ → b₁.Equiv b₂ → f a₁ b₁ = f a₂ b₂) :
    WiringDiagram Y₁ Z₁ → WiringDiagram Y₂ Z₂ → α :=
  Quotient.lift₂ f hf

@[simp] lemma lift₂_mk {I₁ I₂ : Type} [Finite I₁] [Finite I₂]
    {Y₁ : I₁ → BlackBox.{u}} {Z₁ : BlackBox.{u}}
    {Y₂ : I₂ → BlackBox.{u}} {Z₂ : BlackBox.{u}} {α : Sort*}
    (f : WiringDiagramRep Y₁ Z₁ → WiringDiagramRep Y₂ Z₂ → α)
    (hf : ∀ a₁ b₁ a₂ b₂, a₁.Equiv a₂ → b₁.Equiv b₂ → f a₁ b₁ = f a₂ b₂)
    (r₁ : WiringDiagramRep Y₁ Z₁) (r₂ : WiringDiagramRep Y₂ Z₂) :
    lift₂ f hf (mk r₁) (mk r₂) = f r₁ r₂ := rfl

end WiringDiagram

end WiringDiagram

section Operations

namespace WiringDiagramRep

/-- Identity wiring diagram representative `id_Z : Z → Z` with empty delay set and identity
supplier assignment swapping global and local wires. -/
def id (Z : BlackBox.{u}) : WiringDiagramRep (fun _ : PUnit ↦ Z) Z where
  Delay := PEmpty
  vsetDelay := PEmpty.elim
  s
    | .inl z => .inr (.inl ⟨PUnit.unit, z⟩)
    | .inr (.inl ⟨_, x⟩) => .inl x
    | .inr (.inr d) => PEmpty.elim d
  vset_comp
    | .inl _ => rfl
    | .inr (.inl ⟨_, _⟩) => rfl
    | .inr (.inr d) => PEmpty.elim d
  non_inst z := ⟨.inl ⟨PUnit.unit, z⟩, rfl⟩

@[simp, grind =] lemma id_delay (Z : BlackBox.{u}) : (id Z).Delay = PEmpty := rfl

@[simp, grind =] lemma id_vsetDelay (Z : BlackBox.{u}) : (id Z).vsetDelay = PEmpty.elim := rfl

@[simp, grind =] lemma id_s_inl (Z : BlackBox.{u}) (z : Z.outp) :
    (id Z).s (.inl z) = .inr (.inl ⟨PUnit.unit, z⟩) := rfl

@[simp, grind =] lemma id_s_inr_inl (Z : BlackBox.{u}) (u : PUnit) (x : Z.inp) :
    (id Z).s (.inr (.inl ⟨u, x⟩)) = .inl x := rfl

@[simp, grind =] lemma id_sOut (Z : BlackBox.{u}) (z : Z.outp) :
    (id Z).sOut z = .inl ⟨PUnit.unit, z⟩ :=
  Sum.inr.inj ((id Z).s_inl_eq z).symm

end WiringDiagramRep

/-- Identity wiring diagram `id_Z : Z → Z` in `𝒲`. -/
def WiringDiagram.id (Z : BlackBox.{u}) : WiringDiagram (fun _ : PUnit ↦ Z) Z :=
  WiringDiagram.mk (WiringDiagramRep.id Z)

/-- Definitional expansion of `WiringDiagram.id`. -/
lemma WiringDiagram.id_def (Z : BlackBox.{u}) :
    WiringDiagram.id Z = WiringDiagram.mk (WiringDiagramRep.id Z) := rfl

section Reindex

/-- Equivalence of internal demand wires induced by a slot bijection `e : I' ≃ I`. -/
def reindexInDemEquiv {I I' : Type} {Y : I → BlackBox.{u}} (e : I' ≃ I) (D : Type) :
    InDemWire (fun i' ↦ Y (e i')) D ≃ InDemWire Y D :=
  show ((Σ i', (Y (e i')).inp) ⊕ D) ≃ ((Σ i, (Y i).inp) ⊕ D) from
    _root_.Equiv.sumCongr (_root_.Equiv.sigmaCongrLeft (β := fun i ↦ (Y i).inp) e)
      (_root_.Equiv.refl D)

/-- Equivalence of internal supply wires induced by a slot bijection `e : I' ≃ I`. -/
def reindexInSupEquiv {I I' : Type} {Y : I → BlackBox.{u}} (e : I' ≃ I) (D : Type) :
    InSupWire (fun i' ↦ Y (e i')) D ≃ InSupWire Y D :=
  show ((Σ i', (Y (e i')).outp) ⊕ D) ≃ ((Σ i, (Y i).outp) ⊕ D) from
    _root_.Equiv.sumCongr (_root_.Equiv.sigmaCongrLeft (β := fun i ↦ (Y i).outp) e)
      (_root_.Equiv.refl D)

/-- Equivalence of total demand wires induced by a slot bijection `e : I' ≃ I`. -/
def reindexDemEquiv {I I' : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I)
    (D : Type) : DemWire (fun i' ↦ Y (e i')) Z D ≃ DemWire Y Z D :=
  show (Z.outp ⊕ InDemWire (fun i' ↦ Y (e i')) D) ≃ (Z.outp ⊕ InDemWire Y D) from
    _root_.Equiv.sumCongr (_root_.Equiv.refl Z.outp) (reindexInDemEquiv e D)

/-- Equivalence of total supply wires induced by a slot bijection `e : I' ≃ I`. -/
def reindexSupEquiv {I I' : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I)
    (D : Type) : SupWire (fun i' ↦ Y (e i')) Z D ≃ SupWire Y Z D :=
  show (Z.inp ⊕ InSupWire (fun i' ↦ Y (e i')) D) ≃ (Z.inp ⊕ InSupWire Y D) from
    _root_.Equiv.sumCongr (_root_.Equiv.refl Z.inp) (reindexInSupEquiv e D)

@[simp, grind =] lemma reindexInDemEquiv_inl {I I' : Type} {Y : I → BlackBox.{u}} (e : I' ≃ I)
    (D : Type) (i' : I') (a : (Y (e i')).inp) :
    reindexInDemEquiv e D (.inl ⟨i', a⟩) = .inl ⟨e i', a⟩ := rfl
@[simp, grind =] lemma reindexInDemEquiv_inr {I I' : Type} {Y : I → BlackBox.{u}} (e : I' ≃ I)
    (D : Type) (d : D) : reindexInDemEquiv (Y := Y) e D (.inr d) = .inr d := rfl
@[simp, grind =] lemma reindexInSupEquiv_inl {I I' : Type} {Y : I → BlackBox.{u}} (e : I' ≃ I)
    (D : Type) (i' : I') (b : (Y (e i')).outp) :
    reindexInSupEquiv e D (.inl ⟨i', b⟩) = .inl ⟨e i', b⟩ := rfl
@[simp, grind =] lemma reindexInSupEquiv_inr {I I' : Type} {Y : I → BlackBox.{u}} (e : I' ≃ I)
    (D : Type) (d : D) : reindexInSupEquiv (Y := Y) e D (.inr d) = .inr d := rfl
@[simp, grind =] lemma reindexInSupEquiv_symm_inr {I I' : Type} {Y : I → BlackBox.{u}}
    (e : I' ≃ I) (D : Type) (d : D) :
    (reindexInSupEquiv (Y := Y) e D).symm (.inr d) = .inr d := rfl
@[simp, grind =] lemma reindexDemEquiv_inl {I I' : Type} {Y : I → BlackBox.{u}}
    {Z : BlackBox.{u}} (e : I' ≃ I) (D : Type) (z : Z.outp) :
    reindexDemEquiv (Y := Y) (Z := Z) e D (.inl z) = .inl z := rfl
@[simp, grind =] lemma reindexDemEquiv_inr {I I' : Type} {Y : I → BlackBox.{u}}
    {Z : BlackBox.{u}} (e : I' ≃ I) (D : Type) (y : InDemWire (fun i' ↦ Y (e i')) D) :
    reindexDemEquiv (Y := Y) (Z := Z) e D (.inr y) = .inr (reindexInDemEquiv e D y) := rfl
@[simp, grind =] lemma reindexSupEquiv_inl {I I' : Type} {Y : I → BlackBox.{u}}
    {Z : BlackBox.{u}} (e : I' ≃ I) (D : Type) (x : Z.inp) :
    reindexSupEquiv (Y := Y) (Z := Z) e D (.inl x) = .inl x := rfl
@[simp, grind =] lemma reindexSupEquiv_inr {I I' : Type} {Y : I → BlackBox.{u}}
    {Z : BlackBox.{u}} (e : I' ≃ I) (D : Type) (y : InSupWire (fun i' ↦ Y (e i')) D) :
    reindexSupEquiv (Y := Y) (Z := Z) e D (.inr y) = .inr (reindexInSupEquiv e D y) := rfl
@[simp, grind =] lemma reindexSupEquiv_symm_inl {I I' : Type} {Y : I → BlackBox.{u}}
    {Z : BlackBox.{u}} (e : I' ≃ I) (D : Type) (x : Z.inp) :
    (reindexSupEquiv (Y := Y) (Z := Z) e D).symm (.inl x) = .inl x := rfl
@[simp, grind =] lemma reindexSupEquiv_symm_inr {I I' : Type} {Y : I → BlackBox.{u}}
    {Z : BlackBox.{u}} (e : I' ≃ I) (D : Type) (y : InSupWire Y D) :
    (reindexSupEquiv (Y := Y) (Z := Z) e D).symm (.inr y) =
      .inr ((reindexInSupEquiv e D).symm y) := rfl

lemma reindexDemEquiv_refl {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (D : Type) :
    reindexDemEquiv (Y := Y) (Z := Z) (_root_.Equiv.refl I) D = _root_.Equiv.refl _ := by
  ext w; rcases w with z | ⟨i, a⟩ | d <;> rfl

lemma reindexSupEquiv_refl {I : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (D : Type) :
    reindexSupEquiv (Y := Y) (Z := Z) (_root_.Equiv.refl I) D = _root_.Equiv.refl _ := by
  ext w; rcases w with x | ⟨i, b⟩ | d <;> rfl

lemma reindexDemEquiv_trans {I₁ I₂ I₃ : Type} {Y : I₃ → BlackBox.{u}} {Z : BlackBox.{u}}
    (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) (D : Type) :
    reindexDemEquiv (Y := Y) (Z := Z) (e₁.trans e₂) D =
      (reindexDemEquiv e₁ D).trans (reindexDemEquiv e₂ D) := by
  ext w; rcases w with z | ⟨i, a⟩ | d <;> rfl

lemma reindexSupEquiv_trans {I₁ I₂ I₃ : Type} {Y : I₃ → BlackBox.{u}} {Z : BlackBox.{u}}
    (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) (D : Type) :
    reindexSupEquiv (Y := Y) (Z := Z) (e₁.trans e₂) D =
      (reindexSupEquiv e₁ D).trans (reindexSupEquiv e₂ D) := by
  ext w; rcases w with x | ⟨i, b⟩ | d <;> rfl

lemma reindexDemEquiv_map {I I' : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    {D₁ D₂ : Type} (e : I' ≃ I) (f : D₁ → D₂) (w : DemWire (fun i' ↦ Y (e i')) Z D₁) :
    reindexDemEquiv e D₂ (mapDemWire f w) = mapDemWire f (reindexDemEquiv e D₁ w) := by
  cases w with
  | inl _ => rfl
  | inr y =>
    rw [mapDemWire_inr, reindexDemEquiv_inr, reindexDemEquiv_inr, mapDemWire_inr]
    congr 1; cases y with | inl _ => rfl | inr _ => rfl

lemma reindexSupEquiv_symm_map {I I' : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    {D₁ D₂ : Type} (e : I' ≃ I) (f : D₁ → D₂) (w : SupWire Y Z D₁) :
    (reindexSupEquiv e D₂).symm (mapSupWire f w) =
      mapSupWire f ((reindexSupEquiv e D₁).symm w) := by
  cases w with
  | inl _ => rfl
  | inr y =>
    rw [mapSupWire_inr, reindexSupEquiv_symm_inr, reindexSupEquiv_symm_inr, mapSupWire_inr]
    congr 1
    cases y with
    | inl p => rcases p with ⟨i, b⟩; obtain ⟨i', rfl⟩ := e.surjective i; rfl
    | inr d => simp; rfl

lemma demVset_reindexDemEquiv {I I' : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    (e : I' ≃ I) {D : Type} (vD : D → Pointed.{u})
    (w : DemWire (fun i' ↦ Y (e i')) Z D) :
    demVset Y Z vD (reindexDemEquiv e D w) = demVset (fun i' ↦ Y (e i')) Z vD w := by
  cases w with
  | inl _ => rfl
  | inr y =>
    rw [reindexDemEquiv_inr, demVset_inr, demVset_inr]
    cases y with | inl p => rfl | inr d => rfl

lemma supVset_reindexSupEquiv {I I' : Type} {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    (e : I' ≃ I) {D : Type} (vD : D → Pointed.{u})
    (w : SupWire (fun i' ↦ Y (e i')) Z D) :
    supVset Y Z vD (reindexSupEquiv e D w) = supVset (fun i' ↦ Y (e i')) Z vD w := by
  cases w with
  | inl _ => rfl
  | inr y =>
    rw [reindexSupEquiv_inr, supVset_inr, supVset_inr]
    cases y with | inl p => rfl | inr d => rfl

namespace WiringDiagramRep

/-- Contravariant reindexing of the interior box slots of a wiring diagram representative along
a bijection `e : I' ≃ I`. -/
def reindex {I I' : Type} [Finite I] [Finite I'] {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    (e : I' ≃ I) (r : WiringDiagramRep Y Z) : WiringDiagramRep (fun i' ↦ Y (e i')) Z where
  Delay := r.Delay
  finite_delay := r.finite_delay
  vsetDelay := r.vsetDelay
  s d := (reindexSupEquiv e r.Delay).symm (r.s (reindexDemEquiv e r.Delay d))
  vset_comp d := by
    have h1 := supVset_reindexSupEquiv (Y := Y) (Z := Z) e r.vsetDelay
      ((reindexSupEquiv e r.Delay).symm (r.s (reindexDemEquiv e r.Delay d)))
    rw [_root_.Equiv.apply_symm_apply] at h1
    rw [← h1, r.vset_comp, demVset_reindexDemEquiv]
  non_inst z := ⟨(reindexInSupEquiv e r.Delay).symm (r.sOut z), by simp; rfl⟩

@[simp, grind =] lemma reindex_delay {I I' : Type} [Finite I] [Finite I']
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I) (r : WiringDiagramRep Y Z) :
    (r.reindex e).Delay = r.Delay := rfl

@[simp, grind =] lemma reindex_vsetDelay {I I' : Type} [Finite I] [Finite I']
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I) (r : WiringDiagramRep Y Z) :
    (r.reindex e).vsetDelay = r.vsetDelay := rfl

@[simp, grind =] lemma reindex_s {I I' : Type} [Finite I] [Finite I']
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I) (r : WiringDiagramRep Y Z)
    (d : DemWire (fun i' ↦ Y (e i')) Z r.Delay) :
    (r.reindex e).s d =
      (reindexSupEquiv e r.Delay).symm (r.s (reindexDemEquiv e r.Delay d)) := rfl

@[simp, grind =] lemma reindex_sOut {I I' : Type} [Finite I] [Finite I']
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I) (r : WiringDiagramRep Y Z)
    (z : Z.outp) :
    (r.reindex e).sOut z = (reindexInSupEquiv e r.Delay).symm (r.sOut z) := by
  have h1 : (r.reindex e).s (.inl z) = .inr ((reindexInSupEquiv e r.Delay).symm (r.sOut z)) := by
    change (reindexSupEquiv e r.Delay).symm (r.s (.inl z)) = _
    rw [r.s_inl_eq, reindexSupEquiv_symm_inr]
    rfl
  exact Sum.inr.inj (((r.reindex e).s_inl_eq z).symm.trans h1)

@[simp, grind =] lemma reindex_refl {I : Type} [Finite I] {Y : I → BlackBox.{u}}
    {Z : BlackBox.{u}} (r : WiringDiagramRep Y Z) :
    r.reindex (_root_.Equiv.refl I) = r := by
  cases r
  dsimp only [reindex]
  congr 1; funext d; simp [reindexSupEquiv_refl, reindexDemEquiv_refl]; rfl

lemma reindex_trans {I₁ I₂ I₃ : Type} [Finite I₁] [Finite I₂] [Finite I₃]
    {Y : I₃ → BlackBox.{u}} {Z : BlackBox.{u}}
    (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) (r : WiringDiagramRep Y Z) :
    r.reindex (e₁.trans e₂) = (r.reindex e₂).reindex e₁ := by
  cases r
  dsimp only [reindex]
  congr 1; funext d; simp [reindexSupEquiv_trans, reindexDemEquiv_trans]; rfl

lemma reindex_congr {I I' : Type} [Finite I] [Finite I'] {Y : I → BlackBox.{u}}
    {Z : BlackBox.{u}} (e : I' ≃ I) {r₁ r₂ : WiringDiagramRep Y Z} (h : r₁.Equiv r₂) :
    (r₁.reindex e).Equiv (r₂.reindex e) := by
  obtain ⟨eD, hv, hs⟩ := h
  refine ⟨eD, hv, ?_⟩
  change ∀ (d : DemWire (fun i' ↦ Y (e i')) Z r₁.Delay),
    mapSupWire (⇑eD) ((reindexSupEquiv e r₁.Delay).symm (r₁.s (reindexDemEquiv e r₁.Delay d))) =
      (reindexSupEquiv e r₂.Delay).symm (r₂.s (reindexDemEquiv e r₂.Delay (mapDemWire (⇑eD) d)))
  intro d
  rw [← reindexSupEquiv_symm_map, hs, ← reindexDemEquiv_map]

end WiringDiagramRep

namespace WiringDiagram

/-- Contravariant reindexing of wiring diagrams along a slot bijection `e : I' ≃ I`. -/
def reindex {I I' : Type} [Finite I] [Finite I'] {Y : I → BlackBox.{u}} {Z : BlackBox.{u}}
    (e : I' ≃ I) : WiringDiagram Y Z → WiringDiagram (fun i' ↦ Y (e i')) Z :=
  lift (fun r ↦ mk (r.reindex e)) fun _ _ h ↦ sound (WiringDiagramRep.reindex_congr e h)

@[simp, grind =] lemma reindex_mk {I I' : Type} [Finite I] [Finite I']
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I) (r : WiringDiagramRep Y Z) :
    reindex e (mk r) = mk (r.reindex e) := rfl

/-- Transport wiring diagrams along an equality of input black-box families `Y₁ = Y₂`. -/
def congrProfile {I : Type} [Finite I] {Y₁ Y₂ : I → BlackBox.{u}} {Z : BlackBox.{u}}
    (h : Y₁ = Y₂) : WiringDiagram Y₁ Z ≃ WiringDiagram Y₂ Z :=
  h ▸ _root_.Equiv.refl _

@[simp, grind =] lemma congrProfile_rfl {I : Type} [Finite I] {Y : I → BlackBox.{u}}
    {Z : BlackBox.{u}} (θ : WiringDiagram Y Z) : congrProfile (rfl : Y = Y) θ = θ := rfl

lemma reindex_congrProfile {I I' : Type} [Finite I] [Finite I'] {Y₁ Y₂ : I → BlackBox.{u}}
    {Z : BlackBox.{u}} (e : I' ≃ I) (h : Y₁ = Y₂) (θ : WiringDiagram Y₁ Z) :
    reindex e (congrProfile h θ) =
      congrProfile (funext fun i' ↦ congrArg (fun F : I → BlackBox.{u} ↦ F (e i')) h)
        (reindex e θ) := by
  subst h; rfl

@[simp, grind =] lemma reindex_refl {I : Type} [Finite I] {Y : I → BlackBox.{u}}
    {Z : BlackBox.{u}} (θ : WiringDiagram Y Z) :
    reindex (_root_.Equiv.refl I) θ = θ := by
  induction θ using WiringDiagram.ind with
  | h r => exact congrArg mk (WiringDiagramRep.reindex_refl r)

lemma reindex_trans {I₁ I₂ I₃ : Type} [Finite I₁] [Finite I₂] [Finite I₃]
    {Y : I₃ → BlackBox.{u}} {Z : BlackBox.{u}}
    (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) (θ : WiringDiagram Y Z) :
    reindex (e₁.trans e₂) θ = reindex e₁ (reindex e₂ θ) := by
  induction θ using WiringDiagram.ind with
  | h r => exact congrArg mk (WiringDiagramRep.reindex_trans e₁ e₂ r)

private lemma congrProfile_reindex_eq_self {I : Type} [Finite I] {Y : I → BlackBox.{u}}
    {Z : BlackBox.{u}} {e : I ≃ I} (he : e = _root_.Equiv.refl I)
    (h : (fun i ↦ Y (e i)) = Y) (θ : WiringDiagram Y Z) :
    congrProfile h (reindex e θ) = θ := by
  subst he; exact reindex_refl θ

/-- Bundled equivalence `WiringDiagram Y Z ≃ WiringDiagram (fun i' ↦ Y (e i')) Z`. -/
def reindexEquiv {I I' : Type} [Finite I] [Finite I'] {Y : I → BlackBox.{u}}
    {Z : BlackBox.{u}} (e : I' ≃ I) :
    WiringDiagram Y Z ≃ WiringDiagram (fun i' ↦ Y (e i')) Z where
  toFun := reindex e
  invFun θ' :=
    congrProfile (funext fun i ↦ congrArg Y (e.apply_symm_apply i)) (reindex e.symm θ')
  left_inv θ := by
    dsimp only; rw [← reindex_trans]; exact congrProfile_reindex_eq_self e.symm_trans_self _ θ
  right_inv θ' := by
    dsimp only; rw [reindex_congrProfile, ← reindex_trans]
    exact congrProfile_reindex_eq_self e.self_trans_symm _ θ'

@[simp, grind =] lemma reindexEquiv_apply {I I' : Type} [Finite I] [Finite I']
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I) (θ : WiringDiagram Y Z) :
    reindexEquiv e θ = reindex e θ := rfl

@[simp, grind =] lemma reindexEquiv_symm_apply {I I' : Type} [Finite I] [Finite I']
    {Y : I → BlackBox.{u}} {Z : BlackBox.{u}} (e : I' ≃ I)
    (θ' : WiringDiagram (fun i' ↦ Y (e i')) Z) :
    (reindexEquiv e).symm θ' =
      congrProfile (funext fun i ↦ congrArg Y (e.apply_symm_apply i)) (reindex e.symm θ') := rfl

end WiringDiagram

end Reindex

section Tensor

/-- Decomposition of internal demand wires of a tensor family into a dependent sum over `I`. -/
def tensorInDemEquiv {I : Type} {J : I → Type} {X : ∀ i, J i → BlackBox.{u}} (D : I → Type) :
    InDemWire (fun p : Σ i, J i ↦ X p.1 p.2) (Σ i, D i) ≃
      Σ i : I, InDemWire (X i) (D i) where
  toFun
    | .inl ⟨⟨i, j⟩, a⟩ => ⟨i, .inl ⟨j, a⟩⟩
    | .inr ⟨i, d⟩ => ⟨i, .inr d⟩
  invFun
    | ⟨i, .inl ⟨j, a⟩⟩ => .inl ⟨⟨i, j⟩, a⟩
    | ⟨i, .inr d⟩ => .inr ⟨i, d⟩
  left_inv | .inl ⟨⟨_, _⟩, _⟩ | .inr ⟨_, _⟩ => rfl
  right_inv | ⟨_, .inl ⟨_, _⟩⟩ | ⟨_, .inr _⟩ => rfl

/-- Decomposition of internal supply wires of a tensor family into a dependent sum over `I`. -/
def tensorInSupEquiv {I : Type} {J : I → Type} {X : ∀ i, J i → BlackBox.{u}} (D : I → Type) :
    InSupWire (fun p : Σ i, J i ↦ X p.1 p.2) (Σ i, D i) ≃
      Σ i : I, InSupWire (X i) (D i) where
  toFun
    | .inl ⟨⟨i, j⟩, b⟩ => ⟨i, .inl ⟨j, b⟩⟩
    | .inr ⟨i, d⟩ => ⟨i, .inr d⟩
  invFun
    | ⟨i, .inl ⟨j, b⟩⟩ => .inl ⟨⟨i, j⟩, b⟩
    | ⟨i, .inr d⟩ => .inr ⟨i, d⟩
  left_inv | .inl ⟨⟨_, _⟩, _⟩ | .inr ⟨_, _⟩ => rfl
  right_inv | ⟨_, .inl ⟨_, _⟩⟩ | ⟨_, .inr _⟩ => rfl

/-- Decomposition of total demand wires of a tensor product of morphisms into a dependent sum. -/
def tensorDemEquiv {I : Type} [Finite I] {J : I → Type} {X : ∀ i, J i → BlackBox.{u}}
    {Y : I → BlackBox.{u}} (D : I → Type) :
    DemWire (fun p : Σ i, J i ↦ X p.1 p.2) (BlackBox.tensor Y) (Σ i, D i) ≃
      Σ i : I, DemWire (X i) (Y i) (D i) where
  toFun
    | .inl z => let q : Σ i, (Y i).outp := z; ⟨q.1, .inl q.2⟩
    | .inr (.inl ⟨⟨i, j⟩, a⟩) => ⟨i, .inr (.inl ⟨j, a⟩)⟩
    | .inr (.inr ⟨i, d⟩) => ⟨i, .inr (.inr d)⟩
  invFun
    | ⟨i, .inl z⟩ => .inl (show (BlackBox.tensor Y).outp from ⟨i, z⟩)
    | ⟨i, .inr (.inl ⟨j, a⟩)⟩ => .inr (.inl ⟨⟨i, j⟩, a⟩)
    | ⟨i, .inr (.inr d)⟩ => .inr (.inr ⟨i, d⟩)
  left_inv | .inl _ | .inr (.inl ⟨⟨_, _⟩, _⟩) | .inr (.inr ⟨_, _⟩) => rfl
  right_inv | ⟨_, .inl _⟩ | ⟨_, .inr (.inl ⟨_, _⟩)⟩ | ⟨_, .inr (.inr _)⟩ => rfl

/-- Decomposition of total supply wires of a tensor product of morphisms into a dependent sum. -/
def tensorSupEquiv {I : Type} [Finite I] {J : I → Type} {X : ∀ i, J i → BlackBox.{u}}
    {Y : I → BlackBox.{u}} (D : I → Type) :
    SupWire (fun p : Σ i, J i ↦ X p.1 p.2) (BlackBox.tensor Y) (Σ i, D i) ≃
      Σ i : I, SupWire (X i) (Y i) (D i) where
  toFun
    | .inl x => let q : Σ i, (Y i).inp := x; ⟨q.1, .inl q.2⟩
    | .inr (.inl ⟨⟨i, j⟩, b⟩) => ⟨i, .inr (.inl ⟨j, b⟩)⟩
    | .inr (.inr ⟨i, d⟩) => ⟨i, .inr (.inr d)⟩
  invFun
    | ⟨i, .inl x⟩ => .inl (show (BlackBox.tensor Y).inp from ⟨i, x⟩)
    | ⟨i, .inr (.inl ⟨j, b⟩)⟩ => .inr (.inl ⟨⟨i, j⟩, b⟩)
    | ⟨i, .inr (.inr d)⟩ => .inr (.inr ⟨i, d⟩)
  left_inv | .inl _ | .inr (.inl ⟨⟨_, _⟩, _⟩) | .inr (.inr ⟨_, _⟩) => rfl
  right_inv | ⟨_, .inl _⟩ | ⟨_, .inr (.inl ⟨_, _⟩)⟩ | ⟨_, .inr (.inr _)⟩ => rfl

@[simp, grind =] lemma tensorInSupEquiv_symm_inl {I : Type} {J : I → Type}
    {X : ∀ i, J i → BlackBox.{u}} (D : I → Type) (i : I) (j : J i) (b : (X i j).outp) :
    (tensorInSupEquiv (X := X) D).symm ⟨i, .inl ⟨j, b⟩⟩ = .inl ⟨⟨i, j⟩, b⟩ := rfl

@[simp, grind =] lemma tensorInSupEquiv_symm_inr {I : Type} {J : I → Type}
    {X : ∀ i, J i → BlackBox.{u}} (D : I → Type) (i : I) (d : D i) :
    (tensorInSupEquiv (X := X) D).symm ⟨i, .inr d⟩ = .inr ⟨i, d⟩ := rfl

@[simp, grind =] lemma tensorDemEquiv_inl {I : Type} [Finite I] {J : I → Type}
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}} (D : I → Type)
    (i : I) (z : (Y i).outp) :
    tensorDemEquiv (X := X) (Y := Y) D (.inl (show (BlackBox.tensor Y).outp from ⟨i, z⟩)) =
      ⟨i, .inl z⟩ := rfl

@[simp, grind =] lemma tensorDemEquiv_inr_inl {I : Type} [Finite I] {J : I → Type}
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}} (D : I → Type)
    (i : I) (j : J i) (a : (X i j).inp) :
    tensorDemEquiv (X := X) (Y := Y) D (.inr (.inl ⟨⟨i, j⟩, a⟩)) =
      ⟨i, .inr (.inl ⟨j, a⟩)⟩ := rfl

@[simp, grind =] lemma tensorDemEquiv_inr_inr {I : Type} [Finite I] {J : I → Type}
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}} (D : I → Type)
    (i : I) (d : D i) :
    tensorDemEquiv (X := X) (Y := Y) D (.inr (.inr ⟨i, d⟩)) = ⟨i, .inr (.inr d)⟩ := rfl

@[simp, grind =] lemma tensorSupEquiv_symm_inl {I : Type} [Finite I] {J : I → Type}
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}} (D : I → Type)
    (i : I) (x : (Y i).inp) :
    (tensorSupEquiv (X := X) (Y := Y) D).symm ⟨i, .inl x⟩ =
      .inl (show (BlackBox.tensor Y).inp from ⟨i, x⟩) := rfl

@[simp, grind =] lemma tensorSupEquiv_symm_inr {I : Type} [Finite I] {J : I → Type}
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}} (D : I → Type)
    (i : I) (y : InSupWire (X i) (D i)) :
    (tensorSupEquiv (X := X) (Y := Y) D).symm ⟨i, .inr y⟩ =
      .inr ((tensorInSupEquiv D).symm ⟨i, y⟩) := by cases y <;> rfl

lemma demVset_tensorDemEquiv {I : Type} [Finite I] {J : I → Type}
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}} (D : I → Type)
    (vD : ∀ i, D i → Pointed.{u})
    (w : DemWire (fun p : Σ i, J i ↦ X p.1 p.2) (BlackBox.tensor Y) (Σ i, D i)) :
    demVset (fun p : Σ i, J i ↦ X p.1 p.2) (BlackBox.tensor Y) (fun p ↦ vD p.1 p.2) w =
      demVset (X (tensorDemEquiv D w).1) (Y (tensorDemEquiv D w).1)
        (vD (tensorDemEquiv D w).1) (tensorDemEquiv D w).2 := by
  cases w with
  | inl z => rfl
  | inr y => cases y with | inl p => rfl | inr d => rfl

lemma supVset_tensorSupEquiv_symm {I : Type} [Finite I] {J : I → Type}
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}} (D : I → Type)
    (vD : ∀ i, D i → Pointed.{u}) (i : I) (w : SupWire (X i) (Y i) (D i)) :
    supVset (fun p : Σ i, J i ↦ X p.1 p.2) (BlackBox.tensor Y) (fun p ↦ vD p.1 p.2)
        ((tensorSupEquiv D).symm ⟨i, w⟩) =
      supVset (X i) (Y i) (vD i) w := by
  cases w with
  | inl x => rw [tensorSupEquiv_symm_inl]; rfl
  | inr y =>
    rw [tensorSupEquiv_symm_inr]
    cases y with
    | inl p => rcases p with ⟨j, b⟩; rw [tensorInSupEquiv_symm_inl]; rfl
    | inr d => rw [tensorInSupEquiv_symm_inr]; rfl

lemma tensorDemEquiv_map {I : Type} [Finite I] {J : I → Type}
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}} {D₁ D₂ : I → Type}
    (f : ∀ i, D₁ i → D₂ i)
    (w : DemWire (fun p : Σ i, J i ↦ X p.1 p.2) (BlackBox.tensor Y) (Σ i, D₁ i)) :
    tensorDemEquiv (X := X) (Y := Y) D₂ (mapDemWire (Sigma.map (id : I → I) f) w) =
      ⟨(tensorDemEquiv D₁ w).1, mapDemWire (f _) (tensorDemEquiv D₁ w).2⟩ := by
  cases w with
  | inl z => rfl
  | inr y => cases y with | inl p => rfl | inr d => rfl

lemma tensorSupEquiv_symm_map {I : Type} [Finite I] {J : I → Type}
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}} {D₁ D₂ : I → Type}
    (f : ∀ i, D₁ i → D₂ i) (i : I) (w : SupWire (X i) (Y i) (D₁ i)) :
    mapSupWire (Y := fun p : Σ i, J i ↦ X p.1 p.2) (Z := BlackBox.tensor Y)
        (Sigma.map (id : I → I) f) ((tensorSupEquiv D₁).symm ⟨i, w⟩) =
      (tensorSupEquiv D₂).symm ⟨i, mapSupWire (f i) w⟩ := by
  cases w with
  | inl x =>
    rw [tensorSupEquiv_symm_inl, mapSupWire_inl, mapSupWire_inl, tensorSupEquiv_symm_inl]
  | inr y =>
    rw [tensorSupEquiv_symm_inr, mapSupWire_inr, mapSupWire_inr, tensorSupEquiv_symm_inr]
    congr 1
    cases y with
    | inl p => rcases p with ⟨j, b⟩; simp; rfl
    | inr d => simp; rfl

namespace WiringDiagramRep

/-- Tensor product of an `I`-indexed family of wiring diagram representatives `φ i : X i → Y i`
into a representative `(⨂ i, X i) → (⨂ i, Y i)`. -/
def tensor {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (X i) (Y i)) :
    WiringDiagramRep (fun p : Σ i, J i ↦ X p.1 p.2) (BlackBox.tensor Y) where
  Delay := Σ i : I, (φ i).Delay
  finite_delay := by
    have : ∀ i, Finite (φ i).Delay := fun i ↦ (φ i).finite_delay
    infer_instance
  vsetDelay p := (φ p.1).vsetDelay p.2
  s d :=
    let p := tensorDemEquiv (fun i ↦ (φ i).Delay) d
    (tensorSupEquiv (fun i ↦ (φ i).Delay)).symm ⟨p.1, (φ p.1).s p.2⟩
  vset_comp d := by
    dsimp only
    rw [supVset_tensorSupEquiv_symm (vD := fun i ↦ (φ i).vsetDelay),
      (φ _).vset_comp, ← demVset_tensorDemEquiv (vD := fun i ↦ (φ i).vsetDelay)]
  non_inst z := by
    let q : Σ i, (Y i).outp := z
    refine ⟨(tensorInSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨q.1, (φ q.1).sOut q.2⟩, ?_⟩
    change (tensorSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨q.1, (φ q.1).s (.inl q.2)⟩ = _
    rw [(φ q.1).s_inl_eq, tensorSupEquiv_symm_inr]

@[simp, grind =] lemma tensor_delay {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (X i) (Y i)) :
    (tensor φ).Delay = Σ i : I, (φ i).Delay := rfl

@[simp, grind =] lemma tensor_vsetDelay {I : Type} [Finite I] {J : I → Type}
    [∀ i, Finite (J i)] {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (X i) (Y i)) (p : Σ i : I, (φ i).Delay) :
    (tensor φ).vsetDelay p = (φ p.1).vsetDelay p.2 := rfl

@[simp, grind =] lemma tensor_s {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (X i) (Y i))
    (d : DemWire (fun p : Σ i, J i ↦ X p.1 p.2) (BlackBox.tensor Y) (Σ i : I, (φ i).Delay)) :
    (tensor φ).s d =
      let p := tensorDemEquiv (fun i ↦ (φ i).Delay) d
      (tensorSupEquiv (fun i ↦ (φ i).Delay)).symm ⟨p.1, (φ p.1).s p.2⟩ := rfl

@[simp, grind =] lemma tensor_s_inl {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (X i) (Y i)) (p : Σ i : I, (Y i).outp) :
    (tensor φ).s (.inl p) =
      (tensorSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨p.1, (φ p.1).s (.inl p.2)⟩ := rfl

@[simp, grind =] lemma tensor_s_inr_inl {I : Type} [Finite I] {J : I → Type}
    [∀ i, Finite (J i)] {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (X i) (Y i)) (i : I) (j : J i) (a : (X i j).inp) :
    (tensor φ).s (.inr (.inl ⟨⟨i, j⟩, a⟩)) =
      (tensorSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨i, (φ i).s (.inr (.inl ⟨j, a⟩))⟩ := rfl

@[simp, grind =] lemma tensor_s_inr_inr {I : Type} [Finite I] {J : I → Type}
    [∀ i, Finite (J i)] {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (X i) (Y i)) (p : Σ i : I, (φ i).Delay) :
    (tensor φ).s (.inr (.inr p)) =
      (tensorSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨p.1, (φ p.1).s (.inr (.inr p.2))⟩ := rfl

@[simp, grind =] lemma tensor_sOut {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (X i) (Y i)) (p : Σ i : I, (Y i).outp) :
    (tensor φ).sOut p =
      (tensorInSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨p.1, (φ p.1).sOut p.2⟩ := by
  have h1 : (tensor φ).s (.inl p) =
      .inr ((tensorInSupEquiv (fun k ↦ (φ k).Delay)).symm ⟨p.1, (φ p.1).sOut p.2⟩) := by
    rw [tensor_s_inl, (φ p.1).s_inl_eq, tensorSupEquiv_symm_inr]
    rfl
  exact Sum.inr.inj (((tensor φ).s_inl_eq p).symm.trans h1)

lemma tensor_congr {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    {φ₁ φ₂ : ∀ i, WiringDiagramRep (X i) (Y i)} (h : ∀ i, (φ₁ i).Equiv (φ₂ i)) :
    (tensor φ₁).Equiv (tensor φ₂) := by
  choose e hv hs using h
  refine ⟨_root_.Equiv.sigmaCongrRight e, fun p ↦ hv p.1 p.2, ?_⟩
  change ∀ (d : DemWire (fun p : Σ i, J i ↦ X p.1 p.2) (BlackBox.tensor Y) (Σ i, (φ₁ i).Delay)),
    mapSupWire (⇑(_root_.Equiv.sigmaCongrRight e))
      ((tensorSupEquiv (fun i ↦ (φ₁ i).Delay)).symm
        ⟨(tensorDemEquiv (fun i ↦ (φ₁ i).Delay) d).1,
         (φ₁ (tensorDemEquiv (fun i ↦ (φ₁ i).Delay) d).1).s
           (tensorDemEquiv (fun i ↦ (φ₁ i).Delay) d).2⟩) =
    (tensorSupEquiv (fun i ↦ (φ₂ i).Delay)).symm
      ⟨(tensorDemEquiv (fun i ↦ (φ₂ i).Delay)
          (mapDemWire (⇑(_root_.Equiv.sigmaCongrRight e)) d)).1,
       (φ₂ (tensorDemEquiv (fun i ↦ (φ₂ i).Delay)
          (mapDemWire (⇑(_root_.Equiv.sigmaCongrRight e)) d)).1).s
         (tensorDemEquiv (fun i ↦ (φ₂ i).Delay)
          (mapDemWire (⇑(_root_.Equiv.sigmaCongrRight e)) d)).2⟩
  intro d
  have hmap : ⇑(_root_.Equiv.sigmaCongrRight e) =
      Sigma.map (_root_.id : I → I) (fun i ↦ (e i : (φ₁ i).Delay → (φ₂ i).Delay)) := by
    funext ⟨i, d'⟩; rfl
  rw [hmap, tensorSupEquiv_symm_map, tensorDemEquiv_map, hs]

end WiringDiagramRep

/-- Tensor product of an `I`-indexed family of wiring diagrams `φ i : WiringDiagram (X i) (Y i)`
in `𝒲`. -/
noncomputable def WiringDiagram.tensor {I : Type} [Finite I] {J : I → Type}
    [∀ i, Finite (J i)] {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    (φ : ∀ i, WiringDiagram (X i) (Y i)) :
    WiringDiagram (fun p : Σ i, J i ↦ X p.1 p.2) (BlackBox.tensor Y) :=
  WiringDiagram.mk (WiringDiagramRep.tensor fun i ↦ Quotient.out (φ i))

@[simp] lemma WiringDiagram.tensor_mk {I : Type} [Finite I] {J : I → Type}
    [∀ i, Finite (J i)] {X : ∀ i, J i → BlackBox.{u}} {Y : I → BlackBox.{u}}
    (φ : ∀ i, WiringDiagramRep (X i) (Y i)) :
    WiringDiagram.tensor (fun i ↦ WiringDiagram.mk (φ i)) =
      WiringDiagram.mk (WiringDiagramRep.tensor φ) := by
  apply WiringDiagram.sound
  apply WiringDiagramRep.tensor_congr
  intro i
  exact Quotient.mk_out (s := wdSetoid (X i) (Y i)) (φ i)

end Tensor

end Operations

section Examples

section Cookies

/-- Ingredient and intermediate-product wire kinds in the cookie-recipe wiring diagram. -/
inductive CookieWire : Type
  | eggs | milk | salt | sugar | flour | dryMix | wetMix | eggYolks | cookieBatter
  deriving DecidableEq

/-- Value type carried by each cookie wire kind, with a distinguished basepoint value. -/
inductive CookieAmount (w : CookieWire) : Type | default | units (n : ℕ)

/-- Pointed value set assigned to each cookie wire kind. -/
def cookieVset (w : CookieWire) : Pointed.{0} :=
  Pointed.of (CookieAmount.default (w := w))

/-- Input wires `{salt, sugar, flour}` of the dry-mix box `cookieX₁`. -/
inductive CookieX₁Inp : Type | salt | sugar | flour deriving DecidableEq

/-- Output wire `{dryMix}` of the dry-mix box `cookieX₁`. -/
inductive CookieX₁Outp : Type | dryMix deriving DecidableEq

/-- Input wires `{eggs, milk}` of the wet-mix box `cookieX₂`. -/
inductive CookieX₂Inp : Type | eggs | milk deriving DecidableEq

/-- Output wires `{eggYolks, wetMix}` of the wet-mix box `cookieX₂`. -/
inductive CookieX₂Outp : Type | eggYolks | wetMix deriving DecidableEq

/-- Input wires `{wetMix, dryMix}` of the batter-mixing box `cookieX₃`. -/
inductive CookieX₃Inp : Type | wetMix | dryMix deriving DecidableEq

/-- Output wire `{cookieBatter}` of the batter-mixing box `cookieX₃`. -/
inductive CookieX₃Outp : Type | cookieBatter deriving DecidableEq

/-- Input wires `{eggs, milk, salt, sugar, flour}` of the exterior cookie box `cookieY`. -/
inductive CookieYInp : Type | eggs | milk | salt | sugar | flour deriving DecidableEq

/-- Output wires `{eggYolks, cookieBatter}` of the exterior cookie box `cookieY`. -/
inductive CookieYOutp : Type | eggYolks | cookieBatter deriving DecidableEq

instance instFiniteCookieX₁Inp : Finite CookieX₁Inp := Finite.of_equiv (Fin 3)
  ⟨fun | 0 => .salt | 1 => .sugar | 2 => .flour, fun | .salt => 0 | .sugar => 1 | .flour => 2,
   fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl, fun | .salt | .sugar | .flour => rfl⟩
instance instFiniteCookieX₁Outp : Finite CookieX₁Outp :=
  Finite.of_equiv PUnit ⟨fun _ ↦ .dryMix, fun _ ↦ .unit, fun _ ↦ rfl, fun | .dryMix => rfl⟩
instance instFiniteCookieX₂Inp : Finite CookieX₂Inp := Finite.of_equiv Bool
  ⟨fun b ↦ bif b then .milk else .eggs, fun | .eggs => false | .milk => true,
   fun | false | true => rfl, fun | .eggs | .milk => rfl⟩
instance instFiniteCookieX₂Outp : Finite CookieX₂Outp := Finite.of_equiv Bool
  ⟨fun b ↦ bif b then .wetMix else .eggYolks, fun | .eggYolks => false | .wetMix => true,
   fun | false | true => rfl, fun | .eggYolks | .wetMix => rfl⟩
instance instFiniteCookieX₃Inp : Finite CookieX₃Inp := Finite.of_equiv Bool
  ⟨fun b ↦ bif b then .dryMix else .wetMix, fun | .wetMix => false | .dryMix => true,
   fun | false | true => rfl, fun | .wetMix | .dryMix => rfl⟩
instance instFiniteCookieX₃Outp : Finite CookieX₃Outp := Finite.of_equiv PUnit
  ⟨fun _ ↦ .cookieBatter, fun _ ↦ .unit, fun _ ↦ rfl, fun | .cookieBatter => rfl⟩
instance instFiniteCookieYInp : Finite CookieYInp := Finite.of_equiv (Fin 5)
  ⟨fun | 0 => .eggs | 1 => .milk | 2 => .salt | 3 => .sugar | 4 => .flour,
   fun | .eggs => 0 | .milk => 1 | .salt => 2 | .sugar => 3 | .flour => 4,
   fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl,
   fun | .eggs | .milk | .salt | .sugar | .flour => rfl⟩
instance instFiniteCookieYOutp : Finite CookieYOutp := Finite.of_equiv Bool
  ⟨fun b ↦ bif b then .cookieBatter else .eggYolks,
   fun | .eggYolks => false | .cookieBatter => true,
   fun | false | true => rfl, fun | .eggYolks | .cookieBatter => rfl⟩

/-- First interior box `X₁` in the cookie-recipe example (dry mix). -/
def cookieX₁ : BlackBox.{0} where
  inp := CookieX₁Inp; outp := CookieX₁Outp
  vset | .inl .salt => cookieVset .salt | .inl .sugar => cookieVset .sugar
       | .inl .flour => cookieVset .flour | .inr .dryMix => cookieVset .dryMix

/-- Second interior box `X₂` in the cookie-recipe example (wet mix and egg yolks). -/
def cookieX₂ : BlackBox.{0} where
  inp := CookieX₂Inp; outp := CookieX₂Outp
  vset | .inl .eggs => cookieVset .eggs | .inl .milk => cookieVset .milk
       | .inr .eggYolks => cookieVset .eggYolks | .inr .wetMix => cookieVset .wetMix

/-- Third interior box `X₃` in the cookie-recipe example (cookie batter). -/
def cookieX₃ : BlackBox.{0} where
  inp := CookieX₃Inp; outp := CookieX₃Outp
  vset | .inl .wetMix => cookieVset .wetMix | .inl .dryMix => cookieVset .dryMix
       | .inr .cookieBatter => cookieVset .cookieBatter

/-- Three-element input box family `(X₁, X₂, X₃)` for the cookie-recipe wiring diagram. -/
def cookieFamily : Fin 3 → BlackBox.{0}
  | 0 => cookieX₁ | 1 => cookieX₂ | 2 => cookieX₃

/-- Exterior black box `Y` in the cookie-recipe example. -/
def cookieY : BlackBox.{0} where
  inp := CookieYInp; outp := CookieYOutp
  vset | .inl .eggs => cookieVset .eggs | .inl .milk => cookieVset .milk
       | .inl .salt => cookieVset .salt | .inl .sugar => cookieVset .sugar
       | .inl .flour => cookieVset .flour | .inr .eggYolks => cookieVset .eggYolks
       | .inr .cookieBatter => cookieVset .cookieBatter

/-- Wiring diagram representative `φ : (X₁, X₂, X₃) → Y` for the cookie-recipe example. -/
def cookieDiagramRep : WiringDiagramRep cookieFamily cookieY where
  Delay := PEmpty; vsetDelay := PEmpty.elim
  s | .inl .eggYolks => .inr (.inl ⟨1, CookieX₂Outp.eggYolks⟩)
    | .inl .cookieBatter => .inr (.inl ⟨2, CookieX₃Outp.cookieBatter⟩)
    | .inr (.inl ⟨0, CookieX₁Inp.salt⟩) => .inl .salt
    | .inr (.inl ⟨0, CookieX₁Inp.sugar⟩) => .inl .sugar
    | .inr (.inl ⟨0, CookieX₁Inp.flour⟩) => .inl .flour
    | .inr (.inl ⟨1, CookieX₂Inp.eggs⟩) => .inl .eggs
    | .inr (.inl ⟨1, CookieX₂Inp.milk⟩) => .inl .milk
    | .inr (.inl ⟨2, CookieX₃Inp.wetMix⟩) => .inr (.inl ⟨1, CookieX₂Outp.wetMix⟩)
    | .inr (.inl ⟨2, CookieX₃Inp.dryMix⟩) => .inr (.inl ⟨0, CookieX₁Outp.dryMix⟩)
    | .inr (.inr d) => PEmpty.elim d
  vset_comp
    | .inl .eggYolks | .inl .cookieBatter => rfl
    | .inr (.inl ⟨0, CookieX₁Inp.salt⟩) | .inr (.inl ⟨0, CookieX₁Inp.sugar⟩) => rfl
    | .inr (.inl ⟨0, CookieX₁Inp.flour⟩) | .inr (.inl ⟨1, CookieX₂Inp.eggs⟩) => rfl
    | .inr (.inl ⟨1, CookieX₂Inp.milk⟩) | .inr (.inl ⟨2, CookieX₃Inp.wetMix⟩) => rfl
    | .inr (.inl ⟨2, CookieX₃Inp.dryMix⟩) => rfl
    | .inr (.inr d) => PEmpty.elim d
  non_inst
    | .eggYolks => ⟨.inl ⟨1, CookieX₂Outp.eggYolks⟩, rfl⟩
    | .cookieBatter => ⟨.inl ⟨2, CookieX₃Outp.cookieBatter⟩, rfl⟩

/-- Quotient wiring diagram `φ : (X₁, X₂, X₃) → Y` for the cookie-recipe example. -/
def cookieDiagram : WiringDiagram cookieFamily cookieY := WiringDiagram.mk cookieDiagramRep

/-- Definitional expansion of `cookieDiagram`. -/
lemma cookieDiagram_def : cookieDiagram = WiringDiagram.mk cookieDiagramRep := rfl

end Cookies

section GroundingFibonacci

/-- Pointed set `N = (ℕ, 1)` of natural numbers with basepoint `1` used in the Fibonacci
running example. -/
def natPointed : Pointed.{0} := Pointed.of (1 : ℕ)

/-- Definitional expansion of `natPointed`. -/
lemma natPointed_def : natPointed = Pointed.of (1 : ℕ) := rfl

/-- Input wires `{a_X, b_X}` of the box `X` in the Fibonacci running example. -/
inductive FibXInp : Type | a | b deriving DecidableEq

/-- Output wire `{c_X}` of the box `X` in the Fibonacci running example. -/
inductive FibXOutp : Type | c deriving DecidableEq

/-- Input wire `{a_Y}` of the box `Y` in the Fibonacci running example. -/
inductive FibYInp : Type | a deriving DecidableEq

/-- Output wire `{c_Y}` of the box `Y` in the Fibonacci running example. -/
inductive FibYOutp : Type | c deriving DecidableEq

/-- Output wire `{c_Z}` of the box `Z` in the Fibonacci running example. -/
inductive FibZOutp : Type | c deriving DecidableEq

instance instFiniteFibXInp : Finite FibXInp :=
  Finite.of_equiv Bool ⟨fun b ↦ bif b then .b else .a,
    fun | .a => false | .b => true, fun | false | true => rfl, fun | .a | .b => rfl⟩

instance instFiniteFibXOutp : Finite FibXOutp :=
  Finite.of_equiv PUnit ⟨fun _ ↦ .c, fun _ ↦ .unit, fun _ ↦ rfl, fun | .c => rfl⟩

instance instFiniteFibYInp : Finite FibYInp :=
  Finite.of_equiv PUnit ⟨fun _ ↦ .a, fun _ ↦ .unit, fun _ ↦ rfl, fun | .a => rfl⟩

instance instFiniteFibYOutp : Finite FibYOutp :=
  Finite.of_equiv PUnit ⟨fun _ ↦ .c, fun _ ↦ .unit, fun _ ↦ rfl, fun | .c => rfl⟩

instance instFiniteFibZOutp : Finite FibZOutp :=
  Finite.of_equiv PUnit ⟨fun _ ↦ .c, fun _ ↦ .unit, fun _ ↦ rfl, fun | .c => rfl⟩

/-- Black box `X` with two inputs `{a_X, b_X}` and one output `{c_X}`, valued in `N = (ℕ, 1)`. -/
def fibX : BlackBox.{0} where inp := FibXInp; outp := FibXOutp; vset _ := natPointed

@[simp, grind =] lemma fibX_inp : fibX.inp = FibXInp := rfl
@[simp, grind =] lemma fibX_outp : fibX.outp = FibXOutp := rfl
@[simp, grind =] lemma fibX_inpVset (w : FibXInp) : fibX.inpVset w = natPointed := rfl
@[simp, grind =] lemma fibX_outpVset (w : FibXOutp) : fibX.outpVset w = natPointed := rfl

/-- Black box `Y` with one input `{a_Y}` and one output `{c_Y}`, valued in `N = (ℕ, 1)`. -/
def fibY : BlackBox.{0} where inp := FibYInp; outp := FibYOutp; vset _ := natPointed

@[simp, grind =] lemma fibY_inp : fibY.inp = FibYInp := rfl
@[simp, grind =] lemma fibY_outp : fibY.outp = FibYOutp := rfl
@[simp, grind =] lemma fibY_inpVset (w : FibYInp) : fibY.inpVset w = natPointed := rfl
@[simp, grind =] lemma fibY_outpVset (w : FibYOutp) : fibY.outpVset w = natPointed := rfl

/-- Black box `Z` with empty input wire set and one output `{c_Z}` valued in `N = (ℕ, 1)`. -/
def fibZ : BlackBox.{0} where inp := PEmpty; outp := FibZOutp; vset _ := natPointed

@[simp, grind =] lemma fibZ_inp : fibZ.inp = PEmpty := rfl
@[simp, grind =] lemma fibZ_outp : fibZ.outp = FibZOutp := rfl
@[simp, grind =] lemma fibZ_outpVset (w : FibZOutp) : fibZ.outpVset w = natPointed := rfl

/-- Representative for `φ : X → Y` in the Fibonacci running example, with empty delay set and
supplier assignment `c_Y ↦ c_X`, `a_X ↦ a_Y`, `b_X ↦ c_X`. -/
def fibPhiRep : WDRep₁ fibX fibY where
  Delay := PEmpty
  vsetDelay := PEmpty.elim
  s
    | .inl .c => .inr (.inl ⟨PUnit.unit, .c⟩)
    | .inr (.inl ⟨_, .a⟩) => .inl .a
    | .inr (.inl ⟨_, .b⟩) => .inr (.inl ⟨PUnit.unit, .c⟩)
    | .inr (.inr d) => PEmpty.elim d
  vset_comp
    | .inl .c | .inr (.inl ⟨_, .a⟩) | .inr (.inl ⟨_, .b⟩) => rfl
    | .inr (.inr d) => PEmpty.elim d
  non_inst | .c => ⟨.inl ⟨PUnit.unit, .c⟩, rfl⟩

@[simp, grind =] lemma fibPhiRep_delay : fibPhiRep.Delay = PEmpty := rfl
@[simp, grind =] lemma fibPhiRep_s_inl :
    fibPhiRep.s (.inl .c) = .inr (.inl ⟨PUnit.unit, .c⟩) := rfl
@[simp, grind =] lemma fibPhiRep_s_inr_inl_a (u : PUnit) :
    fibPhiRep.s (.inr (.inl ⟨u, .a⟩)) = .inl .a := rfl
@[simp, grind =] lemma fibPhiRep_s_inr_inl_b (u : PUnit) :
    fibPhiRep.s (.inr (.inl ⟨u, .b⟩)) = .inr (.inl ⟨PUnit.unit, .c⟩) := rfl
@[simp, grind =] lemma fibPhiRep_sOut : fibPhiRep.sOut .c = .inl ⟨PUnit.unit, .c⟩ :=
  Sum.inr.inj (fibPhiRep.s_inl_eq .c).symm

/-- Quotient wiring diagram `φ : X → Y` in the Fibonacci running example. -/
def fibPhi : WiringDiagram₁ fibX fibY := WiringDiagram.mk fibPhiRep

/-- Definitional expansion of `fibPhi`. -/
lemma fibPhi_def : fibPhi = WiringDiagram.mk fibPhiRep := rfl

/-- Representative for `ψ : Y → Z` in the Fibonacci running example, with singleton delay set
`{d_ψ}` valued in `N = (ℕ, 1)` and supplier assignment `c_Z ↦ d_ψ`, `a_Y ↦ d_ψ`, `d_ψ ↦ c_Y`. -/
def fibPsiRep : WDRep₁ fibY fibZ where
  Delay := PUnit
  vsetDelay _ := natPointed
  s
    | .inl .c => .inr (.inr PUnit.unit)
    | .inr (.inl ⟨_, .a⟩) => .inr (.inr PUnit.unit)
    | .inr (.inr _) => .inr (.inl ⟨PUnit.unit, .c⟩)
  vset_comp | .inl .c | .inr (.inl ⟨_, .a⟩) | .inr (.inr _) => rfl
  non_inst | .c => ⟨.inr PUnit.unit, rfl⟩

@[simp, grind =] lemma fibPsiRep_delay : fibPsiRep.Delay = PUnit := rfl
@[simp, grind =] lemma fibPsiRep_vsetDelay (d : PUnit) :
    fibPsiRep.vsetDelay d = natPointed := rfl
@[simp, grind =] lemma fibPsiRep_s_inl :
    fibPsiRep.s (.inl .c) = .inr (.inr PUnit.unit) := rfl
@[simp, grind =] lemma fibPsiRep_s_inr_inl (u : PUnit) :
    fibPsiRep.s (.inr (.inl ⟨u, .a⟩)) = .inr (.inr PUnit.unit) := rfl
@[simp, grind =] lemma fibPsiRep_s_inr_inr (d : PUnit) :
    fibPsiRep.s (.inr (.inr d)) = .inr (.inl ⟨PUnit.unit, .c⟩) := rfl
@[simp, grind =] lemma fibPsiRep_sOut : fibPsiRep.sOut .c = .inr PUnit.unit :=
  Sum.inr.inj (fibPsiRep.s_inl_eq .c).symm

/-- Quotient wiring diagram `ψ : Y → Z` in the Fibonacci running example. -/
def fibPsi : WiringDiagram₁ fibY fibZ := WiringDiagram.mk fibPsiRep

/-- Definitional expansion of `fibPsi`. -/
lemma fibPsi_def : fibPsi = WiringDiagram.mk fibPsiRep := rfl

end GroundingFibonacci

end Examples

end Papers.arxiv_1307_6894
