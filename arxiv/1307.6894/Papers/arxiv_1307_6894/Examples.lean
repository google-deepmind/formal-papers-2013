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

public import Papers.arxiv_1307_6894.PropagatorAlgebra
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Concrete Propagator Examples, Fibonacci Cascade, and Formalization Notes

Formalizes Sections 3.3 and 3.4 of Rupel and Spivak (`arXiv:1307.6894v1`) under standard Lean
axioms: `runningSumProp`, `plusProp`, `onePlusSumProp`, `fibProp`, Lucas's partial-sum identity,
the composition verification along `fibOmega`, the disproof and sharp repair of the displayed
partial-sum formula at `main.tex:1942`, and intended-domain non-vacuity.

## Main declarations

- `sumBox`, `runningSumProp`, `runningSum_check`: integer running-sum black box and propagator.
- `plusProp`, `plusProp_example`: natural-number addition propagator on `fibX`.
- `onePlusSumProp`, `onePlusSumProp_spec`, `onePlusSumProp_spec_range`,
  `onePlusSumProp_spec_take_sum`, `onePlusSumProp_nil`, `onePlusSumProp_singleton`,
  `onePlusSumProp_pair`: cascade evaluation of `P(fibPhi)(plusProp)`.
- `fibProp`, `fibProp_spec`, `fibProp_table_0`–`fibProp_table_4`, `lucas_fib_identity`,
  `fib_comp_check`: `P(fibPsi)(onePlusSumProp)`, Lucas's identity, and `P(fibOmega)(plusProp)`.
- `fib_line_1942_counterexample`, `fib_line_1942_counterexample_general`,
  `fib_line_1942_repaired`, `intended_domain_nonvacuous`: `main.tex:1942` disproof/repair and
  intended-domain non-vacuity.

## Source correspondence

From `main.tex` (`arXiv:1307.6894v1`): Section 3.3
(`lines 1759–1767`: `runningSumProp`), Section 3.4 (`lines 1851–1860`: `plusProp`), the `"1+Σ"`
display and table (`lines 1898–1921`: `onePlusSumProp`), Fibonacci table and Lucas's identity
(`lines 1923–1944`: `fibProp`, `lucas_fib_identity`), and `ω = ψ ∘ φ` composition check
(`lines 1965–2077`: `fib_comp_check`).

## Formalization notes

At `main.tex:1942` (Section 3.4), for `ℓ` of length `t`, the display prints the final output
entry with upper summation limit `t - 2` (`"Fib"(t)`), rather than `t - 1` (`"Fib"(t + 1)`).
Formalized in `fib_line_1942_counterexample`, `fib_line_1942_counterexample_general`, and
`fib_line_1942_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_1307_6894

open CategoryTheory

section Helpers

private lemma list_zipWith_map {α β γ δ : Type*} (f : β → γ → δ) (g₁ : α → β) (g₂ : α → γ)
    (l : List α) : List.zipWith f (l.map g₁) (l.map g₂) = l.map (fun x ↦ f (g₁ x) (g₂ x)) := by
  induction l with | nil => rfl | cons hd tl ih => exact congrArg (f (g₁ hd) (g₂ hd) :: ·) ih

private lemma list_scanl_dropLast {α β : Type*} (f : β → α → β) (b : β) {l : List α}
    (hl : 1 ≤ l.length) : (List.scanl f b l).dropLast = List.scanl f b l.dropLast := by
  have htake : (List.scanl f b l).dropLast = (List.scanl f b l).take ((l.length - 1) + 1) := by
    rw [List.dropLast_eq_take, List.length_scanl]; congr 1; omega
  rw [htake, List.take_scanl, ← List.dropLast_eq_take]

private lemma nat_scanl_eq_cons_zipWith (b : ℕ) (u : List ℕ) :
    List.scanl (· + ·) b u = b :: List.zipWith (· + ·) u (List.scanl (· + ·) b u).dropLast := by
  induction u generalizing b with
  | nil => simp [List.scanl_nil]
  | cons a as ih =>
    rw [List.scanl_cons]
    have hne : List.scanl (· + ·) (b + a) as ≠ [] := by
      intro h; have hl := congrArg List.length h; simp at hl
    rw [List.dropLast_cons_of_ne_nil hne, List.zipWith_cons_cons, Nat.add_comm a b]
    exact congrArg (b :: ·) (ih (b + a))

private lemma list_scanl_add_getElem (b : ℕ) (u : List ℕ) {k : ℕ} (hk : k ≤ u.length) :
    (List.scanl (· + ·) b u)[k]'(by rw [List.length_scanl]; omega) =
      b + ∑ i : Fin k, u[i.1]'(lt_of_lt_of_le i.2 hk) := by
  induction u generalizing b k with
  | nil =>
    obtain rfl : k = 0 := by simp only [List.length_nil] at hk; omega
    simp [List.scanl_nil]
  | cons a as ih =>
    cases k with
    | zero => simp [List.scanl_cons]
    | succ k' =>
      simp only [List.scanl_cons, List.getElem_cons_succ, Fin.sum_univ_succ, Fin.val_zero,
        List.getElem_cons_zero, Fin.val_succ]
      rw [ih (b + a) (by simp only [List.length_cons] at hk; omega), Nat.add_assoc]

private def natCast {P : Pointed.{0}} (h : P = natPointed) (x : P) : ℕ :=
  castPointed (h.trans natPointed_def) x
private lemma natCast_def {P : Pointed.{0}} (h : P = natPointed) (x : P) :
    natCast h x = castPointed (h.trans natPointed_def) x := rfl
private lemma natCast_trans {P Q : Pointed.{0}} (hPQ : P = Q) (hQ : Q = natPointed) (x : P) :
    natCast hQ (castPointed hPQ x) = natCast (hPQ.trans hQ) x := by subst hPQ; rfl
private lemma natCast_point {P : Pointed.{0}} (h : P = natPointed) :
    natCast h P.point = (1 : ℕ) := castPointed_point (h.trans natPointed_def)

private def inDemInp {I : Type} {Y : I → BlackBox.{0}} {D : Type} (i : I) (a : (Y i).inp) :
    InDemWire Y D := .inl ⟨i, a⟩
private def inDemDel {I : Type} {Y : I → BlackBox.{0}} {D : Type} (d : D) :
    InDemWire Y D := .inr d
private def demInt {I : Type} {Y : I → BlackBox.{0}} {Z : BlackBox.{0}} {D : Type}
    (w : InDemWire Y D) : DemWire Y Z D := .inr w
private def inSupOut {I : Type} {Y : I → BlackBox.{0}} {D : Type} (i : I) (b : (Y i).outp) :
    InSupWire Y D := .inl ⟨i, b⟩
private def inSupDel {I : Type} {Y : I → BlackBox.{0}} {D : Type} (d : D) :
    InSupWire Y D := .inr d
private def supExt {I : Type} {Y : I → BlackBox.{0}} {Z : BlackBox.{0}} {D : Type}
    (x : Z.inp) : SupWire Y Z D := .inl x
private def supInt {I : Type} {Y : I → BlackBox.{0}} {Z : BlackBox.{0}} {D : Type}
    (y : InSupWire Y D) : SupWire Y Z D := .inr y

private lemma inDemVset_inp {I : Type} {Y : I → BlackBox.{0}} {D : Type} (vD : D → Pointed.{0})
    (i : I) (a : (Y i).inp) : inDemVset Y vD (inDemInp i a) = (Y i).inpVset a := rfl
private lemma inDemVset_del {I : Type} {Y : I → BlackBox.{0}} {D : Type} (vD : D → Pointed.{0})
    (d : D) : inDemVset Y vD (inDemDel d) = vD d := rfl
private lemma inSupVset_out {I : Type} {Y : I → BlackBox.{0}} {D : Type} (vD : D → Pointed.{0})
    (i : I) (b : (Y i).outp) : inSupVset Y vD (inSupOut i b) = (Y i).outpVset b := rfl
private lemma inSupVset_del {I : Type} {Y : I → BlackBox.{0}} {D : Type} (vD : D → Pointed.{0})
    (d : D) : inSupVset Y vD (inSupDel d) = vD d := rfl
private lemma supVset_ext {I : Type} {Y : I → BlackBox.{0}} {Z : BlackBox.{0}} {D : Type}
    (vD : D → Pointed.{0}) (x : Z.inp) : supVset Y Z vD (supExt x) = Z.inpVset x := rfl
private lemma supVset_int {I : Type} {Y : I → BlackBox.{0}} {Z : BlackBox.{0}} {D : Type}
    (vD : D → Pointed.{0}) (y : InSupWire Y D) :
    supVset Y Z vD (supInt y) = inSupVset Y vD y := rfl

private def wireNat {W : Type} {v : W → Pointed.{0}} (l : List (vsetProd v)) (w : W)
    (hv : v w = natPointed) : List ℕ := (wireProj w l).map (natCast hv)
private lemma wireNat_def {W : Type} {v : W → Pointed.{0}} (l : List (vsetProd v)) (w : W)
    (hv : v w = natPointed) : wireNat l w hv = (wireProj w l).map (natCast hv) := rfl
@[simp] private lemma wireNat_length {W : Type} {v : W → Pointed.{0}} (l : List (vsetProd v))
    (w : W) (hv : v w = natPointed) : (wireNat l w hv).length = l.length := by
  rw [wireNat_def, List.length_map, wireProj_length]
private lemma wireNat_nil {W : Type} {v : W → Pointed.{0}} (w : W) (hv : v w = natPointed) :
    wireNat ([] : List (vsetProd v)) w hv = [] := by rw [wireNat_def, wireProj_nil, List.map_nil]
private lemma wireNat_get {W : Type} {v : W → Pointed.{0}} (l : List (vsetProd v)) (w : W)
    (hv : v w = natPointed) {i : ℕ} (hi : i < l.length) :
    (wireNat l w hv)[i]'(by simp only [wireNat_length]; exact hi) = natCast hv ((l[i]'hi) w) := by
  simp only [wireNat_def, List.getElem_map]; erw [wireProj_get]
private lemma wireNat_dropLast {W : Type} {v : W → Pointed.{0}} (l : List (vsetProd v)) (w : W)
    (hv : v w = natPointed) : wireNat l.dropLast w hv = (wireNat l w hv).dropLast := by
  rw [wireNat_def, wireProj_dropLast, List.map_dropLast, wireNat_def]
private lemma wireNat_congr {W : Type} {v : W → Pointed.{0}} (l : List (vsetProd v)) {w₁ w₂ : W}
    (hw : w₁ = w₂) (hv₁ : v w₁ = natPointed) (hv₂ : v w₂ = natPointed) :
    wireNat l w₁ hv₁ = wireNat l w₂ hv₂ := by subst hw; rfl

private lemma wireNat_map_inDemInp {I : Type} {Y : I → BlackBox.{0}} {D : Type}
    (vD : D → Pointed.{0}) (l : List (vsetProd (inDemVset Y vD))) (i : I) (a : (Y i).inp)
    (hv : (Y i).inpVset a = natPointed) :
    (l.map fun x w ↦ castPointed (inDemVset_inp (Y := Y) vD i w) (x (inDemInp i w))).map
        (fun x ↦ natCast hv (x a)) =
      wireNat l (inDemInp i a) (by rw [inDemVset_inp]; exact hv) := by
  rw [wireNat_def, wireProj_def, List.map_map, List.map_map]
  exact List.map_congr_left fun x _ ↦ natCast_trans _ hv _

private lemma wireNat_cast_inDemInp {I : Type} {Y : I → BlackBox.{0}} {D : Type}
    (vD : D → Pointed.{0}) (l : List (vsetProd (inDemVset Y vD))) (i : I) (a : (Y i).inp)
    (hv : (Y i).inpVset a = natPointed) :
    wireNat (l.map fun x w ↦ castPointed (inDemVset_inp (Y := Y) vD i w) (x (inDemInp i w)))
        a hv =
      wireNat l (inDemInp i a) (by rw [inDemVset_inp]; exact hv) := by
  rw [wireNat_def, wireProj_def, List.map_map]; exact wireNat_map_inDemInp vD l i a hv

private lemma wireNat_shuttleIn {I : Type} [Finite I] {Y : I → BlackBox.{0}} {Z : BlackBox.{0}}
    (r : WiringDiagramRep Y Z) (c : List (vsetProd (supVset Y Z r.vsetDelay)))
    (w : InDemWire Y r.Delay) (hv : inDemVset Y r.vsetDelay w = natPointed)
    (hv' : supVset Y Z r.vsetDelay (r.s (demInt w)) = natPointed) :
    wireNat (shuttleIn r c) w hv = wireNat c (r.s (demInt w)) hv' := by
  erw [wireNat_def, wireProj_shuttleIn, List.map_map, wireNat_def]
  exact List.map_congr_left fun x _ ↦ natCast_trans _ hv x

private lemma wireNat_cascadeOf_inl {I : Type} [Finite I] {Y : I → BlackBox.{0}}
    {Z : BlackBox.{0}} (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y))
    (l : List (vsetProd Z.inpVset)) (x : Z.inp)
    (hv : supVset Y Z r.vsetDelay (supExt x) = natPointed) (hv' : Z.inpVset x = natPointed) :
    wireNat (cascadeOf r g l) (supExt x) hv = wireNat l x hv' :=
  congrArg (List.map (natCast hv)) (wireProj_cascadeOf_inl r g x l)

private lemma wireNat_cascadeOf_inr_pos {I : Type} [Finite I] {Y : I → BlackBox.{0}}
    {Z : BlackBox.{0}} (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y))
    {l : List (vsetProd Z.inpVset)} (hl : 1 ≤ l.length) (y : InSupWire Y r.Delay)
    (hv : supVset Y Z r.vsetDelay (supInt y) = natPointed)
    (hv' : inSupVset Y r.vsetDelay y = natPointed) :
    wireNat (cascadeOf r g l) (supInt y) hv =
      wireNat (evalPropOf r g (shuttleIn r (cascadeOf r g l.dropLast))) y hv' :=
  congrArg (List.map (natCast hv)) (wireProj_cascadeOf_inr_pos r g y hl)

private lemma wireNat_evalPropOf_tensor {I : Type} [Finite I] {Y : I → BlackBox.{0}}
    {Z : BlackBox.{0}} (r : WiringDiagramRep Y Z) (g : ∀ i : I, Propagator (Y i))
    (l : List (vsetProd (inDemVset Y r.vsetDelay))) (i : I) (b : (Y i).outp)
    (hv : inSupVset Y r.vsetDelay (inSupOut i b) = natPointed)
    (hv' : (Y i).outpVset b = natPointed) :
    wireNat (evalPropOf r (Propagator.tensor g) l) (inSupOut i b) hv =
      wireNat (g i (l.map fun x w ↦ castPointed (inDemVset_inp (Y := Y) r.vsetDelay i w)
        (x (inDemInp i w)))) b hv' := by
  have hmap : (l.map fun x (q : (BlackBox.tensor Y).inp) ↦ x (.inl q)).map (fun x a ↦ x ⟨i, a⟩) =
      l.map fun x w ↦ castPointed (inDemVset_inp (Y := Y) r.vsetDelay i w)
        (x (inDemInp i w)) := by
    erw [List.map_map]; exact List.map_congr_left fun x _ ↦ funext fun w ↦ (castPointed_rfl _).symm
  refine (congrArg (List.map (natCast hv))
    ((wireProj_evalPropOf_inl r (Propagator.tensor g) ⟨i, b⟩ l).trans
      (wireProj_tensor g i b _))).trans ?_
  erw [hmap]; rfl

private lemma wireNat_evalPropOf_inr {I : Type} [Finite I] {Y : I → BlackBox.{0}}
    {Z : BlackBox.{0}} (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y))
    (l : List (vsetProd (inDemVset Y r.vsetDelay))) (d : r.Delay)
    (hv : inSupVset Y r.vsetDelay (inSupDel d) = natPointed)
    (hv' : inDemVset Y r.vsetDelay (inDemDel d) = natPointed) :
    wireNat (evalPropOf r g l) (inSupDel d) hv = 1 :: wireNat l (inDemDel d) hv' := by
  refine (congrArg (List.map (natCast hv)) (wireProj_evalPropOf_inr r g d l)).trans ?_
  erw [delayProp_apply, List.map_append, List.map_replicate, List.replicate_one,
    List.singleton_append]
  exact congrArg (· :: _) (natCast_point hv)

private lemma wireNat_propagatorRepMapOf {I : Type} [Finite I] {Y : I → BlackBox.{0}}
    {Z : BlackBox.{0}} (r : WiringDiagramRep Y Z) (g : Propagator (BlackBox.tensor Y))
    (l : List (vsetProd Z.inpVset)) (z : Z.outp) (hv : Z.outpVset z = natPointed)
    (hv' : inSupVset Y r.vsetDelay (r.sOut z) = natPointed) :
    wireNat (propagatorRepMapOf r g l) z hv =
      wireNat (evalPropOf r g (shuttleIn r (cascadeOf r g l))) (r.sOut z) hv' := by
  erw [wireNat_def, wireProj_propagatorRepMapOf, List.map_map, wireNat_def]
  exact List.map_congr_left fun x _ ↦ natCast_trans _ hv x

private lemma wireProj_nat_of_wireNat {W : Type} {v : W → Pointed.{0}} (l : List (vsetProd v))
    (w : W) (hv : v w = natPointed) (u : List ℕ) (h : wireNat l w hv = u) :
    wireProj w l = u.map (castPointed (hv.trans natPointed_def).symm) := by
  rw [← h, wireNat_def, List.map_map]
  exact (List.map_id _).symm.trans
    (List.map_congr_left fun x _ ↦ (castPointed_apply_symm (hv.trans natPointed_def) x).symm)

private lemma wireNat_getElem_eq {W : Type} {v : W → Pointed.{0}} (l : List (vsetProd v)) (w : W)
    (hv : v w = natPointed) {u : List ℕ} (hu : wireNat l w hv = u) (k : ℕ) (hk : k < l.length)
    (hku : k < u.length) :
    castPointed (hv.trans natPointed_def) ((wireProj w l)[k]'(by rw [wireProj_length]; exact hk)) =
      u[k]'hku := by
  have h1 : (wireNat l w hv)[k]? = some (castPointed (hv.trans natPointed_def)
      ((wireProj w l)[k]'(by rw [wireProj_length]; exact hk))) := by
    rw [wireNat_def, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [wireProj_length]; exact hk), Option.map_some]; rfl
  exact Option.some.inj (h1.symm.trans (by rw [hu, List.getElem?_eq_getElem hku]))

private def fibXInA : fibX.inp := cast fibX_inp.symm FibXInp.a
private def fibXInB : fibX.inp := cast fibX_inp.symm FibXInp.b
private def fibXOutC : fibX.outp := cast fibX_outp.symm FibXOutp.c
private def fibYInA : fibY.inp := cast fibY_inp.symm FibYInp.a
private def fibYOutC : fibY.outp := cast fibY_outp.symm FibYOutp.c
private def fibZOutC : fibZ.outp := cast fibZ_outp.symm FibZOutp.c
private def fibPsiD : fibPsiRep.Delay := cast fibPsiRep_delay.symm PUnit.unit
private lemma fibXInA_vset : fibX.inpVset fibXInA = natPointed := fibX_inpVset .a
private lemma fibXInB_vset : fibX.inpVset fibXInB = natPointed := fibX_inpVset .b
private lemma fibXOutC_vset : fibX.outpVset fibXOutC = natPointed := fibX_outpVset .c
private lemma fibYInA_vset : fibY.inpVset fibYInA = natPointed := fibY_inpVset .a
private lemma fibYOutC_vset : fibY.outpVset fibYOutC = natPointed := fibY_outpVset .c
private lemma fibZOutC_vset : fibZ.outpVset fibZOutC = natPointed := fibZ_outpVset .c
private lemma fibPsiD_vset : fibPsiRep.vsetDelay fibPsiD = natPointed := fibPsiRep_vsetDelay .unit

end Helpers

section RunningSum

/-- Black box with a single integer-valued input wire and output wire (basepoint `0 : ℤ`). -/
def sumBox : BlackBox.{0} where inp := PUnit; outp := PUnit; vset _ := Pointed.of (0 : ℤ)

@[simp, grind =] lemma sumBox_inp : sumBox.inp = PUnit := rfl
@[simp, grind =] lemma sumBox_outp : sumBox.outp = PUnit := rfl
@[simp, grind =] lemma sumBox_inpVset (w : PUnit) : sumBox.inpVset w = Pointed.of (0 : ℤ) := rfl
@[simp, grind =] lemma sumBox_outpVset (w : PUnit) : sumBox.outpVset w = Pointed.of (0 : ℤ) := rfl

/-- Running-sum `1`-historical propagator of type `sumBox`, prepending `0` and emitting prefix
sums of the input list. -/
def runningSumProp : Propagator sumBox where
  toFun l :=
    (List.scanl (· + ·) (0 : ℤ)
      (l.map fun x ↦ castPointed (sumBox_inpVset PUnit.unit) (x PUnit.unit))).map
      fun s w ↦ castPointed (sumBox_outpVset w).symm s
  length_eq l := by rw [List.length_map, List.length_scanl, List.length_map]
  dropLast_eq l hl := by
    rw [← List.map_dropLast,
      list_scanl_dropLast (· + ·) (0 : ℤ) (by rw [List.length_map]; exact hl),
      ← List.map_dropLast]

/-- Evaluation formula for `runningSumProp`. -/
theorem runningSumProp_apply (l : List (vsetProd sumBox.inpVset)) :
    runningSumProp l =
      (List.scanl (· + ·) (0 : ℤ) (l.map fun x ↦ (x PUnit.unit : ℤ))).map fun s _ ↦ s := rfl

/-- Wire projection of `runningSumProp l` onto its output wire `PUnit.unit`. -/
theorem wireProj_runningSumProp (l : List (vsetProd sumBox.inpVset)) :
    wireProj PUnit.unit (runningSumProp l) =
      List.scanl (· + ·) (0 : ℤ) (l.map fun x ↦ (x PUnit.unit : ℤ)) := by
  erw [runningSumProp_apply, wireProj_map_list, List.map_id]

/-- Verification of the running-sum example `[1, 3, 5, 7, 10] ↦ [0, 1, 4, 9, 16, 26]`. -/
theorem runningSum_check :
    wireProj PUnit.unit (runningSumProp (([1, 3, 5, 7, 10] : List ℤ).map fun n _ ↦ n)) =
      ([0, 1, 4, 9, 16, 26] : List ℤ) := by
  refine (wireProj_runningSumProp _).trans ?_; erw [List.map_map]
  change List.scanl (· + ·) (0 : ℤ) [1, 3, 5, 7, 10] = ([0, 1, 4, 9, 16, 26] : List ℤ)
  simp only [List.scanl_cons, List.scanl_nil]; norm_num

end RunningSum

section PlusProp

/-- Addition `1`-historical propagator `pls` of type `fibX`, outputting `1` followed by pairwise
sums along wires `a` and `b`. -/
def plusProp : Propagator fibX where
  toFun l :=
    ((1 : ℕ) :: l.map fun x ↦
      (castPointed ((fibX_inpVset .a).trans natPointed_def) (x .a) : ℕ) +
        (castPointed ((fibX_inpVset .b).trans natPointed_def) (x .b) : ℕ)).map
      fun n w ↦ castPointed ((fibX_outpVset w).trans natPointed_def).symm n
  length_eq l := by rw [List.length_map, List.length_cons, List.length_map]
  dropLast_eq l hl := by
    have hne : (l.map fun x : vsetProd fibX.inpVset ↦
        (castPointed ((fibX_inpVset .a).trans natPointed_def) (x .a) : ℕ) +
          (castPointed ((fibX_inpVset .b).trans natPointed_def) (x .b) : ℕ)) ≠ [] := by
      intro h; have hlen := congrArg List.length h; rw [List.length_map, List.length_nil] at hlen
      omega
    rw [← List.map_dropLast, List.dropLast_cons_of_ne_nil hne, ← List.map_dropLast]

/-- Evaluation formula for `plusProp`. -/
theorem plusProp_apply (l : List (vsetProd fibX.inpVset)) :
    plusProp l = ((1 : ℕ) :: l.map (fun x ↦ (x .a : ℕ) + (x .b : ℕ))).map fun n _ ↦ n :=
  congrArg₂ List.map (by funext n w; erw [castPointed_rfl])
    (congrArg ((1 : ℕ) :: ·)
      (List.map_congr_left fun x _ ↦ by erw [castPointed_rfl, castPointed_rfl]))

/-- Wire projection of `plusProp l` onto the output wire `.c`. -/
theorem wireProj_plusProp (l : List (vsetProd fibX.inpVset)) :
    wireProj .c (plusProp l) = (1 : ℕ) :: l.map fun x ↦ (x .a : ℕ) + (x .b : ℕ) := by
  erw [plusProp_apply, wireProj_map_list, List.map_id]

private lemma natCast_fibXInA (x : vsetProd fibX.inpVset) :
    natCast fibXInA_vset (x fibXInA) = @id ℕ (x .a) := by erw [natCast_def, castPointed_rfl]; rfl

private lemma natCast_fibXInB (x : vsetProd fibX.inpVset) :
    natCast fibXInB_vset (x fibXInB) = @id ℕ (x .b) := by erw [natCast_def, castPointed_rfl]; rfl

private lemma wireNat_plusProp (l : List (vsetProd fibX.inpVset)) :
    wireNat (plusProp l) fibXOutC fibXOutC_vset =
      (1 : ℕ) :: List.zipWith (· + ·)
        (l.map fun x ↦ natCast fibXInA_vset (x fibXInA))
        (l.map fun x ↦ natCast fibXInB_vset (x fibXInB)) := by
  erw [wireNat_def, wireProj_plusProp, List.map_cons, list_zipWith_map]
  congr 1; refine List.map_map.trans (List.map_congr_left fun x _ ↦ ?_)
  rw [natCast_fibXInA, natCast_fibXInB]; erw [Function.comp_apply, natCast_def, castPointed_rfl]
  rfl

/-- Verification of the addition propagator example `[4, 5, 6, 7] ⋈ [1, 1, 3, 7] ↦
[1, 5, 6, 9, 14]`. -/
theorem plusProp_example :
    let la : List ℕ := [4, 5, 6, 7]
    let lb : List ℕ := [1, 1, 3, 7]
    wireProj .c
        (plusProp (List.zipWith (fun a b w ↦ match w with | .a => a | .b => b) la lb)) =
      ([1, 5, 6, 9, 14] : List ℕ) := by
  intro la lb
  refine (wireProj_plusProp _).trans ?_
  change (1 : ℕ) :: List.zipWith (· + ·) la lb = ([1, 5, 6, 9, 14] : List ℕ)
  decide

end PlusProp

section OnePlusSum

/-- Running-total-plus-one `1`-historical propagator `1+Σ := P(φ)(pls)` of type `fibY`. -/
noncomputable def onePlusSumProp : Propagator fibY :=
  propagatorAlgebra.map fibPhi (fun _ ↦ plusProp)

/-- Definitional expansion of `onePlusSumProp`. -/
lemma onePlusSumProp_def :
    onePlusSumProp = propagatorAlgebra.map fibPhi (fun _ ↦ plusProp) := rfl

private lemma fibPhiRep_sOut_c : fibPhiRep.sOut fibYOutC = inSupOut PUnit.unit fibXOutC := by
  erw [fibPhiRep_sOut]; rfl
private lemma fibPhiRep_s_a :
    fibPhiRep.s (demInt (inDemInp PUnit.unit fibXInA)) = supExt fibYInA := by
  erw [fibPhiRep_s_inr_inl_a]; rfl
private lemma fibPhiRep_s_b :
    fibPhiRep.s (demInt (inDemInp PUnit.unit fibXInB)) =
      supInt (inSupOut PUnit.unit fibXOutC) := by
  erw [fibPhiRep_s_inr_inl_b]; rfl

private lemma wireNat_onePlusSumProp_eq_eval (l : List (vsetProd fibY.inpVset)) :
    wireNat (onePlusSumProp l) fibYOutC fibYOutC_vset =
      wireNat (evalPropOf fibPhiRep (Propagator.tensor fun _ : PUnit ↦ plusProp)
          (shuttleIn fibPhiRep
            (cascadeOf fibPhiRep (Propagator.tensor fun _ : PUnit ↦ plusProp) l)))
        (inSupOut PUnit.unit fibXOutC) (by rw [inSupVset_out]; exact fibXOutC_vset) := by
  rw [onePlusSumProp_def, propagatorAlgebra_map, fibPhi_def, propagatorMap_mk,
    propagatorRepMap_def]
  refine (wireNat_propagatorRepMapOf fibPhiRep _ l fibYOutC fibYOutC_vset ?_).trans ?_
  · rw [fibPhiRep_sOut_c, inSupVset_out]; exact fibXOutC_vset
  · exact wireNat_congr _ fibPhiRep_sOut_c _ _

private lemma wireNat_onePlusSumProp_nil :
    wireNat (onePlusSumProp []) fibYOutC fibYOutC_vset = ([1] : List ℕ) := by
  rw [wireNat_onePlusSumProp_eq_eval [],
    wireNat_evalPropOf_tensor fibPhiRep (fun _ : PUnit ↦ plusProp) _ PUnit.unit fibXOutC _
      fibXOutC_vset,
    cascadeOf_nil, HistoricalProp.apply_nil_of_zero, List.map_nil, wireNat_plusProp,
    List.map_nil, List.map_nil, List.zipWith_nil_left]

private lemma wireNat_onePlusSumProp_step (l : List (vsetProd fibY.inpVset)) (hl : 1 ≤ l.length) :
    wireNat (onePlusSumProp l) fibYOutC fibYOutC_vset =
      (1 : ℕ) :: List.zipWith (· + ·) (wireNat l fibYInA fibYInA_vset)
        (wireNat (onePlusSumProp l.dropLast) fibYOutC fibYOutC_vset) := by
  let gφ : Propagator (BlackBox.tensor (fun _ : PUnit ↦ fibX)) :=
    Propagator.tensor fun _ : PUnit ↦ plusProp
  let c := cascadeOf fibPhiRep gφ l
  rw [wireNat_onePlusSumProp_eq_eval l,
    wireNat_evalPropOf_tensor fibPhiRep (fun _ : PUnit ↦ plusProp) _ PUnit.unit fibXOutC _
      fibXOutC_vset,
    wireNat_plusProp]
  congr 1; congr 1
  · rw [wireNat_map_inDemInp fibPhiRep.vsetDelay (shuttleIn fibPhiRep c) PUnit.unit fibXInA
        fibXInA_vset,
      wireNat_shuttleIn fibPhiRep _ _ _ (by rw [fibPhiRep_s_a, supVset_ext]; exact fibYInA_vset),
      wireNat_congr _ fibPhiRep_s_a _ (by rw [supVset_ext]; exact fibYInA_vset),
      wireNat_cascadeOf_inl]
  · have hsupB : supVset (fun _ : PUnit ↦ fibX) fibY fibPhiRep.vsetDelay
        (supInt (inSupOut PUnit.unit fibXOutC)) = natPointed := by
      rw [supVset_int, inSupVset_out]; exact fibXOutC_vset
    rw [wireNat_map_inDemInp fibPhiRep.vsetDelay (shuttleIn fibPhiRep c) PUnit.unit fibXInB
        fibXInB_vset,
      wireNat_shuttleIn fibPhiRep _ _ _ (by rw [fibPhiRep_s_b]; exact hsupB),
      wireNat_congr _ fibPhiRep_s_b _ hsupB,
      wireNat_cascadeOf_inr_pos fibPhiRep gφ hl (inSupOut PUnit.unit fibXOutC) _
        (by rw [inSupVset_out]; exact fibXOutC_vset),
      ← wireNat_onePlusSumProp_eq_eval l.dropLast]

private lemma wireNat_onePlusSumProp (l : List (vsetProd fibY.inpVset)) :
    wireNat (onePlusSumProp l) fibYOutC fibYOutC_vset =
      List.scanl (· + ·) (1 : ℕ) (wireNat l fibYInA fibYInA_vset) := by
  have hstrong : ∀ (n : ℕ) (m : List (vsetProd fibY.inpVset)), m.length = n →
      wireNat (onePlusSumProp m) fibYOutC fibYOutC_vset =
        List.scanl (· + ·) (1 : ℕ) (wireNat m fibYInA fibYInA_vset) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m hm; cases m with
      | nil => rw [wireNat_onePlusSumProp_nil, wireNat_nil, List.scanl_nil]
      | cons hd tl =>
        have hm1 : 1 ≤ (hd :: tl).length := Nat.succ_le_succ (Nat.zero_le _)
        have hdl_len : (hd :: tl).dropLast.length < n := by
          rw [← hm, List.length_dropLast]; omega
        rw [wireNat_onePlusSumProp_step (hd :: tl) hm1, ih _ hdl_len _ rfl, wireNat_dropLast,
          ← list_scanl_dropLast (· + ·) (1 : ℕ) (by rw [wireNat_length]; exact hm1),
          ← nat_scanl_eq_cons_zipWith (1 : ℕ) (wireNat (hd :: tl) fibYInA fibYInA_vset)]
  exact hstrong l.length l rfl

/-- Specification of `"1+Σ" = P(φ)(pls)` (Section 3.4, `main.tex:1899`): for any input stream `l`
and `k ≤ l.length`, entry `k` (0-indexed) of `wireProj .c (onePlusSumProp l)` equals
`1 + ∑ i : Fin k, l[i] .a`. -/
theorem onePlusSumProp_spec (l : List (vsetProd fibY.inpVset)) {k : ℕ} (hk : k ≤ l.length) :
    ((wireProj (FibYOutp.c : fibY.outp) (onePlusSumProp l))[k]'(by
        erw [wireProj_length, HistoricalProp.apply_length]; omega) : ℕ) =
      (1 : ℕ) + ∑ i : Fin k, @id ℕ ((l[i.1]'(lt_of_lt_of_le i.2 hk)) .a) := by
  have h := wireNat_getElem_eq (onePlusSumProp l) fibYOutC fibYOutC_vset
    (wireNat_onePlusSumProp l) k (by rw [HistoricalProp.apply_length]; omega)
    (by rw [List.length_scanl, wireNat_length]; exact Nat.lt_succ_of_le hk)
  refine (castPointed_rfl _).symm.trans (h.trans ?_)
  rw [list_scanl_add_getElem (1 : ℕ) _ (by rw [wireNat_length]; exact hk)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [wireNat_get]; exact castPointed_rfl _

/-- `Finset.range` variant of `onePlusSumProp_spec`. -/
theorem onePlusSumProp_spec_range (l : List (vsetProd fibY.inpVset)) {k : ℕ} (hk : k ≤ l.length) :
    ((wireProj (FibYOutp.c : fibY.outp) (onePlusSumProp l))[k]'(by
        erw [wireProj_length, HistoricalProp.apply_length]; omega) : ℕ) =
      (1 : ℕ) + ∑ i ∈ Finset.range k,
        if hi : i < l.length then @id ℕ ((l[i]'hi) .a) else 0 := by
  refine (onePlusSumProp_spec l hk).trans ?_
  congr 1; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> first | rfl | exact absurd (lt_of_lt_of_le i.2 hk) ‹_›

/-- `List.sum` prefix variant of `onePlusSumProp_spec`. -/
theorem onePlusSumProp_spec_take_sum (l : List (vsetProd fibY.inpVset)) {k : ℕ}
    (hk : k ≤ l.length) :
    ((wireProj (FibYOutp.c : fibY.outp) (onePlusSumProp l))[k]'(by
        erw [wireProj_length, HistoricalProp.apply_length]; omega) : ℕ) =
      (1 : ℕ) + ((l.take k).map fun x ↦ @id ℕ (x .a)).sum := by
  refine (onePlusSumProp_spec l hk).trans ?_; congr 1
  have htake : ((l.take k).map fun x ↦ @id ℕ (x .a)) =
      List.ofFn fun i : Fin k ↦ @id ℕ ((l[i.1]'(lt_of_lt_of_le i.2 hk)) .a) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_take, Nat.min_eq_left hk, List.length_ofFn]
    · intro i hi₁ hi₂; rw [List.getElem_map, List.getElem_take, List.getElem_ofFn]
  rw [htake, List.sum_ofFn]

private lemma natCast_fibYInA (x : vsetProd fibY.inpVset) :
    natCast fibYInA_vset (x fibYInA) = @id ℕ (x .a) := by erw [natCast_def, castPointed_rfl]; rfl

private lemma wireProj_fibY_of_wireNat (l : List (vsetProd fibY.inpVset)) (u : List ℕ)
    (h : wireNat (onePlusSumProp l) fibYOutC fibYOutC_vset = u) :
    wireProj (FibYOutp.c : fibY.outp) (onePlusSumProp l) = u :=
  (wireProj_nat_of_wireNat _ fibYOutC fibYOutC_vset _ h).trans
    ((List.map_congr_left fun n _ ↦ castPointed_rfl n).trans (List.map_id _))

/-- Empty-input row of the `"1+Σ"` calculation table (`main.tex:1909`). -/
theorem onePlusSumProp_nil :
    wireProj (FibYOutp.c : fibY.outp) (onePlusSumProp ([] : List (vsetProd fibY.inpVset))) =
      ([1] : List ℕ) :=
  wireProj_fibY_of_wireNat _ _ wireNat_onePlusSumProp_nil

/-- Singleton-input row `[a] ↦ [1, 1 + a]` of the `"1+Σ"` calculation table (`main.tex:1910`). -/
theorem onePlusSumProp_singleton (x : vsetProd fibY.inpVset) :
    wireProj (FibYOutp.c : fibY.outp) (onePlusSumProp [x]) = ([1, 1 + @id ℕ (x .a)] : List ℕ) :=
  wireProj_fibY_of_wireNat _ _ <| by
    rw [wireNat_onePlusSumProp [x], wireNat_def, wireProj_def, List.map_singleton,
      List.map_singleton, List.scanl_cons, List.scanl_nil, natCast_fibYInA]

/-- Two-element row `[a, b] ↦ [1, 1 + a, 1 + a + b]` of the `"1+Σ"` table (`main.tex:1911`). -/
theorem onePlusSumProp_pair (x₁ x₂ : vsetProd fibY.inpVset) :
    wireProj (FibYOutp.c : fibY.outp) (onePlusSumProp [x₁, x₂]) =
      ([1, 1 + @id ℕ (x₁ .a), 1 + @id ℕ (x₁ .a) + @id ℕ (x₂ .a)] : List ℕ) :=
  wireProj_fibY_of_wireNat _ _ <| by
    rw [wireNat_onePlusSumProp [x₁, x₂], wireNat_def, wireProj_def, List.map_cons,
      List.map_singleton, List.map_cons, List.map_singleton, List.scanl_cons, List.scanl_cons,
      List.scanl_nil, natCast_fibYInA, natCast_fibYInA]

end OnePlusSum

section FibonacciProp

/-- Fibonacci `1`-historical propagator `Fib := P(ψ)(1+Σ)` of type `fibZ`. -/
noncomputable def fibProp : Propagator fibZ :=
  propagatorAlgebra.map fibPsi (fun _ ↦ onePlusSumProp)

/-- Definitional expansion of `fibProp`. -/
lemma fibProp_def : fibProp = propagatorAlgebra.map fibPsi (fun _ ↦ onePlusSumProp) := rfl

private lemma fibPsi_sup_c_eq :
    supVset (fun _ : PUnit ↦ fibY) fibZ fibPsiRep.vsetDelay
        (supInt (inSupOut PUnit.unit fibYOutC)) = natPointed := by
  rw [supVset_int, inSupVset_out]; exact fibYOutC_vset
private lemma fibPsi_sup_d_eq :
    supVset (fun _ : PUnit ↦ fibY) fibZ fibPsiRep.vsetDelay (supInt (inSupDel fibPsiD)) =
      natPointed := by rw [supVset_int, inSupVset_del]; exact fibPsiD_vset
private lemma fibPsi_inSup_d_eq :
    inSupVset (fun _ : PUnit ↦ fibY) fibPsiRep.vsetDelay (inSupDel fibPsiD) = natPointed := by
  rw [inSupVset_del]; exact fibPsiD_vset
private lemma fibPsi_inDem_d_eq :
    inDemVset (fun _ : PUnit ↦ fibY) fibPsiRep.vsetDelay (inDemDel fibPsiD) = natPointed := by
  rw [inDemVset_del]; exact fibPsiD_vset
private lemma fibPsiRep_sOut_c : fibPsiRep.sOut fibZOutC = inSupDel fibPsiD := by
  erw [fibPsiRep_sOut]; rfl
private lemma fibPsiRep_s_a :
    fibPsiRep.s (demInt (inDemInp PUnit.unit fibYInA)) = supInt (inSupDel fibPsiD) := by
  erw [fibPsiRep_s_inr_inl]; rfl
private lemma fibPsiRep_s_d :
    fibPsiRep.s (demInt (inDemDel fibPsiD)) = supInt (inSupOut PUnit.unit fibYOutC) := by
  erw [fibPsiRep_s_inr_inr]; rfl

private lemma wireNat_fibProp_eq_cons (l : List (vsetProd fibZ.inpVset)) :
    wireNat (fibProp l) fibZOutC fibZOutC_vset =
      (1 : ℕ) ::
        wireNat (cascadeOf fibPsiRep (Propagator.tensor fun _ : PUnit ↦ onePlusSumProp) l)
          (supInt (inSupOut PUnit.unit fibYOutC)) fibPsi_sup_c_eq := by
  rw [fibProp_def, propagatorAlgebra_map, fibPsi_def, propagatorMap_mk, propagatorRepMap_def,
    wireNat_propagatorRepMapOf fibPsiRep _ l fibZOutC fibZOutC_vset
      (by rw [fibPsiRep_sOut_c]; exact fibPsi_inSup_d_eq),
    wireNat_congr _ fibPsiRep_sOut_c _ fibPsi_inSup_d_eq,
    wireNat_evalPropOf_inr fibPsiRep _ _ fibPsiD _ fibPsi_inDem_d_eq,
    wireNat_shuttleIn fibPsiRep _ (inDemDel fibPsiD) _
      (by rw [fibPsiRep_s_d]; exact fibPsi_sup_c_eq),
    wireNat_congr _ fibPsiRep_s_d _ fibPsi_sup_c_eq]

private lemma wireNat_fibPsi_delay (m : List (vsetProd fibZ.inpVset)) :
    wireNat (cascadeOf fibPsiRep (Propagator.tensor fun _ : PUnit ↦ onePlusSumProp) m)
        (supInt (inSupDel fibPsiD)) fibPsi_sup_d_eq =
      match m with
      | [] => []
      | _ :: _ => wireNat (fibProp m.dropLast) fibZOutC fibZOutC_vset := by
  cases m with
  | nil => rw [cascadeOf_nil, wireNat_nil]
  | cons hd tl =>
    have hm : 1 ≤ (hd :: tl).length := Nat.succ_le_succ (Nat.zero_le _)
    rw [wireNat_cascadeOf_inr_pos fibPsiRep _ hm (inSupDel fibPsiD) _ fibPsi_inSup_d_eq,
      wireNat_evalPropOf_inr fibPsiRep _ _ fibPsiD _ fibPsi_inDem_d_eq,
      wireNat_shuttleIn fibPsiRep _ (inDemDel fibPsiD) _
        (by rw [fibPsiRep_s_d]; exact fibPsi_sup_c_eq),
      wireNat_congr _ fibPsiRep_s_d _ fibPsi_sup_c_eq,
      ← wireNat_fibProp_eq_cons (hd :: tl).dropLast]

private lemma wireNat_fibProp (l : List (vsetProd fibZ.inpVset)) :
    wireNat (fibProp l) fibZOutC fibZOutC_vset =
      List.ofFn (fun k : Fin (l.length + 1) ↦ Nat.fib (k.1 + 1)) := by
  have hstrong : ∀ (n : ℕ) (m : List (vsetProd fibZ.inpVset)), m.length = n →
      wireNat (fibProp m) fibZOutC fibZOutC_vset =
        List.ofFn (fun k : Fin (m.length + 1) ↦ Nat.fib (k.1 + 1)) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m hm; rw [wireNat_fibProp_eq_cons m]
      cases m with
      | nil => rw [cascadeOf_nil, wireNat_nil]; decide
      | cons hd tl =>
        have hm1 : 1 ≤ (hd :: tl).length := Nat.succ_le_succ (Nat.zero_le _)
        rw [wireNat_cascadeOf_inr_pos fibPsiRep _ hm1 (inSupOut PUnit.unit fibYOutC) _
            (by rw [inSupVset_out]; exact fibYOutC_vset),
          wireNat_evalPropOf_tensor fibPsiRep (fun _ : PUnit ↦ onePlusSumProp) _ PUnit.unit
            fibYOutC _ fibYOutC_vset,
          wireNat_onePlusSumProp _,
          wireNat_cast_inDemInp (Y := fun _ ↦ fibY) fibPsiRep.vsetDelay _ PUnit.unit fibYInA
            fibYInA_vset,
          wireNat_shuttleIn fibPsiRep _ _ _ (by rw [fibPsiRep_s_a]; exact fibPsi_sup_d_eq),
          wireNat_congr _ fibPsiRep_s_a _ fibPsi_sup_d_eq]
        cases tl with
        | nil =>
          rw [List.dropLast_singleton, wireNat_fibPsi_delay, List.length_singleton,
            List.scanl_nil]; decide
        | cons hd₂ tl₂ =>
          have hdl2_len : ((hd :: hd₂ :: tl₂).dropLast.dropLast).length < n := by
            simp only [List.length_dropLast]; rw [← hm]; simp only [List.length_cons]; omega
          have hih := ih _ hdl2_len _ rfl
          rw [List.dropLast_cons_cons, wireNat_fibPsi_delay]; dsimp only
          rw [List.dropLast_cons_cons] at hih; rw [hih]
          apply List.ext_getElem
          · simp only [List.length_cons, List.length_scanl, List.length_ofFn, List.length_dropLast]
            omega
          · intro k hk₁ hk₂; cases k with
            | zero => simp [Nat.fib_one]
            | succ k' =>
              have hk' : k' ≤ (hd :: (hd₂ :: tl₂).dropLast).dropLast.length + 1 := by
                simp only [List.length_ofFn, List.length_cons, List.length_dropLast] at hk₂ ⊢
                omega
              simp only [List.getElem_cons_succ, List.getElem_ofFn]
              rw [list_scanl_add_getElem (1 : ℕ) _ (by simpa [List.length_ofFn] using hk')]
              have hsum : (∑ i : Fin k',
                  (List.ofFn (fun j : Fin ((hd :: (hd₂ :: tl₂).dropLast).dropLast.length + 1) ↦
                    Nat.fib (j.1 + 1)))[i.1]'(by
                      rw [List.length_ofFn]; exact lt_of_lt_of_le i.2 hk')) =
                  ∑ i ∈ Finset.range k', Nat.fib (i + 1) := by
                rw [← Fin.sum_univ_eq_sum_range]
                exact Finset.sum_congr rfl fun i _ ↦ by rw [List.getElem_ofFn]
              rw [hsum, Nat.add_comm 1, ← Nat.add_zero (∑ i ∈ Finset.range k', _), ← Nat.fib_zero,
                ← Finset.sum_range_succ' Nat.fib k', ← Nat.fib_succ_eq_succ_sum (k' + 1)]
  exact hstrong l.length l rfl

/-- Specification of `"Fib" = P(ψ)(1+Σ)`: for every input list `l` and `k < l.length + 1`,
entry `k` (0-indexed) of `wireProj .c (fibProp l)` equals `Nat.fib (k + 1)`. -/
theorem fibProp_spec (l : List (vsetProd fibZ.inpVset)) {k : ℕ} (hk : k < l.length + 1) :
    ((wireProj (FibZOutp.c : fibZ.outp) (fibProp l))[k]'(by
        erw [wireProj_length, HistoricalProp.apply_length]; exact hk) : ℕ) = Nat.fib (k + 1) := by
  have h := wireNat_getElem_eq (fibProp l) fibZOutC fibZOutC_vset (wireNat_fibProp l) k
    (by rw [HistoricalProp.apply_length]; exact hk) (by rw [List.length_ofFn]; exact hk)
  refine (castPointed_rfl _).symm.trans (h.trans ?_); rw [List.getElem_ofFn]

private lemma fibProp_rep_eq_of_eq (n : ℕ) (u : List ℕ)
    (h : List.ofFn (fun k : Fin (n + 1) ↦ Nat.fib (k.1 + 1)) = u) :
    wireProj (FibZOutp.c : fibZ.outp)
        (fibProp (List.replicate n (fun x : fibZ.inp ↦ PEmpty.elim x))) = u := by
  have hw : wireNat (fibProp (List.replicate n (fun x : fibZ.inp ↦ PEmpty.elim x)))
      fibZOutC fibZOutC_vset = u := by rw [wireNat_fibProp, List.length_replicate]; exact h
  exact (wireProj_nat_of_wireNat _ fibZOutC fibZOutC_vset _ hw).trans
    ((List.map_congr_left fun m _ ↦ castPointed_rfl m).trans (List.map_id _))

/-- Row `t = 0` of the `"Fib"` calculation table (`main.tex:1934`). -/
theorem fibProp_table_0 :
    wireProj (FibZOutp.c : fibZ.outp) (fibProp ([] : List (vsetProd fibZ.inpVset))) =
      ([1] : List ℕ) := fibProp_rep_eq_of_eq 0 _ (by decide)
/-- Row `t = 1` of the `"Fib"` calculation table (`main.tex:1935`). -/
theorem fibProp_table_1 :
    wireProj (FibZOutp.c : fibZ.outp)
        (fibProp (List.replicate 1 (fun x : fibZ.inp ↦ PEmpty.elim x))) = ([1, 1] : List ℕ) :=
  fibProp_rep_eq_of_eq 1 _ (by decide)
/-- Row `t = 2` of the `"Fib"` calculation table (`main.tex:1936`). -/
theorem fibProp_table_2 :
    wireProj (FibZOutp.c : fibZ.outp)
        (fibProp (List.replicate 2 (fun x : fibZ.inp ↦ PEmpty.elim x))) = ([1, 1, 2] : List ℕ) :=
  fibProp_rep_eq_of_eq 2 _ (by decide)
/-- Row `t = 3` of the `"Fib"` calculation table (`main.tex:1937`). -/
theorem fibProp_table_3 :
    wireProj (FibZOutp.c : fibZ.outp)
        (fibProp (List.replicate 3 (fun x : fibZ.inp ↦ PEmpty.elim x))) =
      ([1, 1, 2, 3] : List ℕ) := fibProp_rep_eq_of_eq 3 _ (by decide)
/-- Row `t = 4` of the `"Fib"` calculation table (`main.tex:1938`). -/
theorem fibProp_table_4 :
    wireProj (FibZOutp.c : fibZ.outp)
        (fibProp (List.replicate 4 (fun x : fibZ.inp ↦ PEmpty.elim x))) =
      ([1, 1, 2, 3, 5] : List ℕ) := fibProp_rep_eq_of_eq 4 _ (by decide)

/-- Lucas's partial-sum identity (Section 3.4, `main.tex:1943`): in 1-based Fibonacci indexing
`"Fib"(k) = Nat.fib k`, for every `t ≥ 2`, `Nat.fib t = 1 + ∑ i ∈ Finset.Ico 1 (t - 1), Nat.fib i`.
-/
theorem lucas_fib_identity (t : ℕ) (ht : 2 ≤ t) :
    Nat.fib t = 1 + ∑ i ∈ Finset.Ico 1 (t - 1), Nat.fib i := by
  have h1 : 1 ≤ t - 1 := by omega
  have hsucc := Nat.fib_succ_eq_succ_sum (t - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t), Finset.sum_range_eq_add_Ico Nat.fib h1,
    Nat.fib_zero, zero_add, Nat.add_comm] at hsucc
  exact hsucc

/-- Operadic composition verification (`main.tex:1965–2077`): applying the propagator algebra to
the composite wiring diagram `fibOmega = fibPsi ∘ fibPhi` and `plusProp` recovers `fibProp`. -/
theorem fib_comp_check :
    propagatorAlgebra.map fibOmega (fun _ ↦ plusProp) = fibProp := by
  rw [propagatorAlgebra_map, fibOmega_def, comp₁_def, propagatorMap_reindex, propagatorMap_comp,
    fibProp_def, propagatorAlgebra_map]; congr 1

end FibonacciProp

section ErratumAndNonVacuity

/-- Concrete counterexample (`t = 4`) to the displayed partial-sum formula at `main.tex:1942`:
for `l` of length `4`, the final (4th, 0-based) entry of `wireProj .c (fibProp l)` is `5`,
whereas `1 + ∑ i ∈ Finset.Ico 1 (4 - 1), Nat.fib i = 3`. -/
theorem fib_line_1942_counterexample :
    let l : List (vsetProd fibZ.inpVset) := List.replicate 4 (fun x : fibZ.inp ↦ PEmpty.elim x)
    ((wireProj (FibZOutp.c : fibZ.outp) (fibProp l))[4]'(by
        erw [wireProj_length, HistoricalProp.apply_length, List.length_replicate]; decide) : ℕ) =
        (5 : ℕ) ∧ (1 + ∑ i ∈ Finset.Ico 1 (4 - 1), Nat.fib i) = 3 ∧
      ((wireProj (FibZOutp.c : fibZ.outp) (fibProp l))[4]'(by
          erw [wireProj_length, HistoricalProp.apply_length, List.length_replicate]; decide) :
          ℕ) ≠ (1 : ℕ) + ∑ i ∈ Finset.Ico 1 (4 - 1), Nat.fib i := by
  intro l
  have hspec := fibProp_spec l (k := 4) (by rw [List.length_replicate]; exact Nat.lt_succ_self 4)
  have hdec : Nat.fib (4 + 1) = (5 : ℕ) := by decide
  have hval : ((wireProj (FibZOutp.c : fibZ.outp) (fibProp l))[4]'(by
      erw [wireProj_length, HistoricalProp.apply_length, List.length_replicate]; decide) : ℕ) =
      (5 : ℕ) := hspec.trans hdec
  have hsum : (1 + ∑ i ∈ Finset.Ico 1 (4 - 1), Nat.fib i) = 3 := by decide
  exact ⟨hval, hsum, fun hne ↦
    absurd (hval.symm.trans (hne.trans hsum)) (by decide : (5 : ℕ) ≠ 3)⟩

/-- General counterexample (`t ≥ 2`) to the displayed partial-sum formula at `main.tex:1942`:
for any input list `l` of length `t ≥ 2`, the final (`t`-th, 0-based) output entry equals
`Nat.fib (t + 1)`, whereas `1 + ∑ i ∈ Finset.Ico 1 (t - 1), Nat.fib i = Nat.fib t` (which is
strictly smaller than `Nat.fib (t + 1)`). -/
theorem fib_line_1942_counterexample_general (t : ℕ) (ht : 2 ≤ t)
    (l : List (vsetProd fibZ.inpVset)) (hl : l.length = t) :
    ((wireProj (FibZOutp.c : fibZ.outp) (fibProp l))[t]'(by
        erw [wireProj_length, HistoricalProp.apply_length, hl]; exact Nat.lt_succ_self t) : ℕ) =
        Nat.fib (t + 1) ∧ (1 + ∑ i ∈ Finset.Ico 1 (t - 1), Nat.fib i) = Nat.fib t ∧
      ((wireProj (FibZOutp.c : fibZ.outp) (fibProp l))[t]'(by
          erw [wireProj_length, HistoricalProp.apply_length, hl]; exact Nat.lt_succ_self t) :
          ℕ) ≠ (1 : ℕ) + ∑ i ∈ Finset.Ico 1 (t - 1), Nat.fib i := by
  have hspec := fibProp_spec l (k := t) (by omega)
  have hluc := (lucas_fib_identity t ht).symm
  exact ⟨hspec, hluc, fun hne ↦
    (Nat.fib_lt_fib_succ ht).ne (hluc.symm.trans (hne.symm.trans hspec))⟩

/-- Sharp repair of the `main.tex:1942` display: for any `l : List (vsetProd fibZ.inpVset)` with
`1 ≤ l.length`, the final (`l.length`-th, 0-based) output entry of `fibProp l` equals
`1 + ∑ i ∈ Finset.Ico 1 l.length, Nat.fib i`. -/
theorem fib_line_1942_repaired (l : List (vsetProd fibZ.inpVset)) (hl : 1 ≤ l.length) :
    ((wireProj (FibZOutp.c : fibZ.outp) (fibProp l))[l.length]'(by
        erw [wireProj_length, HistoricalProp.apply_length]; exact Nat.lt_succ_self _) : ℕ) =
      (1 : ℕ) + ∑ i ∈ Finset.Ico 1 l.length, Nat.fib i := by
  have hspec := fibProp_spec l (k := l.length) (Nat.lt_succ_self l.length)
  have hluc := lucas_fib_identity (l.length + 1) (Nat.succ_le_succ hl)
  simp only [Nat.add_sub_cancel] at hluc; exact hspec.trans hluc

/-- Joint intended-domain non-vacuity check exhibiting genuine non-degenerate black boxes, wiring
diagrams (including delay nodes and composition), and non-constant propagators from Sections 2–3. -/
theorem intended_domain_nonvacuous :
    Nonempty fibX.inp ∧ Nonempty fibX.outp ∧ Nonempty fibY.inp ∧ Nonempty fibY.outp ∧
      Nonempty fibZ.outp ∧ Nonempty sumBox.inp ∧ Nonempty cookieY.inp ∧
      Nonempty cookieY.outp ∧ Nonempty fibPsiRep.Delay ∧
      (∃ (d₁ : WiringDiagram₁ fibX fibY) (d₂ : WiringDiagram₁ fibY fibZ)
          (d₃ : WiringDiagram₁ fibX fibZ) (dC : WiringDiagram cookieFamily cookieY)
          (pPlus : Propagator fibX) (pSum : Propagator sumBox)
          (pOnePlus : Propagator fibY) (pFib : Propagator fibZ),
        d₁ = fibPhi ∧ d₂ = fibPsi ∧ d₃ = fibOmega ∧ dC = cookieDiagram ∧
        pPlus = plusProp ∧ pSum = runningSumProp ∧ pOnePlus = onePlusSumProp ∧
        pFib = fibProp ∧ (pOnePlus [fun _ ↦ (3 : ℕ)] ≠ pOnePlus [fun _ ↦ (4 : ℕ)]) ∧
        (wireProj (FibZOutp.c : fibZ.outp)
            (pFib (List.replicate 4 (fun x : fibZ.inp ↦ PEmpty.elim x))) =
          ([1, 1, 2, 3, 5] : List ℕ)) ∧
        (d₃ = WiringDiagram.mk fibOmegaRep) ∧
        (propagatorAlgebra.map d₃ (fun _ ↦ pPlus) = pFib)) := by
  refine ⟨⟨FibXInp.a⟩, ⟨FibXOutp.c⟩, ⟨FibYInp.a⟩, ⟨FibYOutp.c⟩, ⟨FibZOutp.c⟩,
    ⟨PUnit.unit⟩, ⟨CookieYInp.eggs⟩, ⟨CookieYOutp.cookieBatter⟩, ?_, ?_⟩
  · rw [fibPsiRep_delay]; exact ⟨PUnit.unit⟩
  · refine ⟨fibPhi, fibPsi, fibOmega, cookieDiagram, plusProp, runningSumProp, onePlusSumProp,
      fibProp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, fibProp_table_4, fibOmega_eq_mk,
      fib_comp_check⟩
    intro hEq; have hW := congrArg (wireProj (FibYOutp.c : fibY.outp)) hEq
    erw [onePlusSumProp_singleton, onePlusSumProp_singleton] at hW
    exact (by decide : ([1, 4] : List ℕ) ≠ ([1, 5] : List ℕ)) hW

end ErratumAndNonVacuity

end Papers.arxiv_1307_6894
