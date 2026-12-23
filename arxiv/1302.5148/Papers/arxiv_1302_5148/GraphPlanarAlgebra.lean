module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, "An obstruction to
   subfactor principal graphs from the graph planar algebra embedding theorem", arXiv:1302.5148
   (v2), https://arxiv.org/abs/1302.5148. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Algebra.TemperleyLieb.JonesWenzl

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import PaperLib.Algebra.TemperleyLieb.Basic
import TauCeti.Algebra.TemperleyLieb.PathModel

/-!
# The 4-Box Graph Planar Algebra and Temperley-Lieb Representation

This module formalizes the 4-box space `GPA(Γ)_{4,+}` of Jones' graph planar algebra for a
locally finite graph `G : SimpleGraph V` equipped with a positive Perron-Frobenius eigenvector
`dim : V → ℝ` of eigenvalue `δ`.

## Main definitions

* `Path4 G a b`: length-4 paths from `a` to `b` in `G`.
* `Loop8 G`: cyclic 8-loops in `G`, with `Loop8.ofPath4`, `Loop8.rot` (2-click rotation), and
  `Loop8.replaceAt`.
* `GPA4 G`: 4-boxes `Loop8 G → ℂ` in the rectangular/matrix-algebra basis, with `toMatrix`,
  the circular/spherical basis `toCirc`, and the unweighted lopsided basis `toLopsided`.
* `IsRotationalEigenvector`, `IsLowestWeightAt`, `IsLowestWeight`: rotational eigenvector and
  lowest-weight conditions in `GPA(Γ)_{4,+}`.
* `tl4Gen`, `tl4Hom`, `jw4Matrix`: the Temperley-Lieb generators `e₀, e₁, e₂`, the canonical
  homomorphism `TauCeti.TemperleyLieb ℂ (δ : ℂ) 4 →ₐ[ℂ] Matrix (Path4 G a b) (Path4 G a b) ℂ`
  built by restricting `TauCeti.TemperleyLieb.pathRep` to the induced 4-ball around `a`, and the
  4-strand Jones-Wenzl projection `jw4Matrix`.

## Main results

* `toLopsided_rot`, `toLopsided_cap`: unweighted rotation and cap equations in the lopsided basis.
* `rect_cap`: the rectangular cap equation with exponent `κ = 1` at basepoint/midpoint (`0, 4`)
  and `κ = 1/2` elsewhere.
* `jonesWenzl_four_eq`: explicit 14-term closed expansion of `TauCeti.TemperleyLieb.jonesWenzl δ 4`.
-/

public section

namespace Papers.arxiv_1302_5148

open scoped BigOperators
open TauCeti.TemperleyLieb

section GraphObjects

variable {V : Type*}

/-- A path of length 4 from `a` to `b` in a simple graph `G`. -/
@[ext]
structure Path4 (G : SimpleGraph V) (a b : V) where
  /-- First intermediate vertex. -/
  v₁ : V
  /-- Second intermediate vertex. -/
  v₂ : V
  /-- Third intermediate vertex. -/
  v₃ : V
  /-- Edge `a ~ v₁`. -/
  adj₀₁ : G.Adj a v₁
  /-- Edge `v₁ ~ v₂`. -/
  adj₁₂ : G.Adj v₁ v₂
  /-- Edge `v₂ ~ v₃`. -/
  adj₂₃ : G.Adj v₂ v₃
  /-- Edge `v₃ ~ b`. -/
  adj₃₄ : G.Adj v₃ b

instance Path4.instDecidableEq [DecidableEq V] {G : SimpleGraph V} {a b : V} :
    DecidableEq (Path4 G a b) := fun p q ↦
  if h1 : p.v₁ = q.v₁ then
    if h2 : p.v₂ = q.v₂ then
      if h3 : p.v₃ = q.v₃ then
        isTrue (Path4.ext h1 h2 h3)
      else isFalse fun h ↦ h3 (congrArg Path4.v₃ h)
    else isFalse fun h ↦ h2 (congrArg Path4.v₂ h)
  else isFalse fun h ↦ h1 (congrArg Path4.v₁ h)

/-- Equivalence identifying `Path4 G a b` with a subtype of iterated neighbors, used to construct
a `Fintype` instance for locally finite graphs. -/
def Path4.equivSigma (G : SimpleGraph V) (a b : V) :
    Path4 G a b ≃
      { t : (u₁ : G.neighborSet a) × (u₂ : G.neighborSet u₁.1) × G.neighborSet u₂.1 //
        G.Adj t.snd.snd.val b } where
  toFun p := ⟨⟨⟨p.v₁, p.adj₀₁⟩, ⟨p.v₂, p.adj₁₂⟩, ⟨p.v₃, p.adj₂₃⟩⟩, p.adj₃₄⟩
  invFun t := ⟨t.val.fst.val, t.val.snd.fst.val, t.val.snd.snd.val, t.val.fst.property,
    t.val.snd.fst.property, t.val.snd.snd.property, t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance Path4.instFintype {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {a b : V} : Fintype (Path4 G a b) := by
  classical
  exact Fintype.ofEquiv _ (Path4.equivSigma G a b).symm

/-- A cyclic loop of length 8 in `G`, indexed by `Fin 8`. Position `0` is the basepoint and
position `4` is the midpoint. -/
@[ext]
structure Loop8 (G : SimpleGraph V) where
  /-- The 8 vertices around the loop. -/
  v : Fin 8 → V
  /-- Consecutive vertices (mod 8) are adjacent. -/
  adj : ∀ i : Fin 8, G.Adj (v i) (v (i + 1))

/-- The 8-loop associated to a pair `(p, q)` of length-4 paths from `a` to `b`
(reading `p` along the top from `a` to `b`, and `q` back along the bottom from `b` to `a`). -/
def Loop8.ofPath4 {G : SimpleGraph V} {a b : V} (p q : Path4 G a b) : Loop8 G where
  v
    | 0 => a
    | 1 => p.v₁
    | 2 => p.v₂
    | 3 => p.v₃
    | 4 => b
    | 5 => q.v₃
    | 6 => q.v₂
    | 7 => q.v₁
  adj i := by
    fin_cases i
    · exact p.adj₀₁
    · exact p.adj₁₂
    · exact p.adj₂₃
    · exact p.adj₃₄
    · exact q.adj₃₄.symm
    · exact q.adj₂₃.symm
    · exact q.adj₁₂.symm
    · exact q.adj₀₁.symm

/-- 2-click cyclic rotation of an 8-loop (corresponding to a 90-degree rotation of a 4-box). -/
def Loop8.rot {G : SimpleGraph V} (L : Loop8 G) : Loop8 G where
  v i := L.v (i + 2)
  adj i := by
    simpa [add_assoc, add_comm (2 : Fin 8) 1] using L.adj (i + 2)

@[simp]
lemma Loop8.rot_v {G : SimpleGraph V} (L : Loop8 G) (i : Fin 8) :
    L.rot.v i = L.v (i + 2) := by rfl

@[simp]
lemma Loop8.ofPath4_v_0 {G : SimpleGraph V} {a b : V} (p q : Path4 G a b) :
    (Loop8.ofPath4 p q).v 0 = a := by rfl
@[simp]
lemma Loop8.ofPath4_v_1 {G : SimpleGraph V} {a b : V} (p q : Path4 G a b) :
    (Loop8.ofPath4 p q).v 1 = p.v₁ := by rfl
@[simp]
lemma Loop8.ofPath4_v_2 {G : SimpleGraph V} {a b : V} (p q : Path4 G a b) :
    (Loop8.ofPath4 p q).v 2 = p.v₂ := by rfl
@[simp]
lemma Loop8.ofPath4_v_3 {G : SimpleGraph V} {a b : V} (p q : Path4 G a b) :
    (Loop8.ofPath4 p q).v 3 = p.v₃ := by rfl
@[simp]
lemma Loop8.ofPath4_v_4 {G : SimpleGraph V} {a b : V} (p q : Path4 G a b) :
    (Loop8.ofPath4 p q).v 4 = b := by rfl
@[simp]
lemma Loop8.ofPath4_v_5 {G : SimpleGraph V} {a b : V} (p q : Path4 G a b) :
    (Loop8.ofPath4 p q).v 5 = q.v₃ := by rfl
@[simp]
lemma Loop8.ofPath4_v_6 {G : SimpleGraph V} {a b : V} (p q : Path4 G a b) :
    (Loop8.ofPath4 p q).v 6 = q.v₂ := by rfl
@[simp]
lemma Loop8.ofPath4_v_7 {G : SimpleGraph V} {a b : V} (p q : Path4 G a b) :
    (Loop8.ofPath4 p q).v 7 = q.v₁ := by rfl

/-- Replace vertex `i` of an 8-loop `L` with `β`, given adjacency to `L.v (i - 1)` and
`L.v (i + 1)`. -/
def Loop8.replaceAt {G : SimpleGraph V} (L : Loop8 G) (i : Fin 8) (β : V)
    (hprev : G.Adj (L.v (i - 1)) β) (hnext : G.Adj β (L.v (i + 1))) : Loop8 G where
  v j := if j = i then β else L.v j
  adj j := by
    by_cases hj : j = i
    · subst hj
      have hne : j + 1 ≠ j := by fin_cases j <;> decide
      simpa [hne] using hnext
    · by_cases hj1 : j + 1 = i
      · have hjeq : j = i - 1 := by
          rw [← hj1, add_sub_cancel_right]
        subst hjeq
        have hne : i - 1 ≠ i := by fin_cases i <;> decide
        simpa [hne, hj1] using hprev
      · simpa [hj, hj1] using L.adj j

@[simp]
lemma Loop8.replaceAt_v_self {G : SimpleGraph V} (L : Loop8 G) (i : Fin 8)
    (β : V) (hprev : G.Adj (L.v (i - 1)) β) (hnext : G.Adj β (L.v (i + 1))) :
    (L.replaceAt i β hprev hnext).v i = β := by
  simp [Loop8.replaceAt]

@[simp]
lemma Loop8.replaceAt_v_ne {G : SimpleGraph V} (L : Loop8 G) (i j : Fin 8)
    (hji : j ≠ i) (β : V) (hprev : G.Adj (L.v (i - 1)) β) (hnext : G.Adj β (L.v (i + 1))) :
    (L.replaceAt i β hprev hnext).v j = L.v j := by
  simp [Loop8.replaceAt, hji]

/-- A positive `δ`-eigenvector on a locally finite graph `G` (the Perron-Frobenius dimension
function of a principal graph). -/
structure PositiveEigenvector (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] (δ : ℝ) where
  /-- Dimension `dim(v)` of each vertex `v`. -/
  dim : V → ℝ
  /-- Every vertex has strictly positive dimension. -/
  pos : ∀ v, 0 < dim v
  /-- Eigenvector equation `∑_{u ~ v} dim(u) = δ * dim(v)`. -/
  eigen : ∀ v, ∑ u : G.neighborSet v, dim u.val = δ * dim v

/-- A 4-box in the graph planar algebra `GPA(G)_{4,+}`, given in the rectangular/matrix-algebra
basis where `S (Loop8.ofPath4 p q) = S_{p, q}`. -/
abbrev GPA4 (G : SimpleGraph V) := Loop8 G → ℂ

/-- Matrix block `ℳ_{a, b}` of a 4-box `S ∈ GPA(G)_{4,+}`. -/
def GPA4.toMatrix {G : SimpleGraph V} (S : GPA4 G) (a b : V) :
    Matrix (Path4 G a b) (Path4 G a b) ℂ :=
  Matrix.of fun p q ↦ S (Loop8.ofPath4 p q)

@[simp]
lemma GPA4.toMatrix_apply {G : SimpleGraph V} (S : GPA4 G) (a b : V) (p q : Path4 G a b) :
    S.toMatrix a b p q = S (Loop8.ofPath4 p q) := by rfl

/-- Conversion from the rectangular/matrix basis `S` to the circular (spherical) loop basis
`T_circ(L) = √(dim(L.v 0) * dim(L.v 4)) * S(L)`. -/
noncomputable def GPA4.toCirc {G : SimpleGraph V} (dim : V → ℝ) (S : GPA4 G) (L : Loop8 G) : ℂ :=
  ((Real.sqrt (dim (L.v 0) * dim (L.v 4)) : ℝ) : ℂ) * S L

/-- Conversion to the unweighted lopsided basis
`U(L) = (∏ i, √(dim(L.v i))) * T_circ(L)`, in which all cap equations have constant weight `1`
and 2-click rotation has no dimension factors. -/
noncomputable def GPA4.toLopsided {G : SimpleGraph V} (dim : V → ℝ) (S : GPA4 G)
    (L : Loop8 G) : ℂ :=
  ((∏ i : Fin 8, Real.sqrt (dim (L.v i)) : ℝ) : ℂ) * S.toCirc dim L

/-- A 4-box `S` is a rotational eigenvector with eigenvalue `ω` if its circular evaluation
satisfies `T_circ(L.rot) = ω * T_circ(L)` for all 8-loops `L`. -/
def GPA4.IsRotationalEigenvector {G : SimpleGraph V} (dim : V → ℝ) (ω : ℂ) (S : GPA4 G) : Prop :=
  ∀ L : Loop8 G, S.toCirc dim L.rot = ω * S.toCirc dim L

/-- Lowest-weight cap condition at position `i : Fin 8`: capping off position `i` vanishes on
every loop context with `L.v (i - 1) = L.v (i + 1)`. -/
def GPA4.IsLowestWeightAt {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    (dim : V → ℝ) (S : GPA4 G) (i : Fin 8) : Prop :=
  ∀ (L : Loop8 G) (h : L.v (i - 1) = L.v (i + 1)),
    ∑ β : G.neighborSet (L.v (i - 1)),
      ((Real.sqrt (dim β.val) : ℝ) : ℂ) *
        S.toCirc dim (L.replaceAt i β.val ((G.mem_neighborSet _ _).mp β.property)
          (by rw [← h]; exact ((G.mem_neighborSet _ _).mp β.property).symm)) = 0

/-- A 4-box `S` is lowest weight if all 8 cap maps vanish on `S`. -/
def GPA4.IsLowestWeight {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    (dim : V → ℝ) (S : GPA4 G) : Prop :=
  ∀ i : Fin 8, S.IsLowestWeightAt dim i

lemma GPA4.IsLowestWeight.at {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {dim : V → ℝ} {S : GPA4 G} (hlw : S.IsLowestWeight dim) (i : Fin 8) :
    S.IsLowestWeightAt dim i := hlw i

/-- Negating a rotational eigenvector preserves the rotational eigenvalue. -/
lemma GPA4.IsRotationalEigenvector.neg {G : SimpleGraph V} {dim : V → ℝ} {ω : ℂ} {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector dim ω) :
    (-S : GPA4 G).IsRotationalEigenvector dim ω := by
  intro L
  have h := hrot L
  simp only [GPA4.toCirc, Pi.neg_apply, mul_neg] at h ⊢
  rw [h]

/-- Negating a lowest-weight 4-box preserves the lowest-weight condition. -/
lemma GPA4.IsLowestWeight.neg {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {dim : V → ℝ} {S : GPA4 G} (hlw : S.IsLowestWeight dim) :
    (-S : GPA4 G).IsLowestWeight dim := by
  intro i L h
  have hcap := hlw i L h
  simp only [GPA4.toCirc, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hcap ⊢
  rw [hcap, neg_zero]

/-- Explicit formula for `S.toLopsided dim L` in terms of `S L`. -/
lemma GPA4.toLopsided_eq {G : SimpleGraph V} (dim : V → ℝ) (S : GPA4 G) (L : Loop8 G) :
    S.toLopsided dim L =
      (((∏ i : Fin 8, Real.sqrt (dim (L.v i))) *
        Real.sqrt (dim (L.v 0) * dim (L.v 4)) : ℝ) : ℂ) * S L := by
  unfold GPA4.toLopsided GPA4.toCirc
  rw [Complex.ofReal_mul, mul_assoc]

/-- In the lopsided basis, 2-click rotation acts purely by scalar multiplication by `ω`. -/
theorem GPA4.toLopsided_rot {G : SimpleGraph V} {dim : V → ℝ} {ω : ℂ} {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector dim ω) (L : Loop8 G) :
    S.toLopsided dim L.rot = ω * S.toLopsided dim L := by
  unfold GPA4.toLopsided
  have hprod : ∏ i : Fin 8, Real.sqrt (dim (L.rot.v i)) =
      ∏ i : Fin 8, Real.sqrt (dim (L.v i)) :=
    Equiv.prod_comp (Equiv.addRight (2 : Fin 8)) (fun i ↦ Real.sqrt (dim (L.v i)))
  rw [hprod, hrot L]
  ring

/-- Converse of `GPA4.toLopsided_rot`: if `dim > 0` and 2-click rotation acts by `ω` in the
lopsided basis, then `S` is a rotational eigenvector with eigenvalue `ω`. -/
theorem GPA4.isRotationalEigenvector_of_toLopsided {G : SimpleGraph V} {dim : V → ℝ}
    (hpos : ∀ v, 0 < dim v) {ω : ℂ} {S : GPA4 G}
    (hrot : ∀ L : Loop8 G, S.toLopsided dim L.rot = ω * S.toLopsided dim L) :
    S.IsRotationalEigenvector dim ω := by
  intro L
  have hL := hrot L
  unfold GPA4.toLopsided at hL
  have hprod : ∏ i : Fin 8, Real.sqrt (dim (L.rot.v i)) =
      ∏ i : Fin 8, Real.sqrt (dim (L.v i)) :=
    Equiv.prod_comp (Equiv.addRight (2 : Fin 8)) (fun i ↦ Real.sqrt (dim (L.v i)))
  have hprod_ne : ((∏ i : Fin 8, Real.sqrt (dim (L.v i)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (hpos _)))
  rw [hprod] at hL
  exact mul_left_cancel₀ hprod_ne (by linear_combination hL)

/-- In the lopsided basis, every lowest-weight cap equation is an unweighted sum equal to `0`. -/
theorem GPA4.toLopsided_cap {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {dim : V → ℝ} {S : GPA4 G} {i : Fin 8} (hlw : S.IsLowestWeightAt dim i)
    (L : Loop8 G) (h : L.v (i - 1) = L.v (i + 1)) :
    ∑ β : G.neighborSet (L.v (i - 1)),
      S.toLopsided dim (L.replaceAt i β.val ((G.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((G.mem_neighborSet _ _).mp β.property).symm)) = 0 := by
  have hcap := hlw L h
  let P : ℝ := ∏ j ∈ Finset.univ.erase i, Real.sqrt (dim (L.v j))
  have hterm : ∀ β : G.neighborSet (L.v (i - 1)),
      S.toLopsided dim (L.replaceAt i β.val ((G.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((G.mem_neighborSet _ _).mp β.property).symm)) =
        (P : ℂ) * (((Real.sqrt (dim β.val) : ℝ) : ℂ) *
          S.toCirc dim (L.replaceAt i β.val ((G.mem_neighborSet _ _).mp β.property)
            (by rw [← h]; exact ((G.mem_neighborSet _ _).mp β.property).symm))) := by
    intro β
    unfold GPA4.toLopsided
    have hsplit : ∏ j : Fin 8, Real.sqrt (dim ((L.replaceAt i β.val
        ((G.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((G.mem_neighborSet _ _).mp β.property).symm)).v j)) =
        Real.sqrt (dim β.val) * P := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [Loop8.replaceAt_v_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Loop8.replaceAt_v_ne _ _ _ (Finset.ne_of_mem_erase hj)]
    rw [hsplit, Complex.ofReal_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, hcap, mul_zero]

/-- Converse of `GPA4.toLopsided_cap`: if `dim > 0` and all unweighted lopsided cap sums vanish,
then `S` is lowest weight. -/
theorem GPA4.isLowestWeight_of_toLopsided {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {dim : V → ℝ} (hpos : ∀ v, 0 < dim v) {S : GPA4 G}
    (hcap : ∀ (i : Fin 8) (L : Loop8 G) (h : L.v (i - 1) = L.v (i + 1)),
      ∑ β : G.neighborSet (L.v (i - 1)),
        S.toLopsided dim (L.replaceAt i β.val ((G.mem_neighborSet _ _).mp β.property)
          (by rw [← h]; exact ((G.mem_neighborSet _ _).mp β.property).symm)) = 0) :
    S.IsLowestWeight dim := by
  intro i L h
  have hc := hcap i L h
  let P : ℝ := ∏ j ∈ Finset.univ.erase i, Real.sqrt (dim (L.v j))
  have hP_ne : (P : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Finset.prod_pos fun j _ ↦ Real.sqrt_pos.mpr (hpos _)))
  have hterm : ∀ β : G.neighborSet (L.v (i - 1)),
      S.toLopsided dim (L.replaceAt i β.val ((G.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((G.mem_neighborSet _ _).mp β.property).symm)) =
        (P : ℂ) * (((Real.sqrt (dim β.val) : ℝ) : ℂ) *
          S.toCirc dim (L.replaceAt i β.val ((G.mem_neighborSet _ _).mp β.property)
            (by rw [← h]; exact ((G.mem_neighborSet _ _).mp β.property).symm))) := by
    intro β
    unfold GPA4.toLopsided
    have hsplit : ∏ j : Fin 8, Real.sqrt (dim ((L.replaceAt i β.val
        ((G.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((G.mem_neighborSet _ _).mp β.property).symm)).v j)) =
        Real.sqrt (dim β.val) * P := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [Loop8.replaceAt_v_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Loop8.replaceAt_v_ne _ _ _ (Finset.ne_of_mem_erase hj)]
    rw [hsplit, Complex.ofReal_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum] at hc
  exact mul_left_cancel₀ hP_ne (by simpa using hc)

/-- In the rectangular/matrix basis, the lowest-weight cap equation at position `i` has weight
`dim(β)` (`κ = 1`) when `i = 0` or `i = 4` (basepoint or midpoint) and `√(dim(β))` (`κ = 1/2`)
otherwise. This is the general mechanism behind Lemma 1.3 of the paper. -/
theorem GPA4.rect_cap {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {dim : V → ℝ} (hpos : ∀ v, 0 < dim v) {S : GPA4 G} {i : Fin 8}
    (hlw : S.IsLowestWeightAt dim i) (L : Loop8 G) (h : L.v (i - 1) = L.v (i + 1)) :
    ∑ β : G.neighborSet (L.v (i - 1)),
      ((if i = 0 ∨ i = 4 then dim β.val else Real.sqrt (dim β.val) : ℝ) : ℂ) *
        S (L.replaceAt i β.val ((G.mem_neighborSet _ _).mp β.property)
          (by rw [← h]; exact ((G.mem_neighborSet _ _).mp β.property).symm)) = 0 := by
  have hcap := hlw L h
  by_cases hi0 : i = 0
  · subst hi0
    have hc : ((Real.sqrt (dim (L.v 4)) : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hpos _)))
    apply mul_left_cancel₀ hc
    rw [mul_zero, Finset.mul_sum]
    convert hcap using 2 with β _
    unfold GPA4.toCirc
    have h4ne : (4 : Fin 8) ≠ 0 := by decide
    rw [Loop8.replaceAt_v_self, Loop8.replaceAt_v_ne _ _ _ h4ne]
    simp only [true_or, ↓reduceIte]
    rw [Real.sqrt_mul (le_of_lt (hpos β.val)), Complex.ofReal_mul]
    have hsq : ((Real.sqrt (dim β.val) : ℝ) : ℂ) * ((Real.sqrt (dim β.val) : ℝ) : ℂ) =
        ((dim β.val : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hpos β.val))]
    calc
      ((Real.sqrt (dim (L.v 4)) : ℝ) : ℂ) * (((dim β.val : ℝ) : ℂ) * S _)
          = ((Real.sqrt (dim (L.v 4)) : ℝ) : ℂ) *
              (((Real.sqrt (dim β.val) : ℝ) : ℂ) * ((Real.sqrt (dim β.val) : ℝ) : ℂ) * S _) := by
            rw [hsq]
      _ = ((Real.sqrt (dim β.val) : ℝ) : ℂ) *
            (((Real.sqrt (dim β.val) : ℝ) : ℂ) * ((Real.sqrt (dim (L.v 4)) : ℝ) : ℂ) * S _) := by
            ring
  · by_cases hi4 : i = 4
    · subst hi4
      have hc : ((Real.sqrt (dim (L.v 0)) : ℝ) : ℂ) ≠ 0 := by
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hpos _)))
      apply mul_left_cancel₀ hc
      rw [mul_zero, Finset.mul_sum]
      convert hcap using 2 with β _
      unfold GPA4.toCirc
      have h0ne : (0 : Fin 8) ≠ 4 := by decide
      rw [Loop8.replaceAt_v_self, Loop8.replaceAt_v_ne _ _ _ h0ne]
      simp only [or_true, ↓reduceIte]
      rw [Real.sqrt_mul (le_of_lt (hpos (L.v 0))), Complex.ofReal_mul]
      have hsq : ((Real.sqrt (dim β.val) : ℝ) : ℂ) * ((Real.sqrt (dim β.val) : ℝ) : ℂ) =
          ((dim β.val : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hpos β.val))]
      calc
        ((Real.sqrt (dim (L.v 0)) : ℝ) : ℂ) * (((dim β.val : ℝ) : ℂ) * S _)
            = ((Real.sqrt (dim (L.v 0)) : ℝ) : ℂ) *
                (((Real.sqrt (dim β.val) : ℝ) : ℂ) * ((Real.sqrt (dim β.val) : ℝ) : ℂ) * S _) := by
              rw [hsq]
        _ = ((Real.sqrt (dim β.val) : ℝ) : ℂ) *
              (((Real.sqrt (dim (L.v 0)) : ℝ) : ℂ) * ((Real.sqrt (dim β.val) : ℝ) : ℂ) * S _) := by
              ring
    · have hc : ((Real.sqrt (dim (L.v 0) * dim (L.v 4)) : ℝ) : ℂ) ≠ 0 := by
        exact Complex.ofReal_ne_zero.mpr
          (ne_of_gt (Real.sqrt_pos.mpr (mul_pos (hpos _) (hpos _))))
      apply mul_left_cancel₀ hc
      rw [mul_zero, Finset.mul_sum]
      convert hcap using 2 with β _
      unfold GPA4.toCirc
      have h0ne : (0 : Fin 8) ≠ i := fun h0 ↦ hi0 h0.symm
      have h4ne : (4 : Fin 8) ≠ i := fun h4 ↦ hi4 h4.symm
      rw [Loop8.replaceAt_v_ne _ _ _ h0ne, Loop8.replaceAt_v_ne _ _ _ h4ne]
      simp only [hi0, hi4, or_self, ↓reduceIte]
      ring

/-- Explicit conversion between `S_{p, q}` and `U(p, q)` for length-4 paths `p, q` from `a` to `b`.
In `toLopsided`, the outer basepoint/midpoint vertices `a` and `b` carry factor `dim(a) * dim(b)`
and the six interior vertices carry `√dim`. -/
theorem GPA4.toLopsided_ofPath4 {G : SimpleGraph V} {dim : V → ℝ} (hpos : ∀ v, 0 < dim v)
    (S : GPA4 G) {a b : V} (p q : Path4 G a b) :
    S.toLopsided dim (Loop8.ofPath4 p q) =
      ((dim a * dim b *
        Real.sqrt (dim p.v₁ * dim p.v₂ * dim p.v₃ * dim q.v₁ * dim q.v₂ * dim q.v₃) : ℝ) : ℂ) *
        S (Loop8.ofPath4 p q) := by
  unfold GPA4.toLopsided GPA4.toCirc
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 1
  congr 1
  rw [Fin.prod_univ_eight]
  simp only [Loop8.ofPath4_v_0, Loop8.ofPath4_v_1, Loop8.ofPath4_v_2, Loop8.ofPath4_v_3,
    Loop8.ofPath4_v_4, Loop8.ofPath4_v_5, Loop8.ofPath4_v_6, Loop8.ofPath4_v_7]
  have ha := le_of_lt (hpos a)
  have hb := le_of_lt (hpos b)
  have hp1 := le_of_lt (hpos p.v₁)
  have hp2 := le_of_lt (hpos p.v₂)
  have hp3 := le_of_lt (hpos p.v₃)
  have hq1 := le_of_lt (hpos q.v₁)
  have hq2 := le_of_lt (hpos q.v₂)
  have hq3 := le_of_lt (hpos q.v₃)
  rw [Real.sqrt_mul ha,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hsqa : Real.sqrt (dim a) * Real.sqrt (dim a) = dim a := Real.mul_self_sqrt ha
  have hsqb : Real.sqrt (dim b) * Real.sqrt (dim b) = dim b := Real.mul_self_sqrt hb
  calc
    Real.sqrt (dim a) * Real.sqrt (dim p.v₁) * Real.sqrt (dim p.v₂) * Real.sqrt (dim p.v₃) *
        Real.sqrt (dim b) * Real.sqrt (dim q.v₃) * Real.sqrt (dim q.v₂) * Real.sqrt (dim q.v₁) *
        (Real.sqrt (dim a) * Real.sqrt (dim b))
      = (Real.sqrt (dim a) * Real.sqrt (dim a)) * (Real.sqrt (dim b) * Real.sqrt (dim b)) *
          (Real.sqrt (dim p.v₁) * Real.sqrt (dim p.v₂) * Real.sqrt (dim p.v₃) *
            Real.sqrt (dim q.v₁) * Real.sqrt (dim q.v₂) * Real.sqrt (dim q.v₃)) := by ring
    _ = dim a * dim b *
          (Real.sqrt (dim p.v₁) * Real.sqrt (dim p.v₂) * Real.sqrt (dim p.v₃) *
            Real.sqrt (dim q.v₁) * Real.sqrt (dim q.v₂) * Real.sqrt (dim q.v₃)) := by
          rw [hsqa, hsqb]

end GraphObjects

section TemperleyLiebRep

variable {V : Type*} [DecidableEq V]

/-- The three Temperley-Lieb generators `e₀, e₁, e₂` acting on the matrix block `ℳ_{a, b}` of
`GPA(G)_{4,+}` in the symmetric (unitary) convention. -/
noncomputable def tl4Gen (G : SimpleGraph V) (dim : V → ℝ) (a b : V) :
    Fin 3 → Matrix (Path4 G a b) (Path4 G a b) ℂ
  | 0 => Matrix.of fun p q ↦
      if a = p.v₂ ∧ p.v₂ = q.v₂ ∧ p.v₃ = q.v₃ then
        ((Real.sqrt (dim p.v₁ * dim q.v₁) / dim a : ℝ) : ℂ)
      else 0
  | 1 => Matrix.of fun p q ↦
      if p.v₁ = p.v₃ ∧ p.v₁ = q.v₁ ∧ p.v₃ = q.v₃ then
        ((Real.sqrt (dim p.v₂ * dim q.v₂) / dim p.v₁ : ℝ) : ℂ)
      else 0
  | 2 => Matrix.of fun p q ↦
      if p.v₂ = b ∧ p.v₁ = q.v₁ ∧ p.v₂ = q.v₂ then
        ((Real.sqrt (dim p.v₃ * dim q.v₃) / dim b : ℝ) : ℂ)
      else 0

@[simp]
lemma tl4Gen_zero_apply (G : SimpleGraph V) (dim : V → ℝ) (a b : V) (p q : Path4 G a b) :
    tl4Gen G dim a b 0 p q =
      if a = p.v₂ ∧ p.v₂ = q.v₂ ∧ p.v₃ = q.v₃ then
        ((Real.sqrt (dim p.v₁ * dim q.v₁) / dim a : ℝ) : ℂ)
      else 0 := by rfl

@[simp]
lemma tl4Gen_one_apply (G : SimpleGraph V) (dim : V → ℝ) (a b : V) (p q : Path4 G a b) :
    tl4Gen G dim a b 1 p q =
      if p.v₁ = p.v₃ ∧ p.v₁ = q.v₁ ∧ p.v₃ = q.v₃ then
        ((Real.sqrt (dim p.v₂ * dim q.v₂) / dim p.v₁ : ℝ) : ℂ)
      else 0 := by rfl

@[simp]
lemma tl4Gen_two_apply (G : SimpleGraph V) (dim : V → ℝ) (a b : V) (p q : Path4 G a b) :
    tl4Gen G dim a b 2 p q =
      if p.v₂ = b ∧ p.v₁ = q.v₁ ∧ p.v₂ = q.v₂ then
        ((Real.sqrt (dim p.v₃ * dim q.v₃) / dim b : ℝ) : ℂ)
      else 0 := by rfl

/-- Vertices reachable from `a` in at most `k` steps in a locally finite graph `G`. -/
private noncomputable def ballFinset (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (a : V) : ℕ → Finset V
  | 0 => {a}
  | k + 1 => ballFinset G a k ∪ (ballFinset G a k).biUnion fun v ↦ (G.neighborSet v).toFinset

private lemma mem_ballFinset_zero (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] (a : V) :
    a ∈ ballFinset G a 0 :=
  Finset.mem_singleton_self a

private lemma ballFinset_mono {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)] {a : V}
    {j k : ℕ} (h : j ≤ k) : ballFinset G a j ⊆ ballFinset G a k := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private lemma mem_ballFinset_self (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (a : V) (k : ℕ) : a ∈ ballFinset G a k :=
  ballFinset_mono (Nat.zero_le k) (mem_ballFinset_zero G a)

private lemma mem_ballFinset_of_adj {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)] {a : V}
    {k : ℕ} {v w : V} (hv : v ∈ ballFinset G a k) (hadj : G.Adj v w) :
    w ∈ ballFinset G a (k + 1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, Set.mem_toFinset.mpr hadj⟩)

private lemma isWalkFrom_mem_ballFinset {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {a : V} {m : ℕ} {s : Fin (m + 1) → V} (hs : G.IsWalkFrom a s) (i : Fin (m + 1)) :
    s i ∈ ballFinset G a i.val := by
  induction i using Fin.induction with
  | zero =>
    rw [hs.apply_zero]
    exact mem_ballFinset_zero G a
  | succ j ih =>
    exact mem_ballFinset_of_adj ih (hs.adj (a := j.castSucc) (b := j.succ) rfl)

/-- The finite subtype of vertices within graph distance 4 of `a`. -/
private abbrev Ball4 (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] (a : V) :=
  { v : V // v ∈ ballFinset G a 4 }

/-- The induced subgraph of `G` on the finite ball of radius 4 around `a`. -/
private noncomputable def ball4Graph (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] (a : V) :
    SimpleGraph (Ball4 G a) :=
  G.induce (ballFinset G a 4 : Set V)

private noncomputable def ball4Base (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] (a : V) :
    Ball4 G a :=
  ⟨a, mem_ballFinset_self G a 4⟩

private noncomputable def ball4Weight (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (dim : V → ℝ) (a : V) (w : Ball4 G a) : ℂ :=
  ((Real.sqrt (dim w.val) : ℝ) : ℂ)

private lemma ball4Weight_ne_zero {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {δ : ℝ} (E : PositiveEigenvector G δ) (a : V) (w : Ball4 G a) :
    ball4Weight G E.dim a w ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (E.pos w.val)))

/-- Any positive `δ`-eigenvector on `G` restricts to a bounded-depth path eigenvector up to depth 4
on the induced subgraph of the 4-ball around `a`. -/
private lemma isPathEigenvectorUpTo_ball4 {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {a : V} [DecidableRel (ball4Graph G a).Adj] {δ : ℝ} (E : PositiveEigenvector G δ) :
    IsPathEigenvectorUpTo (ball4Graph G a) (ball4Base G a) (ball4Weight G E.dim a) (δ : ℂ) 4 := by
  rw [isPathEigenvectorUpTo_iff]
  intro m hm s hs
  have hsG : G.IsWalkFrom a (fun i ↦ (s i).val) :=
    (SimpleGraph.isWalkFrom_iff _).mpr
      ⟨congrArg Subtype.val hs.apply_zero, fun i ↦ hs.adj (a := i.castSucc) (b := i.succ) rfl⟩
  have hlast : (s (Fin.last m)).val ∈ ballFinset G a m := by
    simpa only [Fin.val_last] using isWalkFrom_mem_ballFinset hsG (Fin.last m)
  have hsq : ∀ w : Ball4 G a, ball4Weight G E.dim a w ^ 2 = (E.dim w.val : ℂ) := fun w ↦ by
    simp only [ball4Weight, ← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt (E.pos w.val))]
  simp_rw [hsq]
  have hsum : ∑ u ∈ (ball4Graph G a).neighborFinset (s (Fin.last m)), (E.dim u.val : ℂ) =
      ∑ u : G.neighborSet (s (Fin.last m)).val, (E.dim u.val : ℂ) := by
    refine Finset.sum_bij
      (fun u hu ↦ ⟨u.val, (SimpleGraph.mem_neighborFinset (ball4Graph G a) _ _).mp hu⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u₁ _ u₂ _ h ↦ Subtype.ext (congrArg (fun x : G.neighborSet _ ↦ x.val) h))
      (fun u _ ↦ ?_)
      (fun _ _ ↦ rfl)
    have hmem : u.val ∈ ballFinset G a 4 :=
      ballFinset_mono (by omega : m + 1 ≤ 4) (mem_ballFinset_of_adj hlast u.property)
    exact ⟨⟨u.val, hmem⟩, (SimpleGraph.mem_neighborFinset (ball4Graph G a) _ _).mpr u.property, rfl⟩
  rw [hsum, ← Complex.ofReal_mul, ← E.eigen]
  exact (map_sum Complex.ofRealHom _ _).symm

/-- Embed a length-4 path from `a` to `b` as a 4-step vertex sequence in the 4-ball around `a`. -/
private noncomputable def Path4.toBallWalk {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {a b : V} (p : Path4 G a b) : Fin 5 → Ball4 G a
  | 0 => ⟨a, mem_ballFinset_self G a 4⟩
  | 1 => ⟨p.v₁, ballFinset_mono (by omega : 1 ≤ 4)
      (mem_ballFinset_of_adj (mem_ballFinset_zero G a) p.adj₀₁)⟩
  | 2 => ⟨p.v₂, ballFinset_mono (by omega : 2 ≤ 4)
      (mem_ballFinset_of_adj (mem_ballFinset_of_adj (mem_ballFinset_zero G a) p.adj₀₁) p.adj₁₂)⟩
  | 3 => ⟨p.v₃, ballFinset_mono (by omega : 3 ≤ 4)
      (mem_ballFinset_of_adj (mem_ballFinset_of_adj
        (mem_ballFinset_of_adj (mem_ballFinset_zero G a) p.adj₀₁) p.adj₁₂) p.adj₂₃)⟩
  | 4 => ⟨b, mem_ballFinset_of_adj (mem_ballFinset_of_adj (mem_ballFinset_of_adj
      (mem_ballFinset_of_adj (mem_ballFinset_zero G a) p.adj₀₁) p.adj₁₂) p.adj₂₃) p.adj₃₄⟩

private lemma Path4.toBallWalk_isWalkFrom {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {a b : V} (p : Path4 G a b) :
    (ball4Graph G a).IsWalkFrom (ball4Base G a) p.toBallWalk := by
  refine (SimpleGraph.isWalkFrom_iff _).mpr ⟨rfl, fun i ↦ ?_⟩
  fin_cases i
  · exact p.adj₀₁
  · exact p.adj₁₂
  · exact p.adj₂₃
  · exact p.adj₃₄

private lemma Path4.toBallWalk_injective {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {a b : V} : Function.Injective (Path4.toBallWalk (G := G) (a := a) (b := b)) := by
  intro p q h
  exact Path4.ext
    (congrArg (fun f ↦ (f 1).val) h)
    (congrArg (fun f ↦ (f 2).val) h)
    (congrArg (fun f ↦ (f 3).val) h)

private lemma Path4.exists_toBallWalk_of_isWalkFrom {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {a b : V} {s : Fin 5 → Ball4 G a}
    (hs : (ball4Graph G a).IsWalkFrom (ball4Base G a) s) (hb : (s (Fin.last 4)).val = b) :
    ∃ r : Path4 G a b, r.toBallWalk = s := by
  have hb4 : (s 4).val = b := hb
  refine ⟨⟨(s 1).val, (s 2).val, (s 3).val, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [ball4Graph, hs.apply_zero, ball4Base] using hs.adj (a := 0) (b := 1) rfl
  · exact hs.adj (a := 1) (b := 2) rfl
  · exact hs.adj (a := 2) (b := 3) rfl
  · simpa [ball4Graph, hb4] using hs.adj (a := 3) (b := 4) rfl
  · funext i
    fin_cases i <;> apply Subtype.ext <;> simp [Path4.toBallWalk, hs.apply_zero, ball4Base, hb4]

/-- Restriction of `TauCeti.TemperleyLieb.pathRep` on the 4-ball around `a` to the `(a, b)` path
block, given a `DecidableRel` instance on `ball4Graph G a`. -/
private noncomputable def tl4HomAux {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {a b : V} [DecidableRel (ball4Graph G a).Adj] {δ : ℝ} (E : PositiveEigenvector G δ) :
    TauCeti.TemperleyLieb ℂ (δ : ℂ) 4 →ₐ[ℂ] Matrix (Path4 G a b) (Path4 G a b) ℂ where
  toFun x := Matrix.of fun p q ↦
    pathRep (ball4Graph G a) (ball4Base G a) (ball4Weight_ne_zero E a)
      (isPathEigenvectorUpTo_ball4 E) x p.toBallWalk q.toBallWalk
  map_one' := by
    ext p q
    simp [Matrix.one_apply, Path4.toBallWalk_injective.eq_iff]
  map_mul' x y := by
    ext p q
    simp only [map_mul, Matrix.of_apply, Matrix.mul_apply]
    let rep := pathRep (ball4Graph G a) (ball4Base G a) (ball4Weight_ne_zero E a)
      (isPathEigenvectorUpTo_ball4 E)
    symm
    rw [← Finset.sum_image (f := fun s ↦ rep x p.toBallWalk s * rep y s q.toBallWalk)
      (g := Path4.toBallWalk) (fun _ _ _ _ h ↦ Path4.toBallWalk_injective h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
    have hnot : ¬(((ball4Graph G a).IsWalkFrom (ball4Base G a) p.toBallWalk ↔
        (ball4Graph G a).IsWalkFrom (ball4Base G a) s) ∧
        p.toBallWalk (Fin.last 4) = s (Fin.last 4)) := by
      rintro ⟨hiff, hlast⟩
      have hws : (ball4Graph G a).IsWalkFrom (ball4Base G a) s := hiff.mp p.toBallWalk_isWalkFrom
      have hsb : (s (Fin.last 4)).val = b := by
        simpa [Path4.toBallWalk] using congrArg Subtype.val hlast.symm
      rcases Path4.exists_toBallWalk_of_isWalkFrom hws hsb with ⟨r, hr⟩
      exact hs (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
    rw [pathRep_apply_eq_zero _ _ _ hnot, zero_mul]
  map_zero' := by ext p q; simp
  map_add' x y := by ext p q; simp
  commutes' c := by
    ext p q
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Path4.toBallWalk_injective.eq_iff]

private lemma ball4Weight_ratio {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {δ : ℝ} (E : PositiveEigenvector G δ) (a : V) (u v w : Ball4 G a) :
    ball4Weight G E.dim a u * ball4Weight G E.dim a v / ball4Weight G E.dim a w ^ 2 =
      ((Real.sqrt (E.dim u.val * E.dim v.val) / E.dim w.val : ℝ) : ℂ) := by
  simp only [ball4Weight, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_div]
  congr 1
  rw [Real.sqrt_mul (le_of_lt (E.pos u.val)), Real.sq_sqrt (le_of_lt (E.pos w.val))]

private lemma tl4HomAux_e {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {a b : V} [DecidableRel (ball4Graph G a).Adj] {δ : ℝ} (E : PositiveEigenvector G δ)
    (k : Fin 3) :
    tl4HomAux (b := b) E (TauCeti.TemperleyLieb.e (δ : ℂ) k) = tl4Gen G E.dim a b k := by
  ext p q
  simp only [tl4HomAux, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.of_apply, pathRep_e, pathGenerator_apply]
  have hwp := p.toBallWalk_isWalkFrom
  match k with
  | 0 =>
    simp only [tl4Gen_zero_apply, Fin.val_zero, zero_add]
    have hcond :
        ((ball4Graph G a).IsWalkFrom (ball4Base G a) p.toBallWalk ∧
          p.toBallWalk ⟨0, by omega⟩ = p.toBallWalk ⟨2, by omega⟩ ∧
          q.toBallWalk = Function.update p.toBallWalk ⟨1, by omega⟩ (q.toBallWalk ⟨1, by omega⟩) ∧
          (ball4Graph G a).Adj (p.toBallWalk ⟨0, by omega⟩) (q.toBallWalk ⟨1, by omega⟩)) ↔
        (a = p.v₂ ∧ p.v₂ = q.v₂ ∧ p.v₃ = q.v₃) := by
      constructor
      · rintro ⟨_, h02, hupd, _⟩
        refine ⟨congrArg Subtype.val h02, ?_, ?_⟩
        · simpa [Path4.toBallWalk] using (congrArg (fun f ↦ (f 2).val) hupd).symm
        · simpa [Path4.toBallWalk] using (congrArg (fun f ↦ (f 3).val) hupd).symm
      · rintro ⟨ha2, hpq2, hpq3⟩
        refine ⟨hwp, Subtype.ext ha2, ?_, q.adj₀₁⟩
        funext i
        fin_cases i <;> apply Subtype.ext <;> simp [Path4.toBallWalk, hpq2, hpq3]
    rw [if_congr hcond (ball4Weight_ratio E a _ _ _) rfl]
    rfl
  | 1 =>
    simp only [tl4Gen_one_apply, Fin.val_one]
    have hcond :
        ((ball4Graph G a).IsWalkFrom (ball4Base G a) p.toBallWalk ∧
          p.toBallWalk ⟨1, by omega⟩ = p.toBallWalk ⟨3, by omega⟩ ∧
          q.toBallWalk = Function.update p.toBallWalk ⟨2, by omega⟩ (q.toBallWalk ⟨2, by omega⟩) ∧
          (ball4Graph G a).Adj (p.toBallWalk ⟨1, by omega⟩) (q.toBallWalk ⟨2, by omega⟩)) ↔
        (p.v₁ = p.v₃ ∧ p.v₁ = q.v₁ ∧ p.v₃ = q.v₃) := by
      constructor
      · rintro ⟨_, h13, hupd, _⟩
        refine ⟨congrArg Subtype.val h13, ?_, ?_⟩
        · simpa [Path4.toBallWalk] using (congrArg (fun f ↦ (f 1).val) hupd).symm
        · simpa [Path4.toBallWalk] using (congrArg (fun f ↦ (f 3).val) hupd).symm
      · rintro ⟨h13, hpq1, hpq3⟩
        refine ⟨hwp, Subtype.ext h13, ?_, ?_⟩
        · funext i
          fin_cases i <;> apply Subtype.ext <;> simp [Path4.toBallWalk, hpq1, hpq3]
        · simpa [ball4Graph, Path4.toBallWalk, hpq1] using q.adj₁₂
    rw [if_congr hcond (ball4Weight_ratio E a _ _ _) rfl]
    rfl
  | 2 =>
    have hval2 : ((2 : Fin 3) : ℕ) = 2 := rfl
    simp only [tl4Gen_two_apply, hval2]
    have hcond :
        ((ball4Graph G a).IsWalkFrom (ball4Base G a) p.toBallWalk ∧
          p.toBallWalk ⟨2, by omega⟩ = p.toBallWalk ⟨4, by omega⟩ ∧
          q.toBallWalk = Function.update p.toBallWalk ⟨3, by omega⟩ (q.toBallWalk ⟨3, by omega⟩) ∧
          (ball4Graph G a).Adj (p.toBallWalk ⟨2, by omega⟩) (q.toBallWalk ⟨3, by omega⟩)) ↔
        (p.v₂ = b ∧ p.v₁ = q.v₁ ∧ p.v₂ = q.v₂) := by
      constructor
      · rintro ⟨_, h24, hupd, _⟩
        refine ⟨congrArg Subtype.val h24, ?_, ?_⟩
        · simpa [Path4.toBallWalk] using (congrArg (fun f ↦ (f 1).val) hupd).symm
        · simpa [Path4.toBallWalk] using (congrArg (fun f ↦ (f 2).val) hupd).symm
      · rintro ⟨h2b, hpq1, hpq2⟩
        refine ⟨hwp, Subtype.ext h2b, ?_, ?_⟩
        · funext i
          fin_cases i <;> apply Subtype.ext <;> simp [Path4.toBallWalk, hpq1, hpq2]
        · simpa [ball4Graph, Path4.toBallWalk, hpq2] using q.adj₂₃
    by_cases h1 : p.v₂ = b ∧ p.v₁ = q.v₁ ∧ p.v₂ = q.v₂
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr h1)),
          ite_eq_left_of_eq_true _ _ (eq_true h1), ball4Weight_ratio E a]
      have hp3 : (p.toBallWalk ⟨2 + 1, by omega⟩).val = p.v₃ := rfl
      have hq3 : (q.toBallWalk ⟨2 + 1, by omega⟩).val = q.v₃ := rfl
      have hp2 : (p.toBallWalk ⟨2, by omega⟩).val = p.v₂ := rfl
      rw [hp3, hq3, hp2, h1.left]
    · have h1' : ¬((ball4Graph G a).IsWalkFrom (ball4Base G a) p.toBallWalk ∧
          p.toBallWalk ⟨2, by omega⟩ = p.toBallWalk ⟨4, by omega⟩ ∧
          q.toBallWalk = Function.update p.toBallWalk ⟨3, by omega⟩ (q.toBallWalk ⟨3, by omega⟩) ∧
          (ball4Graph G a).Adj (p.toBallWalk ⟨2, by omega⟩) (q.toBallWalk ⟨3, by omega⟩)) :=
        fun h ↦ h1 (hcond.mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1'),
          ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- The canonical 4-strand Temperley-Lieb algebra homomorphism
`TauCeti.TemperleyLieb ℂ (δ : ℂ) 4 →ₐ[ℂ] Matrix (Path4 G a b) (Path4 G a b) ℂ` into the
`(a, b)` matrix block of `GPA(G)_{4,+}`, obtained by restricting `TauCeti.TemperleyLieb.pathRep`
on the induced 4-ball around `a`. -/
noncomputable def tl4Hom {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {δ : ℝ} (E : PositiveEigenvector G δ) (a b : V) :
    TauCeti.TemperleyLieb ℂ (δ : ℂ) 4 →ₐ[ℂ] Matrix (Path4 G a b) (Path4 G a b) ℂ :=
  letI : DecidableRel (ball4Graph G a).Adj := Classical.decRel _
  tl4HomAux (b := b) E

@[simp]
lemma tl4Hom_e {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {δ : ℝ} (E : PositiveEigenvector G δ) (a b : V) (k : Fin 3) :
    tl4Hom E a b (TauCeti.TemperleyLieb.e (δ : ℂ) k) = tl4Gen G E.dim a b k := by
  let _ : DecidableRel (ball4Graph G a).Adj := Classical.decRel _
  exact tl4HomAux_e (b := b) E k

/-- The 4-strand Jones-Wenzl projection `f^{(4)}` in the `(a, b)` matrix block of `GPA(G)_{4,+}`,
defined as the image of `TauCeti.TemperleyLieb.jonesWenzl (δ : ℂ) 4` under `tl4Hom`. -/
noncomputable def jw4Matrix {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {δ : ℝ} (E : PositiveEigenvector G δ) (a b : V) :
    Matrix (Path4 G a b) (Path4 G a b) ℂ :=
  tl4Hom E a b (TauCeti.TemperleyLieb.jonesWenzl (δ : ℂ) 4)

lemma jw4Matrix_def {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {δ : ℝ} (E : PositiveEigenvector G δ) (a b : V) :
    jw4Matrix E a b = tl4Hom E a b (TauCeti.TemperleyLieb.jonesWenzl (δ : ℂ) 4) := by rfl

end TemperleyLiebRep

section JonesWenzlFourExpansion

variable {K : Type*} [Field K]

/-- Candidate 14-term closed-form expansion of `f^{(4)}` in `TauCeti.TemperleyLieb K δ 4`. -/
private noncomputable def jw4Expansion (δ : K) : TauCeti.TemperleyLieb K δ 4 :=
  (1 : TauCeti.TemperleyLieb K δ 4)
  - (TauCeti.qInt K δ 3 / TauCeti.qInt K δ 4) • e δ 0
  - (TauCeti.qInt K δ 2 ^ 2 / TauCeti.qInt K δ 4) • e δ 1
  - (TauCeti.qInt K δ 3 / TauCeti.qInt K δ 4) • e δ 2
  + (TauCeti.qInt K δ 2 / TauCeti.qInt K δ 4) • (e δ 0 * e δ 1)
  + (TauCeti.qInt K δ 2 / TauCeti.qInt K δ 4) • (e δ 1 * e δ 0)
  + (TauCeti.qInt K δ 2 / TauCeti.qInt K δ 4) • (e δ 1 * e δ 2)
  + (TauCeti.qInt K δ 2 / TauCeti.qInt K δ 4) • (e δ 2 * e δ 1)
  + (TauCeti.qInt K δ 2 ^ 3 / (TauCeti.qInt K δ 3 * TauCeti.qInt K δ 4)) • (e δ 0 * e δ 2)
  - (1 / TauCeti.qInt K δ 4) • (e δ 0 * e δ 1 * e δ 2)
  - (1 / TauCeti.qInt K δ 4) • (e δ 2 * e δ 1 * e δ 0)
  - (TauCeti.qInt K δ 2 ^ 2 / (TauCeti.qInt K δ 3 * TauCeti.qInt K δ 4)) •
      (e δ 0 * e δ 2 * e δ 1)
  - (TauCeti.qInt K δ 2 ^ 2 / (TauCeti.qInt K δ 3 * TauCeti.qInt K δ 4)) •
      (e δ 1 * e δ 0 * e δ 2)
  + (TauCeti.qInt K δ 2 / (TauCeti.qInt K δ 3 * TauCeti.qInt K δ 4)) •
      (e δ 1 * e δ 0 * e δ 2 * e δ 1)

private lemma qInt_four_eq (δ : K) : TauCeti.qInt K δ 4 = δ * TauCeti.qInt K δ 3 - δ := by
  rw [TauCeti.qInt_add_two δ 2, TauCeti.qInt_two]

private lemma tl4_e2_mul_e0 (δ : K) :
    (e δ 2 : TauCeti.TemperleyLieb K δ 4) * e δ 0 = e δ 0 * e δ 2 :=
  (commute_e (by decide)).symm.eq

private lemma tl4_e0_mul_e2_e1_e0 (δ : K) :
    (e δ 0 : TauCeti.TemperleyLieb K δ 4) * (e δ 2 * e δ 1 * e δ 0) = e δ 0 * e δ 2 := by
  have h010 : (e δ 0 : TauCeti.TemperleyLieb K δ 4) * e δ 1 * e δ 0 = e δ 0 :=
    e_mul_e_mul_e (by decide)
  calc e δ 0 * (e δ 2 * e δ 1 * e δ 0)
      = (e δ 0 * e δ 2) * e δ 1 * e δ 0 := by simp [mul_assoc]
    _ = e δ 2 * (e δ 0 * e δ 1 * e δ 0) := by rw [← tl4_e2_mul_e0]; simp [mul_assoc]
    _ = e δ 0 * e δ 2 := by rw [h010, tl4_e2_mul_e0]

private lemma tl4_e2_mul_e0_e1_e2 (δ : K) :
    (e δ 2 : TauCeti.TemperleyLieb K δ 4) * (e δ 0 * e δ 1 * e δ 2) = e δ 0 * e δ 2 := by
  have h212 : (e δ 2 : TauCeti.TemperleyLieb K δ 4) * e δ 1 * e δ 2 = e δ 2 :=
    e_mul_e_mul_e (by decide)
  calc e δ 2 * (e δ 0 * e δ 1 * e δ 2)
      = e δ 0 * (e δ 2 * e δ 1 * e δ 2) := by
        rw [← mul_assoc, ← mul_assoc, tl4_e2_mul_e0]; simp [mul_assoc]
    _ = e δ 0 * e δ 2 := by rw [h212]

private lemma tl4_e2_mul_e1_e0_e2 (δ : K) :
    (e δ 2 : TauCeti.TemperleyLieb K δ 4) * (e δ 1 * e δ 0 * e δ 2) = e δ 0 * e δ 2 := by
  have h212 : (e δ 2 : TauCeti.TemperleyLieb K δ 4) * e δ 1 * e δ 2 = e δ 2 :=
    e_mul_e_mul_e (by decide)
  calc e δ 2 * (e δ 1 * e δ 0 * e δ 2)
      = e δ 2 * e δ 1 * (e δ 0 * e δ 2) := by simp [mul_assoc]
    _ = (e δ 2 * e δ 1 * e δ 2) * e δ 0 := by rw [← tl4_e2_mul_e0]; simp [mul_assoc]
    _ = e δ 0 * e δ 2 := by rw [h212, tl4_e2_mul_e0]

private lemma e0_mul_jw4Expansion (δ : K)
    (h3 : TauCeti.qInt K δ 3 ≠ 0) (h4 : TauCeti.qInt K δ 4 ≠ 0) :
    e δ 0 * jw4Expansion δ = 0 := by
  set q2 := TauCeti.qInt K δ 2
  set q3 := TauCeti.qInt K δ 3
  set q4 := TauCeti.qInt K δ 4
  have hq2 : q2 = δ := TauCeti.qInt_two δ
  have hq3 : q3 = δ ^ 2 - 1 := TauCeti.qInt_three δ
  have hq4 : q4 = δ * q3 - δ := qInt_four_eq δ
  set e0 : TauCeti.TemperleyLieb K δ 4 := e δ 0
  set e1 : TauCeti.TemperleyLieb K δ 4 := e δ 1
  set e2 : TauCeti.TemperleyLieb K δ 4 := e δ 2
  have h00 : e0 * e0 = δ • e0 := e_mul_self 0
  have h010 : e0 * e1 * e0 = e0 := e_mul_e_mul_e (by decide)
  have r1 : e0 * (e0 * e1) = δ • (e0 * e1) := by rw [← mul_assoc, h00, smul_mul_assoc]
  have r2 : e0 * (e1 * e0) = e0 := by rw [← mul_assoc, h010]
  have r3 : e0 * (e1 * e2) = e0 * e1 * e2 := by simp [mul_assoc]
  have r4 : e0 * (e2 * e1) = e0 * e2 * e1 := by simp [mul_assoc]
  have r5 : e0 * (e0 * e2) = δ • (e0 * e2) := by rw [← mul_assoc, h00, smul_mul_assoc]
  have r6 : e0 * (e0 * e1 * e2) = δ • (e0 * e1 * e2) := by
    rw [← mul_assoc, ← mul_assoc, h00, smul_mul_assoc, smul_mul_assoc]
  have r7 : e0 * (e0 * e2 * e1) = δ • (e0 * e2 * e1) := by
    rw [← mul_assoc, ← mul_assoc, h00, smul_mul_assoc, smul_mul_assoc]
  have r8 : e0 * (e1 * e0 * e2) = e0 * e2 := by rw [← mul_assoc, ← mul_assoc, h010]
  have r9 : e0 * (e1 * e0 * e2 * e1) = e0 * e2 * e1 := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, h010]
  have c_e0 : (1 : K) - (q3 / q4) * δ + q2 / q4 = 0 := by field_simp [h4]; rw [hq4, hq2]; ring
  have c_e01 : -(q2 ^ 2 / q4) + (q2 / q4) * δ = 0 := by field_simp [h4]; rw [hq2]; ring
  have c_e02 : -(q3 / q4) + (q2 ^ 3 / (q3 * q4)) * δ - 1 / q4 - q2 ^ 2 / (q3 * q4) = 0 := by
    field_simp [h3, h4]; rw [hq3, hq2]; ring
  have c_e012 : q2 / q4 - (1 / q4) * δ = 0 := by field_simp [h4]; rw [hq2]; ring
  have c_e021 : q2 / q4 - (q2 ^ 2 / (q3 * q4)) * δ + q2 / (q3 * q4) = 0 := by
    field_simp [h3, h4]; rw [hq3, hq2]; ring
  unfold jw4Expansion
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
  rw [h00, r1, r2, r3, r4, r5, r6, tl4_e0_mul_e2_e1_e0, r7, r8, r9]
  simp only [smul_smul]
  calc
    e0 - (q3 / q4 * δ) • e0 - (q2 ^ 2 / q4) • (e0 * e1) - (q3 / q4) • (e0 * e2) +
        (q2 / q4 * δ) • (e0 * e1) + (q2 / q4) • e0 + (q2 / q4) • (e0 * e1 * e2) +
        (q2 / q4) • (e0 * e2 * e1) + (q2 ^ 3 / (q3 * q4) * δ) • (e0 * e2) -
        (1 / q4 * δ) • (e0 * e1 * e2) - (1 / q4) • (e0 * e2) -
        (q2 ^ 2 / (q3 * q4) * δ) • (e0 * e2 * e1) -
        (q2 ^ 2 / (q3 * q4)) • (e0 * e2) + (q2 / (q3 * q4)) • (e0 * e2 * e1)
      = (1 - (q3 / q4) * δ + q2 / q4) • e0
        + (-(q2 ^ 2 / q4) + (q2 / q4) * δ) • (e0 * e1)
        + (-(q3 / q4) + (q2 ^ 3 / (q3 * q4)) * δ - 1 / q4 - q2 ^ 2 / (q3 * q4)) • (e0 * e2)
        + (q2 / q4 - (1 / q4) * δ) • (e0 * e1 * e2)
        + (q2 / q4 - (q2 ^ 2 / (q3 * q4)) * δ + q2 / (q3 * q4)) • (e0 * e2 * e1) := by module
    _ = 0 := by rw [c_e0, c_e01, c_e02, c_e012, c_e021]; simp

private lemma e1_mul_jw4Expansion (δ : K)
    (h3 : TauCeti.qInt K δ 3 ≠ 0) (h4 : TauCeti.qInt K δ 4 ≠ 0) :
    e δ 1 * jw4Expansion δ = 0 := by
  set q2 := TauCeti.qInt K δ 2
  set q3 := TauCeti.qInt K δ 3
  set q4 := TauCeti.qInt K δ 4
  have hq2 : q2 = δ := TauCeti.qInt_two δ
  have hq3 : q3 = δ ^ 2 - 1 := TauCeti.qInt_three δ
  have hq4 : q4 = δ * q3 - δ := qInt_four_eq δ
  set e0 : TauCeti.TemperleyLieb K δ 4 := e δ 0
  set e1 : TauCeti.TemperleyLieb K δ 4 := e δ 1
  set e2 : TauCeti.TemperleyLieb K δ 4 := e δ 2
  have h11 : e1 * e1 = δ • e1 := e_mul_self 1
  have h101 : e1 * e0 * e1 = e1 := e_mul_e_mul_e (by decide)
  have h121 : e1 * e2 * e1 = e1 := e_mul_e_mul_e (by decide)
  have r1 : e1 * (e0 * e1) = e1 := by rw [← mul_assoc, h101]
  have r2 : e1 * (e1 * e0) = δ • (e1 * e0) := by rw [← mul_assoc, h11, smul_mul_assoc]
  have r3 : e1 * (e1 * e2) = δ • (e1 * e2) := by rw [← mul_assoc, h11, smul_mul_assoc]
  have r4 : e1 * (e2 * e1) = e1 := by rw [← mul_assoc, h121]
  have r5 : e1 * (e0 * e2) = e1 * e0 * e2 := by simp [mul_assoc]
  have r6 : e1 * (e0 * e1 * e2) = e1 * e2 := by rw [← mul_assoc, ← mul_assoc, h101]
  have r7 : e1 * (e2 * e1 * e0) = e1 * e0 := by rw [← mul_assoc, ← mul_assoc, h121]
  have r8 : e1 * (e0 * e2 * e1) = e1 * e0 * e2 * e1 := by simp [mul_assoc]
  have r9 : e1 * (e1 * e0 * e2) = δ • (e1 * e0 * e2) := by
    rw [← mul_assoc, ← mul_assoc, h11, smul_mul_assoc, smul_mul_assoc]
  have r10 : e1 * (e1 * e0 * e2 * e1) = δ • (e1 * e0 * e2 * e1) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, h11, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  have c_e1 : (1 : K) - (q2 ^ 2 / q4) * δ + q2 / q4 + q2 / q4 = 0 := by
    field_simp [h4]; rw [hq4, hq3, hq2]; ring
  have c_e10 : -(q3 / q4) + (q2 / q4) * δ - 1 / q4 = 0 := by field_simp [h4]; rw [hq3, hq2]; ring
  have c_e102 : q2 ^ 3 / (q3 * q4) - (q2 ^ 2 / (q3 * q4)) * δ = 0 := by
    field_simp [h3, h4]; rw [hq2]; ring
  have c_e1021 : -(q2 ^ 2 / (q3 * q4)) + (q2 / (q3 * q4)) * δ = 0 := by
    field_simp [h3, h4]; rw [hq2]; ring
  unfold jw4Expansion
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
  rw [h11, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
  simp only [smul_smul]
  calc
    e1 - (q3 / q4) • (e1 * e0) - (q2 ^ 2 / q4 * δ) • e1 - (q3 / q4) • (e1 * e2) +
        (q2 / q4) • e1 + (q2 / q4 * δ) • (e1 * e0) + (q2 / q4 * δ) • (e1 * e2) +
        (q2 / q4) • e1 + (q2 ^ 3 / (q3 * q4)) • (e1 * e0 * e2) -
        (1 / q4) • (e1 * e2) - (1 / q4) • (e1 * e0) -
        (q2 ^ 2 / (q3 * q4)) • (e1 * e0 * e2 * e1) -
        (q2 ^ 2 / (q3 * q4) * δ) • (e1 * e0 * e2) +
        (q2 / (q3 * q4) * δ) • (e1 * e0 * e2 * e1)
      = (1 - (q2 ^ 2 / q4) * δ + q2 / q4 + q2 / q4) • e1
        + (-(q3 / q4) + (q2 / q4) * δ - 1 / q4) • (e1 * e0)
        + (-(q3 / q4) + (q2 / q4) * δ - 1 / q4) • (e1 * e2)
        + (q2 ^ 3 / (q3 * q4) - (q2 ^ 2 / (q3 * q4)) * δ) • (e1 * e0 * e2)
        + (-(q2 ^ 2 / (q3 * q4)) + (q2 / (q3 * q4)) * δ) • (e1 * e0 * e2 * e1) := by module
    _ = 0 := by rw [c_e1, c_e10, c_e102, c_e1021]; simp

private lemma e2_mul_jw4Expansion (δ : K)
    (h3 : TauCeti.qInt K δ 3 ≠ 0) (h4 : TauCeti.qInt K δ 4 ≠ 0) :
    e δ 2 * jw4Expansion δ = 0 := by
  set q2 := TauCeti.qInt K δ 2
  set q3 := TauCeti.qInt K δ 3
  set q4 := TauCeti.qInt K δ 4
  have hq2 : q2 = δ := TauCeti.qInt_two δ
  have hq3 : q3 = δ ^ 2 - 1 := TauCeti.qInt_three δ
  have hq4 : q4 = δ * q3 - δ := qInt_four_eq δ
  set e0 : TauCeti.TemperleyLieb K δ 4 := e δ 0
  set e1 : TauCeti.TemperleyLieb K δ 4 := e δ 1
  set e2 : TauCeti.TemperleyLieb K δ 4 := e δ 2
  have h22 : e2 * e2 = δ • e2 := e_mul_self 2
  have h212 : e2 * e1 * e2 = e2 := e_mul_e_mul_e (by decide)
  have h20 : e2 * e0 = e0 * e2 := tl4_e2_mul_e0 δ
  have r1 : e2 * (e0 * e1) = e0 * e2 * e1 := by rw [← mul_assoc, h20]
  have r2 : e2 * (e1 * e0) = e2 * e1 * e0 := by simp [mul_assoc]
  have r3 : e2 * (e1 * e2) = e2 := by rw [← mul_assoc, h212]
  have r4 : e2 * (e2 * e1) = δ • (e2 * e1) := by rw [← mul_assoc, h22, smul_mul_assoc]
  have r5 : e2 * (e0 * e2) = δ • (e0 * e2) := by
    rw [← mul_assoc, h20, mul_assoc, h22, mul_smul_comm]
  have r6 : e2 * (e2 * e1 * e0) = δ • (e2 * e1 * e0) := by
    rw [← mul_assoc, ← mul_assoc, h22, smul_mul_assoc, smul_mul_assoc]
  have r7 : e2 * (e0 * e2 * e1) = δ • (e0 * e2 * e1) := by
    rw [← mul_assoc, r5, smul_mul_assoc]
  have r8 : e2 * (e1 * e0 * e2 * e1) = e0 * e2 * e1 := by
    rw [← mul_assoc, tl4_e2_mul_e1_e0_e2]
  have c_e2 : (1 : K) - (q3 / q4) * δ + q2 / q4 = 0 := by field_simp [h4]; rw [hq4, hq2]; ring
  have c_e21 : -(q2 ^ 2 / q4) + (q2 / q4) * δ = 0 := by field_simp [h4]; rw [hq2]; ring
  have c_e02 : -(q3 / q4) + (q2 ^ 3 / (q3 * q4)) * δ - 1 / q4 - q2 ^ 2 / (q3 * q4) = 0 := by
    field_simp [h3, h4]; rw [hq3, hq2]; ring
  have c_e210 : q2 / q4 - (1 / q4) * δ = 0 := by field_simp [h4]; rw [hq2]; ring
  have c_e021 : q2 / q4 - (q2 ^ 2 / (q3 * q4)) * δ + q2 / (q3 * q4) = 0 := by
    field_simp [h3, h4]; rw [hq3, hq2]; ring
  unfold jw4Expansion
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
  rw [h20, h22, r1, r2, r3, r4, r5, tl4_e2_mul_e0_e1_e2, r6, r7, tl4_e2_mul_e1_e0_e2, r8]
  simp only [smul_smul]
  calc
    e2 - (q3 / q4) • (e0 * e2) - (q2 ^ 2 / q4) • (e2 * e1) - (q3 / q4 * δ) • e2 +
        (q2 / q4) • (e0 * e2 * e1) + (q2 / q4) • (e2 * e1 * e0) + (q2 / q4) • e2 +
        (q2 / q4 * δ) • (e2 * e1) + (q2 ^ 3 / (q3 * q4) * δ) • (e0 * e2) -
        (1 / q4) • (e0 * e2) - (1 / q4 * δ) • (e2 * e1 * e0) -
        (q2 ^ 2 / (q3 * q4) * δ) • (e0 * e2 * e1) -
        (q2 ^ 2 / (q3 * q4)) • (e0 * e2) + (q2 / (q3 * q4)) • (e0 * e2 * e1)
      = (1 - (q3 / q4) * δ + q2 / q4) • e2
        + (-(q2 ^ 2 / q4) + (q2 / q4) * δ) • (e2 * e1)
        + (-(q3 / q4) + (q2 ^ 3 / (q3 * q4)) * δ - 1 / q4 - q2 ^ 2 / (q3 * q4)) • (e0 * e2)
        + (q2 / q4 - (1 / q4) * δ) • (e2 * e1 * e0)
        + (q2 / q4 - (q2 ^ 2 / (q3 * q4)) * δ + q2 / (q3 * q4)) • (e0 * e2 * e1) := by module
    _ = 0 := by rw [c_e2, c_e21, c_e02, c_e210, c_e021]; simp

/-- Explicit 14-term closed-form expansion of the 4-strand Jones-Wenzl idempotent
`TauCeti.TemperleyLieb.jonesWenzl δ 4` in `TauCeti.TemperleyLieb K δ 4`, valid whenever
`[2]_δ, [3]_δ, [4]_δ` are nonzero. -/
theorem jonesWenzl_four_eq (δ : K)
    (h2 : TauCeti.qInt K δ 2 ≠ 0) (h3 : TauCeti.qInt K δ 3 ≠ 0) (h4 : TauCeti.qInt K δ 4 ≠ 0) :
    TauCeti.TemperleyLieb.jonesWenzl δ 4 =
      (1 : TauCeti.TemperleyLieb K δ 4)
      - (TauCeti.qInt K δ 3 / TauCeti.qInt K δ 4) • e δ 0
      - (TauCeti.qInt K δ 2 ^ 2 / TauCeti.qInt K δ 4) • e δ 1
      - (TauCeti.qInt K δ 3 / TauCeti.qInt K δ 4) • e δ 2
      + (TauCeti.qInt K δ 2 / TauCeti.qInt K δ 4) • (e δ 0 * e δ 1)
      + (TauCeti.qInt K δ 2 / TauCeti.qInt K δ 4) • (e δ 1 * e δ 0)
      + (TauCeti.qInt K δ 2 / TauCeti.qInt K δ 4) • (e δ 1 * e δ 2)
      + (TauCeti.qInt K δ 2 / TauCeti.qInt K δ 4) • (e δ 2 * e δ 1)
      + (TauCeti.qInt K δ 2 ^ 3 / (TauCeti.qInt K δ 3 * TauCeti.qInt K δ 4)) • (e δ 0 * e δ 2)
      - (1 / TauCeti.qInt K δ 4) • (e δ 0 * e δ 1 * e δ 2)
      - (1 / TauCeti.qInt K δ 4) • (e δ 2 * e δ 1 * e δ 0)
      - (TauCeti.qInt K δ 2 ^ 2 / (TauCeti.qInt K δ 3 * TauCeti.qInt K δ 4)) •
          (e δ 0 * e δ 2 * e δ 1)
      - (TauCeti.qInt K δ 2 ^ 2 / (TauCeti.qInt K δ 3 * TauCeti.qInt K δ 4)) •
          (e δ 1 * e δ 0 * e δ 2)
      + (TauCeti.qInt K δ 2 / (TauCeti.qInt K δ 3 * TauCeti.qInt K δ 4)) •
          (e δ 1 * e δ 0 * e δ 2 * e δ 1) := by
  have hu : ∀ k ∈ Finset.Icc 1 4, IsUnit (TauCeti.qInt K δ k) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk4⟩
    interval_cases k
    · rw [TauCeti.qInt_one]; exact isUnit_one
    · exact h2.isUnit
    · exact h3.isUnit
    · exact h4.isUnit
  symm
  -- Identify the right-hand side with `jw4Expansion δ`.
  change jw4Expansion δ = TauCeti.TemperleyLieb.jonesWenzl δ 4
  refine eq_jonesWenzl_of_e_mul_eq_zero hu ?_ ?_
  · simp [jw4Expansion, map_add, map_sub, map_smul, map_mul, map_one]
  · intro i
    fin_cases i
    · exact e0_mul_jw4Expansion δ h3 h4
    · exact e1_mul_jw4Expansion δ h3 h4
    · exact e2_mul_jw4Expansion δ h3 h4

end JonesWenzlFourExpansion

end Papers.arxiv_1302_5148
