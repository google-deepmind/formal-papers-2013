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

public import Papers.arxiv_1302_5148.Preliminaries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lopsided-Basis Reductions for the Matrix-Product Equations

In the unweighted lopsided basis `U(L) = (∏ i, √(dim(L.v i))) * T_circ(L)` introduced in
`GraphPlanarAlgebra.lean`, every lowest-weight cap equation is an unweighted sum equal to `0`
and 2-click rotation acts purely by multiplication by `ω` (with `ω^2 = 1`).

This module proves:
1. `satisfiesS2Block_lopsided`, which converts the `(p, q)` entry of the quadratic matrix
   equation `S^2 = (1 - r) S + r f^{(4)}` into a square-root-free equation in `U`.
2. Integer-coefficient reductions (valid for any `ω` with `ω^2 = 1`) of the 41 loops entering
   the 6 matrix-product components used in Sections 2 and 3 of arXiv:1302.5148v2 to the four
   coordinates `u0 = U(0123P, 0123P)`, `u1 = U(23P32, 23P32)`, `u2 = U(2323P, 23P3P)`, and
   `u3 = U(23P3P, 23P3P)`. The derivation is recorded as data and replayed by a small checker
   whose soundness is proved once (see "A certified table of loop reductions" below).
3. The resulting 6 explicit rational-function equations in `(q, r, ω, u0, u1, u2, u3)` for the
   components `(0123Q, 0123Q)`, `(23232, 23P32)`, `(2323P, 2323P)`, `(2323Q, 2323Q)`,
   `(2323P, 23P3P)`, and `(P323Q, P323Q)`.
-/

public section

namespace Papers.arxiv_1302_5148

section GeneralLopsidedS2

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]

/-- The `(p, q)` entry of `SatisfiesS2Block E r S a b` expressed in the lopsided basis
`U = S.toLopsided E.dim`. Every interior square root cancels cleanly. -/
theorem satisfiesS2Block_lopsided {δ r : ℝ} (E : PositiveEigenvector G δ) {S : GPA4 G}
    {a b : V} (hS2 : SatisfiesS2Block E r S a b) (p q : Path4 G a b) :
    ∑ γ : Path4 G a b,
      S.toLopsided E.dim (Loop8.ofPath4 p γ) * S.toLopsided E.dim (Loop8.ofPath4 γ q) /
        ((E.dim a * E.dim b * E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃ : ℝ) : ℂ) =
      ((1 - r : ℝ) : ℂ) * S.toLopsided E.dim (Loop8.ofPath4 p q) +
        (r : ℂ) * ((E.dim a * E.dim b *
          Real.sqrt (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ *
            E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃) : ℝ) : ℂ) *
          jw4Matrix E a b p q := by
  have hentry := congrArg (fun M ↦ M p q) hS2
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    GPA4.toMatrix_apply] at hentry
  let Wpq : ℝ := E.dim a * E.dim b *
    Real.sqrt (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ * E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃)
  have hmul := congrArg (fun z : ℂ ↦ (Wpq : ℂ) * z) hentry
  simp only [Finset.mul_sum, mul_add] at hmul
  rw [show (Wpq : ℂ) * (((1 - r : ℝ) : ℂ) * S (Loop8.ofPath4 p q)) =
      ((1 - r : ℝ) : ℂ) * S.toLopsided E.dim (Loop8.ofPath4 p q) by
    rw [GPA4.toLopsided_ofPath4 E.pos]; ring] at hmul
  rw [show (Wpq : ℂ) * ((r : ℂ) * jw4Matrix E a b p q) =
      (r : ℂ) * (Wpq : ℂ) * jw4Matrix E a b p q by ring] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [GPA4.toLopsided_ofPath4 E.pos S p γ, GPA4.toLopsided_ofPath4 E.pos S γ q]
  have hden_pos : 0 < E.dim a * E.dim b * E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃ := by
    have := E.pos a; have := E.pos b; have := E.pos γ.v₁; have := E.pos γ.v₂; have := E.pos γ.v₃
    positivity
  have hden_ne : ((E.dim a * E.dim b * E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos)
  have hWprod :
      (E.dim a * E.dim b *
        Real.sqrt (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ *
          E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃)) *
      (E.dim a * E.dim b *
        Real.sqrt (E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃ *
          E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃)) =
      Wpq * (E.dim a * E.dim b * E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃) := by
    have hp_pos : 0 < E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ := by
      have := E.pos p.v₁; have := E.pos p.v₂; have := E.pos p.v₃; positivity
    have hq_pos : 0 < E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃ := by
      have := E.pos q.v₁; have := E.pos q.v₂; have := E.pos q.v₃; positivity
    have hγ_pos : 0 < E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃ := by
      have := E.pos γ.v₁; have := E.pos γ.v₂; have := E.pos γ.v₃; positivity
    dsimp only [Wpq]
    have h1 : E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ * E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃ =
        (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃) * (E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃) := by ring
    have h2 : E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃ * E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃ =
        (E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃) * (E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃) := by ring
    have h3 : E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ * E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃ =
        (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃) * (E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃) := by ring
    rw [h1, h2, h3, Real.sqrt_mul (le_of_lt hp_pos), Real.sqrt_mul (le_of_lt hγ_pos),
      Real.sqrt_mul (le_of_lt hp_pos)]
    have hsq : Real.sqrt (E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃) *
        Real.sqrt (E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃) =
        E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃ := Real.mul_self_sqrt (le_of_lt hγ_pos)
    calc
      (E.dim a * E.dim b *
          (Real.sqrt (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃) *
            Real.sqrt (E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃))) *
        (E.dim a * E.dim b *
          (Real.sqrt (E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃) *
            Real.sqrt (E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃)))
          = E.dim a * E.dim b *
              (Real.sqrt (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃) *
                Real.sqrt (E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃)) *
              (E.dim a * E.dim b *
                (Real.sqrt (E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃) *
                  Real.sqrt (E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃))) := by ring
      _ = _ := by rw [hsq]; ring
  rw [div_eq_iff hden_ne]
  have hWprodC : (((E.dim a * E.dim b *
        Real.sqrt (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ *
          E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃)) : ℝ) : ℂ) *
      (((E.dim a * E.dim b *
        Real.sqrt (E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃ *
          E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃)) : ℝ) : ℂ) =
      (Wpq : ℂ) * ((E.dim a * E.dim b * E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hWprod]
  calc
    (((E.dim a * E.dim b *
        Real.sqrt (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ *
          E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃)) : ℝ) : ℂ) *
        S (Loop8.ofPath4 p γ) *
      ((((E.dim a * E.dim b *
        Real.sqrt (E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃ *
          E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃)) : ℝ) : ℂ) *
        S (Loop8.ofPath4 γ q))
      = ((((E.dim a * E.dim b *
          Real.sqrt (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ *
            E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃)) : ℝ) : ℂ) *
        (((E.dim a * E.dim b *
          Real.sqrt (E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃ *
            E.dim q.v₁ * E.dim q.v₂ * E.dim q.v₃)) : ℝ) : ℂ)) *
        (S (Loop8.ofPath4 p γ) * S (Loop8.ofPath4 γ q)) := by ring
    _ = _ := by rw [hWprodC]; ring

end GeneralLopsidedS2

/-! ### A certified table of loop reductions

Every loop entering the matrix products below is supported on the eight named vertices of `Γ`,
so it is a cyclic word of eight `Label`s. Rotation and the cap relations at the six vertices with
prescribed neighbourhoods express the lopsided coefficient of each such word as a linear form
`∑ⱼ (aⱼ + bⱼ ω) uⱼ` with integer coefficients in the four coordinates `u₀, …, u₃`.

Rather than deriving the reductions one tactic step at a time, we record the derivation as data
(`reductionSteps`): a list of words, each justified by a single rule (`Rule`) that refers only to
words earlier in the list. A small checker (`run`) replays the derivation and computes the linear
form of each word, and `run_sound` proves once and for all that the computed forms are correct.
The individual reductions are then read off the resulting table by kernel evaluation. -/

section Labels

/-- Labels for the eight named vertices `0, 1, 2, 3, P, Q, P', Q'` of `Γ`. -/
private inductive Label
  | v0 | v1 | v2 | v3 | P | Q | P' | Q'
  deriving DecidableEq

namespace Label

/-- The neighbours of a named vertex, for the six vertices whose neighbourhoods `Γ` prescribes.
The list is empty for `P'` and `Q'`, whose further neighbours are unconstrained. -/
private def nbrs : Label → List Label
  | v0 => [v1]
  | v1 => [v0, v2]
  | v2 => [v1, v3]
  | v3 => [v2, P, Q]
  | P => [v3, P']
  | Q => [v3, Q']
  | P' => []
  | Q' => []

/-- Adjacency among the named vertices of `Γ`. -/
private def adj (a b : Label) : Bool := a.nbrs.contains b || b.nbrs.contains a

private lemma nbrs_nodup (a : Label) : a.nbrs.Nodup := by cases a <;> decide

variable {V : Type*} {G : SimpleGraph V} (B : BeginsLikeGamma G)

/-- The vertex of `G` carrying a given label. -/
private def toV : Label → V
  | v0 => B.v0
  | v1 => B.v1
  | v2 => B.v2
  | v3 => B.v3
  | P => B.vP
  | Q => B.vQ
  | P' => B.vP'
  | Q' => B.vQ'

private lemma adj_toV {a b : Label} (h : a.adj b = true) : G.Adj (a.toV B) (b.toV B) := by
  revert h
  cases a <;> cases b <;>
    first
    | exact fun h ↦ absurd h (by decide)
    | exact fun _ ↦ B.adj_01 | exact fun _ ↦ B.adj_10 | exact fun _ ↦ B.adj_12
    | exact fun _ ↦ B.adj_21 | exact fun _ ↦ B.adj_23 | exact fun _ ↦ B.adj_32
    | exact fun _ ↦ B.adj_3P | exact fun _ ↦ B.adj_P3 | exact fun _ ↦ B.adj_3Q
    | exact fun _ ↦ B.adj_Q3 | exact fun _ ↦ B.adj_PP' | exact fun _ ↦ B.adj_P'P
    | exact fun _ ↦ B.adj_QQ' | exact fun _ ↦ B.adj_Q'Q

end Label

open Label

/-- A cyclic word of eight labels: a candidate loop of length 8 on the named vertices of `Γ`,
read from the base point. -/
private structure Word where
  (x0 x1 x2 x3 x4 x5 x6 x7 : Label)
  deriving DecidableEq

namespace Word

/-- The label at a given position. -/
private def get (w : Word) : Fin 8 → Label
  | 0 => w.x0
  | 1 => w.x1
  | 2 => w.x2
  | 3 => w.x3
  | 4 => w.x4
  | 5 => w.x5
  | 6 => w.x6
  | 7 => w.x7

/-- Replace the label at position `i`. -/
private def set (w : Word) (i : Fin 8) (x : Label) : Word :=
  match i with
  | 0 => { w with x0 := x }
  | 1 => { w with x1 := x }
  | 2 => { w with x2 := x }
  | 3 => { w with x3 := x }
  | 4 => { w with x4 := x }
  | 5 => { w with x5 := x }
  | 6 => { w with x6 := x }
  | 7 => { w with x7 := x }

/-- The 2-click rotation of a word, matching `Loop8.rot`. -/
private def rot (w : Word) : Word := ⟨w.x2, w.x3, w.x4, w.x5, w.x6, w.x7, w.x0, w.x1⟩

/-- The inverse of `Word.rot`. -/
private def unrot (w : Word) : Word := ⟨w.x6, w.x7, w.x0, w.x1, w.x2, w.x3, w.x4, w.x5⟩

/-- Whether consecutive labels (cyclically) are adjacent in `Γ`. -/
private def isLoop (w : Word) : Bool :=
  adj w.x0 w.x1 && adj w.x1 w.x2 && adj w.x2 w.x3 && adj w.x3 w.x4 &&
    adj w.x4 w.x5 && adj w.x5 w.x6 && adj w.x6 w.x7 && adj w.x7 w.x0

private lemma get_set (w : Word) (i : Fin 8) (x : Label) :
    (w.set i x).get = Function.update w.get i x := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

private lemma set_get (w : Word) (i : Fin 8) : w.set i (w.get i) = w := by
  fin_cases i <;> rfl

private lemma get_rot (w : Word) (j : Fin 8) : w.rot.get j = w.get (j + 2) := by
  fin_cases j <;> rfl

private lemma rot_unrot (w : Word) : w.unrot.rot = w := rfl

variable {V : Type*} {G : SimpleGraph V} (B : BeginsLikeGamma G)

private lemma adj_of_isLoop {w : Word} (hw : w.isLoop = true) (j : Fin 8) :
    G.Adj ((w.get j).toV B) ((w.get (j + 1)).toV B) := by
  simp only [isLoop, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hw
  fin_cases j
  exacts [adj_toV B h0, adj_toV B h1, adj_toV B h2, adj_toV B h3, adj_toV B h4, adj_toV B h5,
    adj_toV B h6, adj_toV B h7]

/-- The loop in `G` spelled by a word. -/
private def toLoop (w : Word) (hw : w.isLoop = true) : Loop8 G :=
  ⟨fun j ↦ (w.get j).toV B, adj_of_isLoop B hw⟩

end Word

end Labels

section Coefficients

open Label

variable {V : Type*} {G : SimpleGraph V}

/-- The lopsided coefficients of a 4-box, extended by zero to sequences of eight vertices that are
not loops. This lets the cap relation be stated without carrying adjacency proofs. -/
private noncomputable def lopsidedOfFn (dim : V → ℝ) (S : GPA4 G) (v : Fin 8 → V) : ℂ :=
  open Classical in if h : ∀ i, G.Adj (v i) (v (i + 1)) then S.toLopsided dim ⟨v, h⟩ else 0

private lemma lopsidedOfFn_v (dim : V → ℝ) (S : GPA4 G) (L : Loop8 G) :
    lopsidedOfFn dim S L.v = S.toLopsided dim L := by
  rw [lopsidedOfFn]
  split_ifs with h
  · rfl
  · exact absurd L.adj h

private lemma lopsidedOfFn_rot {dim : V → ℝ} {ω : ℂ} {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector dim ω) (L : Loop8 G) :
    lopsidedOfFn dim S (fun j ↦ L.v (j + 2)) = ω * lopsidedOfFn dim S L.v := by
  have hv : (fun j ↦ L.v (j + 2)) = L.rot.v := funext fun j ↦ (L.rot_v j).symm
  rw [hv, lopsidedOfFn_v, lopsidedOfFn_v, S.toLopsided_rot hrot]

private lemma lopsidedOfFn_cap [∀ v, Fintype (G.neighborSet v)] {dim : V → ℝ} {S : GPA4 G}
    (hlw : S.IsLowestWeight dim) (L : Loop8 G) (i : Fin 8) (a : V)
    (hprev : L.v (i - 1) = a) (hnext : L.v (i + 1) = a) :
    ∑ β : G.neighborSet a, lopsidedOfFn dim S (Function.update L.v i β.val) = 0 := by
  subst hprev
  rw [← S.toLopsided_cap (hlw.at i) L hnext.symm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← lopsidedOfFn_v]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Loop8.replaceAt_v_self]
  · rw [Function.update_of_ne hj, Loop8.replaceAt_v_ne _ _ _ hj]

variable (B : BeginsLikeGamma G) (dim : V → ℝ) (S : GPA4 G)

/-- The lopsided coefficient of `S` at the loop spelled by a word (zero if it is not a loop). -/
private noncomputable def coeff (w : Word) : ℂ := lopsidedOfFn dim S fun j ↦ (w.get j).toV B

variable {dim S}

private lemma coeff_eq_of_v {L : Loop8 G} {w : Word} (hv : L.v = fun j ↦ (w.get j).toV B) :
    coeff B dim S w = S.toLopsided dim L := by
  rw [coeff, ← hv, lopsidedOfFn_v]

/-- Rotation relation on words. -/
private lemma coeff_rot {ω : ℂ} (hrot : S.IsRotationalEigenvector dim ω) {w : Word}
    (hw : w.isLoop = true) : coeff B dim S w.rot = ω * coeff B dim S w := by
  have h := lopsidedOfFn_rot hrot (w.toLoop B hw)
  simpa only [coeff, Word.get_rot, Word.toLoop] using h

/-- Cap relation on words: if positions `i - 1` and `i + 1` of a loop carry the same label, then
the coefficients of the words obtained by placing each of its neighbours at position `i` sum to
zero. -/
private lemma coeff_cap [∀ v, Fintype (G.neighborSet v)] (hlw : S.IsLowestWeight dim) {w : Word}
    (hw : w.isLoop = true) (i : Fin 8) (h : w.get (i + 1) = w.get (i - 1)) :
    ((w.get (i - 1)).nbrs.map fun x ↦ coeff B dim S (w.set i x)).sum = 0 := by
  have key (x : Label) : coeff B dim S (w.set i x) =
      lopsidedOfFn dim S (Function.update (w.toLoop B hw).v i (x.toV B)) := by
    rw [coeff, Word.get_set]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      rfl
  have hcap (a : Label) (ha : w.get (i - 1) = a) :=
    lopsidedOfFn_cap hlw (w.toLoop B hw) i (a.toV B) (congrArg (toV B) ha)
      (congrArg (toV B) (h.trans ha))
  simp only [key]
  cases ha : w.get (i - 1) with
  | v0 =>
    have h' := (B.sum_neighborSet_v0 _).symm.trans (hcap _ ha)
    simp only [nbrs, toV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h' ⊢
    linear_combination h'
  | v1 =>
    have h' := (B.sum_neighborSet_v1 _).symm.trans (hcap _ ha)
    simp only [nbrs, toV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h' ⊢
    linear_combination h'
  | v2 =>
    have h' := (B.sum_neighborSet_v2 _).symm.trans (hcap _ ha)
    simp only [nbrs, toV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h' ⊢
    linear_combination h'
  | v3 =>
    have h' := (B.sum_neighborSet_v3 _).symm.trans (hcap _ ha)
    simp only [nbrs, toV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h' ⊢
    linear_combination h'
  | P =>
    have h' := (B.sum_neighborSet_vP _).symm.trans (hcap _ ha)
    simp only [nbrs, toV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h' ⊢
    linear_combination h'
  | Q =>
    have h' := (B.sum_neighborSet_vQ _).symm.trans (hcap _ ha)
    simp only [nbrs, toV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h' ⊢
    linear_combination h'
  | P' => rfl
  | Q' => rfl

end Coefficients

section Checker

open Label

/-- A linear form `(a₀ + b₀ ω) u₀ + ⋯ + (a₃ + b₃ ω) u₃` with integer coefficients, stored as the
four pairs `(aⱼ, bⱼ)`. -/
private structure Form where
  (c0 c1 c2 c3 : ℤ × ℤ)
  deriving DecidableEq

namespace Form

/-- The value of a linear form at `ω` and the coordinates `u₀, …, u₃`. -/
private def eval (f : Form) (ω u0 u1 u2 u3 : ℂ) : ℂ :=
  (f.c0.fst + f.c0.snd * ω) * u0 + (f.c1.fst + f.c1.snd * ω) * u1 +
    (f.c2.fst + f.c2.snd * ω) * u2 + (f.c3.fst + f.c3.snd * ω) * u3

private def zero : Form := ⟨(0, 0), (0, 0), (0, 0), (0, 0)⟩

/-- The coordinate form `uⱼ`. -/
private def unit : Fin 4 → Form
  | 0 => ⟨(1, 0), (0, 0), (0, 0), (0, 0)⟩
  | 1 => ⟨(0, 0), (1, 0), (0, 0), (0, 0)⟩
  | 2 => ⟨(0, 0), (0, 0), (1, 0), (0, 0)⟩
  | 3 => ⟨(0, 0), (0, 0), (0, 0), (1, 0)⟩

private def add (f g : Form) : Form :=
  ⟨(f.c0.fst + g.c0.fst, f.c0.snd + g.c0.snd), (f.c1.fst + g.c1.fst, f.c1.snd + g.c1.snd),
    (f.c2.fst + g.c2.fst, f.c2.snd + g.c2.snd), (f.c3.fst + g.c3.fst, f.c3.snd + g.c3.snd)⟩

private def neg (f : Form) : Form :=
  ⟨(-f.c0.fst, -f.c0.snd), (-f.c1.fst, -f.c1.snd), (-f.c2.fst, -f.c2.snd),
    (-f.c3.fst, -f.c3.snd)⟩

/-- Multiplication by `ω`, using `ω ^ 2 = 1`. -/
private def mulOmega (f : Form) : Form := ⟨f.c0.swap, f.c1.swap, f.c2.swap, f.c3.swap⟩

variable (ω u0 u1 u2 u3 : ℂ)

private lemma eval_zero : zero.eval ω u0 u1 u2 u3 = 0 := by
  simp only [eval, zero]
  push_cast
  ring

private lemma eval_add (f g : Form) :
    (f.add g).eval ω u0 u1 u2 u3 = f.eval ω u0 u1 u2 u3 + g.eval ω u0 u1 u2 u3 := by
  simp only [eval, add]
  push_cast
  ring

private lemma eval_neg (f : Form) : f.neg.eval ω u0 u1 u2 u3 = -f.eval ω u0 u1 u2 u3 := by
  simp only [eval, neg]
  push_cast
  ring

variable {ω} in
private lemma eval_mulOmega (hω : ω ^ 2 = 1) (f : Form) :
    f.mulOmega.eval ω u0 u1 u2 u3 = ω * f.eval ω u0 u1 u2 u3 := by
  simp only [eval, mulOmega, Prod.fst_swap, Prod.snd_swap]
  linear_combination
    (-(f.c0.snd * u0 + f.c1.snd * u1 + f.c2.snd * u2 + f.c3.snd * u3 : ℂ)) * hω

end Form

/-- The justification for one step of the derivation. -/
private inductive Rule
  /-- The word is the `j`-th coordinate loop. -/
  | basis (j : Fin 4)
  /-- Cap relation at position `i`: the coefficient is minus the sum of the coefficients of the
  words with a different neighbour at position `i`, all of which occur earlier. -/
  | cap (i : Fin 8)
  /-- The word is the rotation of an earlier word. -/
  | rot
  /-- The rotation of the word is an earlier word. -/
  | unrot

/-- The four coordinate loops `(0123P, 0123P)`, `(23P32, 23P32)`, `(2323P, 23P3P)` and
`(23P3P, 23P3P)`. -/
private def basisWord : Fin 4 → Word
  | 0 => ⟨v0, v1, v2, v3, P, v3, v2, v1⟩
  | 1 => ⟨v2, v3, P, v3, v2, v3, P, v3⟩
  | 2 => ⟨v2, v3, v2, v3, P, v3, P, v3⟩
  | 3 => ⟨v2, v3, P, v3, P, v3, P, v3⟩

/-- A table of words with their linear forms, most recent first. -/
private abbrev Table := List (Word × Form)

/-- Look up the linear form recorded for a word. -/
private def Table.find : Table → Word → Option Form
  | [], _ => none
  | (w', f) :: T, w => if w' = w then some f else Table.find T w

/-- The sum of the recorded forms of the words `w.set i x`, for `x` in the list other than the
label already at position `i`. -/
private def capSum (T : Table) (w : Word) (i : Fin 8) : List Label → Option Form
  | [] => some Form.zero
  | x :: xs =>
    if x = w.get i then capSum T w i xs
    else
      match T.find (w.set i x), capSum T w i xs with
      | some f, some g => some (f.add g)
      | _, _ => none

/-- The linear form of `w` obtained by applying a rule to the table so far, if the rule applies. -/
private def step (T : Table) (w : Word) : Rule → Option Form
  | .basis j => if basisWord j = w then some (Form.unit j) else none
  | .cap i =>
    if w.get (i + 1) = w.get (i - 1) ∧ w.get i ∈ (w.get (i - 1)).nbrs then
      (capSum T w i (w.get (i - 1)).nbrs).map Form.neg
    else none
  | .rot => (T.find w.unrot).map Form.mulOmega
  | .unrot => (T.find w.rot).map Form.mulOmega

/-- Replay a derivation, extending the table one word at a time. -/
private def run : Table → List (Word × Rule) → Option Table
  | T, [] => some T
  | T, (w, r) :: rest =>
    match w.isLoop, step T w r with
    | true, some f => run ((w, f) :: T) rest
    | _, _ => none

variable {V : Type*} {G : SimpleGraph V} (B : BeginsLikeGamma G) (dim : V → ℝ) (S : GPA4 G)
  (ω u0 u1 u2 u3 : ℂ)

/-- A table is correct if every word in it is a loop whose lopsided coefficient is the value of
the recorded form. -/
private def Table.Correct (T : Table) : Prop :=
  ∀ w f, T.find w = some f → w.isLoop = true ∧ coeff B dim S w = f.eval ω u0 u1 u2 u3

variable {B dim S ω u0 u1 u2 u3}

private lemma Table.Correct.cons {T : Table} (hT : T.Correct B dim S ω u0 u1 u2 u3) {w : Word}
    {f : Form} (hw : w.isLoop = true) (hf : coeff B dim S w = f.eval ω u0 u1 u2 u3) :
    Table.Correct B dim S ω u0 u1 u2 u3 ((w, f) :: T) := by
  intro w' f' h
  rw [Table.find] at h
  split_ifs at h with hww
  · obtain rfl := Option.some.inj h
    exact hww ▸ ⟨hw, hf⟩
  · exact hT w' f' h

private lemma capSum_sound {T : Table} (hT : T.Correct B dim S ω u0 u1 u2 u3) (w : Word)
    (i : Fin 8) (l : List Label) {g : Form} (hg : capSum T w i l = some g) :
    (l.map fun x ↦ if x = w.get i then 0 else coeff B dim S (w.set i x)).sum =
      g.eval ω u0 u1 u2 u3 := by
  induction l generalizing g with
  | nil =>
    obtain rfl := Option.some.inj hg
    rw [List.map_nil, List.sum_nil, Form.eval_zero]
  | cons x xs ih =>
    rw [capSum] at hg
    rw [List.map_cons, List.sum_cons]
    split_ifs at hg with hx
    · rw [ite_eq_left hx, zero_add, ih hg]
    · split at hg
      · next f g' hf hg' =>
        obtain rfl := Option.some.inj hg
        rw [ite_eq_right hx, Form.eval_add, (hT _ _ hf).right, ih hg']
      · exact absurd hg (by simp)

private lemma sum_map_ite_eq (l : List Label) (hl : l.Nodup) {y : Label} (hy : y ∈ l) (c : ℂ) :
    (l.map fun x ↦ if x = y then c else 0).sum = c := by
  induction l with
  | nil => simp at hy
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hy with hyx | hy'
    · have hzero : (xs.map fun x ↦ if x = y then c else 0).sum = 0 := by
        refine List.sum_eq_zero fun z hz ↦ ?_
        obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hz
        exact ite_eq_right fun h : x' = y ↦ hl.left (by rw [← hyx, ← h]; exact hx')
      rw [ite_eq_left hyx.symm, hzero, add_zero]
    · rw [ite_eq_right fun h : x = y ↦ hl.left (by rw [h]; exact hy'), zero_add,
        ih hl.right hy']

/-- Each rule computes the correct linear form, given a correct table. -/
private lemma step_sound [∀ v, Fintype (G.neighborSet v)] (hω : ω ^ 2 = 1)
    (hrot : S.IsRotationalEigenvector dim ω) (hlw : S.IsLowestWeight dim)
    (hu : ∀ j, coeff B dim S (basisWord j) = (Form.unit j).eval ω u0 u1 u2 u3)
    {T : Table} (hT : T.Correct B dim S ω u0 u1 u2 u3) {w : Word} (hw : w.isLoop = true)
    {r : Rule} {f : Form} (hf : step T w r = some f) :
    coeff B dim S w = f.eval ω u0 u1 u2 u3 := by
  cases r with
  | basis j =>
    rw [step] at hf
    split_ifs at hf with hj
    obtain rfl := Option.some.inj hf
    exact hj ▸ hu j
  | cap i =>
    rw [step] at hf
    split_ifs at hf with hi
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hf
    have hrel := coeff_cap B hlw hw i hi.left
    have hsplit : ((w.get (i - 1)).nbrs.map fun x ↦ coeff B dim S (w.set i x)).sum =
        ((w.get (i - 1)).nbrs.map fun x ↦ if x = w.get i then coeff B dim S w else 0).sum +
        ((w.get (i - 1)).nbrs.map fun x ↦
          if x = w.get i then 0 else coeff B dim S (w.set i x)).sum := by
      rw [← List.sum_map_add]
      congr 2
      funext x
      split_ifs with hx
      · rw [hx, Word.set_get, add_zero]
      · rw [zero_add]
    rw [hsplit, sum_map_ite_eq _ (nbrs_nodup _) hi.right, capSum_sound hT w i _ hg] at hrel
    rw [Form.eval_neg]
    linear_combination hrel
  | rot =>
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨hloop, hval⟩ := hT _ _ hg
    rw [Form.eval_mulOmega _ _ _ _ hω, ← hval, ← coeff_rot B hrot hloop, Word.rot_unrot]
  | unrot =>
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hf
    have h1 := coeff_rot B hrot hw
    have h2 := (hT _ _ hg).right
    rw [Form.eval_mulOmega _ _ _ _ hω]
    linear_combination (-coeff B dim S w) * hω - ω * h1 + ω * h2

/-- Replaying a derivation from a correct table yields a correct table. -/
private lemma run_sound [∀ v, Fintype (G.neighborSet v)] (hω : ω ^ 2 = 1)
    (hrot : S.IsRotationalEigenvector dim ω) (hlw : S.IsLowestWeight dim)
    (hu : ∀ j, coeff B dim S (basisWord j) = (Form.unit j).eval ω u0 u1 u2 u3)
    (steps : List (Word × Rule)) {T T' : Table} (hT : T.Correct B dim S ω u0 u1 u2 u3)
    (h : run T steps = some T') : T'.Correct B dim S ω u0 u1 u2 u3 := by
  induction steps generalizing T with
  | nil =>
    obtain rfl := Option.some.inj h
    exact hT
  | cons s rest ih =>
    obtain ⟨w, r⟩ := s
    rw [run] at h
    split at h
    · next f hw hf => exact ih (hT.cons hw (step_sound hω hrot hlw hu hT hw hf)) h
    · exact absurd h (by simp)

/-- The derivation of all loop reductions used below. Each word is listed with the rule that
computes its coefficient from the words above it. -/
private def reductionSteps : List (Word × Rule) := [
  -- Loops confined to the arm `0 - 1 - 2 - 3` vanish.
  (⟨v0, v1, v0, v1, v2, v1, v2, v1⟩, .cap 1),
  (⟨v0, v1, v2, v1, v2, v1, v2, v1⟩, .cap 2),
  (⟨v2, v1, v2, v1, v2, v1, v2, v1⟩, .cap 0),
  (⟨v2, v1, v2, v1, v2, v1, v2, v3⟩, .cap 7),
  (⟨v2, v1, v2, v1, v2, v3, v2, v3⟩, .cap 5),
  (⟨v2, v1, v2, v3, v2, v3, v2, v3⟩, .cap 3),
  (⟨v2, v3, v2, v3, v2, v3, v2, v3⟩, .cap 1),
  (⟨v2, v1, v2, v3, v2, v3, v2, v1⟩, .cap 7),
  (⟨v0, v1, v2, v3, v2, v3, v2, v1⟩, .cap 0),
  (⟨v2, v3, v2, v3, v2, v1, v0, v1⟩, .rot),
  (⟨v2, v3, v2, v3, v2, v1, v2, v1⟩, .rot),
  (⟨v2, v3, v2, v3, v2, v3, v2, v1⟩, .rot),
  (⟨v2, v3, v2, v3, v2, v1, v2, v3⟩, .rot),
  -- Loops visiting `P` or `Q` once are multiples of `u₀`.
  (⟨v0, v1, v2, v3, P, v3, v2, v1⟩, .basis 0),
  (⟨v0, v1, v2, v3, Q, v3, v2, v1⟩, .cap 4),
  (⟨v2, v3, P, v3, v2, v1, v0, v1⟩, .rot),
  (⟨P, v3, v2, v1, v0, v1, v2, v3⟩, .rot),
  (⟨v2, v1, v0, v1, v2, v3, P, v3⟩, .rot),
  (⟨v2, v1, v2, v1, v2, v3, P, v3⟩, .cap 2),
  (⟨v2, v1, v2, v3, v2, v3, P, v3⟩, .cap 3),
  (⟨v2, v3, v2, v3, v2, v3, P, v3⟩, .cap 1),
  (⟨v2, v3, v2, v3, v2, v3, Q, v3⟩, .cap 6),
  (⟨v2, v1, v2, v3, P, v3, v2, v1⟩, .cap 0),
  (⟨v2, v3, v2, v3, P, v3, v2, v1⟩, .cap 1),
  (⟨v2, v3, v2, v3, P, v3, v2, v3⟩, .cap 7),
  (⟨v2, v1, v2, v3, P, v3, v2, v3⟩, .cap 1),
  (⟨v2, v1, v2, v3, Q, v3, v2, v1⟩, .cap 0),
  (⟨v2, v3, v2, v3, Q, v3, v2, v1⟩, .cap 1),
  (⟨v2, v3, v2, v3, Q, v3, v2, v3⟩, .cap 7),
  (⟨v2, v1, v2, v3, Q, v3, v2, v3⟩, .cap 1),
  -- Loops reducing to `u₀` and `u₁`.
  (⟨v2, v3, P, v3, v2, v3, P, v3⟩, .basis 1),
  (⟨v2, v3, Q, v3, v2, v3, P, v3⟩, .cap 2),
  (⟨P, v3, v2, v3, Q, v3, v2, v3⟩, .unrot),
  -- Loops reducing to `u₀` and `u₂`.
  (⟨v2, v3, v2, v3, P, v3, P, v3⟩, .basis 2),
  (⟨v2, v1, v2, v3, P, v3, P, v3⟩, .cap 1),
  (⟨v2, v3, v2, v3, P, P', P, v3⟩, .cap 5),
  (⟨v2, v3, v2, v3, P, v3, Q, v3⟩, .cap 6),
  (⟨v2, v3, P, v3, P, v3, v2, v3⟩, .rot),
  (⟨v2, v3, P, P', P, v3, v2, v3⟩, .cap 3),
  (⟨v2, v3, P, v3, Q, v3, v2, v3⟩, .rot),
  (⟨v2, v3, Q, v3, P, v3, v2, v3⟩, .cap 2),
  (⟨v2, v3, v2, v3, Q, v3, P, v3⟩, .unrot),
  (⟨v2, v3, v2, v3, Q, v3, Q, v3⟩, .cap 6),
  (⟨v2, v3, v2, v3, Q, Q', Q, v3⟩, .cap 5),
  (⟨v2, v3, Q, v3, Q, v3, v2, v3⟩, .rot),
  (⟨v2, v3, Q, Q', Q, v3, v2, v3⟩, .cap 3),
  -- Loops involving `u₃`.
  (⟨v2, v3, P, v3, P, v3, P, v3⟩, .basis 3),
  (⟨v2, v3, P, P', P, v3, P, v3⟩, .cap 3),
  (⟨v2, v3, Q, v3, P, v3, P, v3⟩, .cap 2),
  (⟨P, v3, v2, v3, Q, v3, P, v3⟩, .unrot),
  (⟨P, v3, v2, v3, Q, v3, P, P'⟩, .cap 7),
  (⟨P, v3, v2, v3, Q, v3, Q, v3⟩, .cap 6),
  (⟨P, v3, v2, v3, Q, Q', Q, v3⟩, .cap 5),
  (⟨v2, v3, P, v3, P, v3, Q, v3⟩, .cap 6),
  (⟨P, v3, P, v3, Q, v3, v2, v3⟩, .rot),
  (⟨P, P', P, v3, Q, v3, v2, v3⟩, .cap 1),
  (⟨P, v3, Q, v3, Q, v3, v2, v3⟩, .cap 2),
  (⟨P, v3, Q, Q', Q, v3, v2, v3⟩, .cap 3)]

/-- The table of linear forms computed by replaying `reductionSteps`. -/
private def reductionTable : Table := (run [] reductionSteps).getD []

private lemma reductionTable_correct [∀ v, Fintype (G.neighborSet v)] (hω : ω ^ 2 = 1)
    (hrot : S.IsRotationalEigenvector dim ω) (hlw : S.IsLowestWeight dim)
    (hu : ∀ j, coeff B dim S (basisWord j) = (Form.unit j).eval ω u0 u1 u2 u3) :
    reductionTable.Correct B dim S ω u0 u1 u2 u3 := by
  have hnil : Table.Correct B dim S ω u0 u1 u2 u3 [] := fun _ _ h ↦ absurd h (by simp [Table.find])
  rw [reductionTable]
  cases h : run [] reductionSteps with
  | none => exact hnil
  | some T => exact run_sound hω hrot hlw hu _ hnil h

end Checker

section ReductionTable

open Label

variable {V : Type*} {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]

/-- Identify the loop of a pair of named paths with the loop spelled by a word. -/
local macro "loop_eq_word" : tactic =>
  `(tactic| (funext j; fin_cases j; exacts [Loop8.ofPath4_v_0 _ _, Loop8.ofPath4_v_1 _ _,
    Loop8.ofPath4_v_2 _ _, Loop8.ofPath4_v_3 _ _, Loop8.ofPath4_v_4 _ _, Loop8.ofPath4_v_5 _ _,
    Loop8.ofPath4_v_6 _ _, Loop8.ofPath4_v_7 _ _]))

/-- Evaluate a literal linear form. -/
local macro "eval_form" : tactic => `(tactic| (simp only [Form.eval]; push_cast; ring))

/-- The 41 loop reductions entering the six matrix-product equations, valid for any `ω` with
`ω ^ 2 = 1`, in terms of the coordinates `u0 = U(0123P, 0123P)`, `u1 = U(23P32, 23P32)`,
`u2 = U(2323P, 23P3P)` and `u3 = U(23P3P, 23P3P)`. -/
private structure LopsidedTable (B : BeginsLikeGamma G) (dim : V → ℝ) (ω : ℂ) (S : GPA4 G)
    (u0 u1 u2 u3 : ℂ) : Prop where
  h_0123Q_0123Q : S.toLopsided dim (Loop8.ofPath4 B.p0123Q B.p0123Q) = -u0
  h_23232_21012 : S.toLopsided dim (Loop8.ofPath4 B.p23232 B.p21012) = 0
  h_23232_21212 : S.toLopsided dim (Loop8.ofPath4 B.p23232 B.p21212) = 0
  h_23232_21232 : S.toLopsided dim (Loop8.ofPath4 B.p23232 B.p21232) = 0
  h_23232_23212 : S.toLopsided dim (Loop8.ofPath4 B.p23232 B.p23212) = 0
  h_23232_23232 : S.toLopsided dim (Loop8.ofPath4 B.p23232 B.p23232) = 0
  h_23232_23P32 : S.toLopsided dim (Loop8.ofPath4 B.p23232 B.p23P32) = -ω * u0
  h_23232_23Q32 : S.toLopsided dim (Loop8.ofPath4 B.p23232 B.p23Q32) = ω * u0
  h_23P32_23P32 : S.toLopsided dim (Loop8.ofPath4 B.p23P32 B.p23P32) = u1
  h_23Q32_23P32 : S.toLopsided dim (Loop8.ofPath4 B.p23Q32 B.p23P32) = ω * u0 - u1
  h_2323P_2123P : S.toLopsided dim (Loop8.ofPath4 B.p2323P B.p2123P) = u0
  h_2123P_2323P : S.toLopsided dim (Loop8.ofPath4 B.p2123P B.p2323P) = u0
  h_2323P_2323P : S.toLopsided dim (Loop8.ofPath4 B.p2323P B.p2323P) = -u0
  h_2323P_23P3P : S.toLopsided dim (Loop8.ofPath4 B.p2323P B.p23P3P) = u2
  h_23P3P_2323P : S.toLopsided dim (Loop8.ofPath4 B.p23P3P B.p2323P) = ω * u2
  h_2323P_23Q3P : S.toLopsided dim (Loop8.ofPath4 B.p2323P B.p23Q3P) = u0 - u2
  h_23Q3P_2323P : S.toLopsided dim (Loop8.ofPath4 B.p23Q3P B.p2323P) = u0 - ω * u2
  h_2323P_23PP'P : S.toLopsided dim (Loop8.ofPath4 B.p2323P B.p23PP'P) = -u2
  h_23PP'P_2323P : S.toLopsided dim (Loop8.ofPath4 B.p23PP'P B.p2323P) = -ω * u2
  h_2123P_23P3P : S.toLopsided dim (Loop8.ofPath4 B.p2123P B.p23P3P) = -u2
  h_23P3P_23P3P : S.toLopsided dim (Loop8.ofPath4 B.p23P3P B.p23P3P) = u3
  h_23Q3P_23P3P : S.toLopsided dim (Loop8.ofPath4 B.p23Q3P B.p23P3P) = -u2 - u3
  h_23PP'P_23P3P : S.toLopsided dim (Loop8.ofPath4 B.p23PP'P B.p23P3P) = -u3
  h_2323Q_2123Q : S.toLopsided dim (Loop8.ofPath4 B.p2323Q B.p2123Q) = -u0
  h_2123Q_2323Q : S.toLopsided dim (Loop8.ofPath4 B.p2123Q B.p2323Q) = -u0
  h_2323Q_2323Q : S.toLopsided dim (Loop8.ofPath4 B.p2323Q B.p2323Q) = u0
  h_2323Q_23P3Q : S.toLopsided dim (Loop8.ofPath4 B.p2323Q B.p23P3Q) = ω * u0 - u2
  h_23P3Q_2323Q : S.toLopsided dim (Loop8.ofPath4 B.p23P3Q B.p2323Q) = ω * (u0 - u2)
  h_2323Q_23Q3Q : S.toLopsided dim (Loop8.ofPath4 B.p2323Q B.p23Q3Q) = -(1 + ω) * u0 + u2
  h_23Q3Q_2323Q : S.toLopsided dim (Loop8.ofPath4 B.p23Q3Q B.p2323Q) = -(1 + ω) * u0 + ω * u2
  h_2323Q_23QQ'Q : S.toLopsided dim (Loop8.ofPath4 B.p2323Q B.p23QQ'Q) = (1 + ω) * u0 - u2
  h_23QQ'Q_2323Q : S.toLopsided dim (Loop8.ofPath4 B.p23QQ'Q B.p2323Q) = (1 + ω) * u0 - ω * u2
  h_P323Q_P323Q : S.toLopsided dim (Loop8.ofPath4 B.pP323Q B.pP323Q) = u0 - ω * u1
  h_P323Q_P3P3Q : S.toLopsided dim (Loop8.ofPath4 B.pP323Q B.pP3P3Q) = -ω * u2 - ω * u3
  h_P3P3Q_P323Q : S.toLopsided dim (Loop8.ofPath4 B.pP3P3Q B.pP323Q) = -u2 - ω * u3
  h_P323Q_P3Q3Q : S.toLopsided dim (Loop8.ofPath4 B.pP323Q B.pP3Q3Q) =
    -u0 + ω * u1 + ω * u2 + ω * u3
  h_P3Q3Q_P323Q : S.toLopsided dim (Loop8.ofPath4 B.pP3Q3Q B.pP323Q) =
    -u0 + ω * u1 + u2 + ω * u3
  h_P323Q_PP'P3Q : S.toLopsided dim (Loop8.ofPath4 B.pP323Q B.pPP'P3Q) = ω * u2 + ω * u3
  h_PP'P3Q_P323Q : S.toLopsided dim (Loop8.ofPath4 B.pPP'P3Q B.pP323Q) = u2 + ω * u3
  h_P323Q_P3QQ'Q : S.toLopsided dim (Loop8.ofPath4 B.pP323Q B.pP3QQ'Q) =
    u0 - ω * u1 - ω * u2 - ω * u3
  h_P3QQ'Q_P323Q : S.toLopsided dim (Loop8.ofPath4 B.pP3QQ'Q B.pP323Q) =
    u0 - ω * u1 - u2 - ω * u3

private lemma buildLopsidedTable (B : BeginsLikeGamma G) {dim : V → ℝ} {ω : ℂ} (hω : ω ^ 2 = 1)
    {S : GPA4 G} (hrot : S.IsRotationalEigenvector dim ω) (hlw : S.IsLowestWeight dim) :
    LopsidedTable B dim ω S
      (S.toLopsided dim (Loop8.ofPath4 B.p0123P B.p0123P))
      (S.toLopsided dim (Loop8.ofPath4 B.p23P32 B.p23P32))
      (S.toLopsided dim (Loop8.ofPath4 B.p2323P B.p23P3P))
      (S.toLopsided dim (Loop8.ofPath4 B.p23P3P B.p23P3P)) := by
  set u0 : ℂ := S.toLopsided dim (Loop8.ofPath4 B.p0123P B.p0123P) with hu0
  set u1 : ℂ := S.toLopsided dim (Loop8.ofPath4 B.p23P32 B.p23P32) with hu1
  set u2 : ℂ := S.toLopsided dim (Loop8.ofPath4 B.p2323P B.p23P3P) with hu2
  set u3 : ℂ := S.toLopsided dim (Loop8.ofPath4 B.p23P3P B.p23P3P) with hu3
  have hu (j : Fin 4) : coeff B dim S (basisWord j) = (Form.unit j).eval ω u0 u1 u2 u3 := by
    fin_cases j
    · exact (coeff_eq_of_v B (L := Loop8.ofPath4 B.p0123P B.p0123P) (by loop_eq_word)).trans
        (by rw [← hu0]; simp [Form.eval, Form.unit])
    · exact (coeff_eq_of_v B (L := Loop8.ofPath4 B.p23P32 B.p23P32) (by loop_eq_word)).trans
        (by rw [← hu1]; simp [Form.eval, Form.unit])
    · exact (coeff_eq_of_v B (L := Loop8.ofPath4 B.p2323P B.p23P3P) (by loop_eq_word)).trans
        (by rw [← hu2]; simp [Form.eval, Form.unit])
    · exact (coeff_eq_of_v B (L := Loop8.ofPath4 B.p23P3P B.p23P3P) (by loop_eq_word)).trans
        (by rw [← hu3]; simp [Form.eval, Form.unit])
  have hT := reductionTable_correct hω hrot hlw hu
  -- The coefficient of the loop `(p, q)`, spelled by the word `w`, is the value `z` of the form
  -- `f` recorded for `w` in the table.
  have red {a b : V} (p q : Path4 G a b) (w : Word) (f : Form) {z : ℂ}
      (hv : (Loop8.ofPath4 p q).v = fun j ↦ (w.get j).toV B := by loop_eq_word)
      (hf : reductionTable.find w = some f := by decide +kernel)
      (hz : f.eval ω u0 u1 u2 u3 = z := by eval_form) :
      S.toLopsided dim (Loop8.ofPath4 p q) = z := by
    rw [← coeff_eq_of_v B hv, (hT w f hf).right, hz]
  exact {
    h_0123Q_0123Q := red B.p0123Q B.p0123Q ⟨v0, v1, v2, v3, Q, v3, v2, v1⟩
      ⟨(-1, 0), (0, 0), (0, 0), (0, 0)⟩
    h_23232_21012 := red B.p23232 B.p21012 ⟨v2, v3, v2, v3, v2, v1, v0, v1⟩
      ⟨(0, 0), (0, 0), (0, 0), (0, 0)⟩
    h_23232_21212 := red B.p23232 B.p21212 ⟨v2, v3, v2, v3, v2, v1, v2, v1⟩
      ⟨(0, 0), (0, 0), (0, 0), (0, 0)⟩
    h_23232_21232 := red B.p23232 B.p21232 ⟨v2, v3, v2, v3, v2, v3, v2, v1⟩
      ⟨(0, 0), (0, 0), (0, 0), (0, 0)⟩
    h_23232_23212 := red B.p23232 B.p23212 ⟨v2, v3, v2, v3, v2, v1, v2, v3⟩
      ⟨(0, 0), (0, 0), (0, 0), (0, 0)⟩
    h_23232_23232 := red B.p23232 B.p23232 ⟨v2, v3, v2, v3, v2, v3, v2, v3⟩
      ⟨(0, 0), (0, 0), (0, 0), (0, 0)⟩
    h_23232_23P32 := red B.p23232 B.p23P32 ⟨v2, v3, v2, v3, v2, v3, P, v3⟩
      ⟨(0, -1), (0, 0), (0, 0), (0, 0)⟩
    h_23232_23Q32 := red B.p23232 B.p23Q32 ⟨v2, v3, v2, v3, v2, v3, Q, v3⟩
      ⟨(0, 1), (0, 0), (0, 0), (0, 0)⟩
    h_23P32_23P32 := rfl
    h_23Q32_23P32 := red B.p23Q32 B.p23P32 ⟨v2, v3, Q, v3, v2, v3, P, v3⟩
      ⟨(0, 1), (-1, 0), (0, 0), (0, 0)⟩
    h_2323P_2123P := red B.p2323P B.p2123P ⟨v2, v3, v2, v3, P, v3, v2, v1⟩
      ⟨(1, 0), (0, 0), (0, 0), (0, 0)⟩
    h_2123P_2323P := red B.p2123P B.p2323P ⟨v2, v1, v2, v3, P, v3, v2, v3⟩
      ⟨(1, 0), (0, 0), (0, 0), (0, 0)⟩
    h_2323P_2323P := red B.p2323P B.p2323P ⟨v2, v3, v2, v3, P, v3, v2, v3⟩
      ⟨(-1, 0), (0, 0), (0, 0), (0, 0)⟩
    h_2323P_23P3P := rfl
    h_23P3P_2323P := red B.p23P3P B.p2323P ⟨v2, v3, P, v3, P, v3, v2, v3⟩
      ⟨(0, 0), (0, 0), (0, 1), (0, 0)⟩
    h_2323P_23Q3P := red B.p2323P B.p23Q3P ⟨v2, v3, v2, v3, P, v3, Q, v3⟩
      ⟨(1, 0), (0, 0), (-1, 0), (0, 0)⟩
    h_23Q3P_2323P := red B.p23Q3P B.p2323P ⟨v2, v3, Q, v3, P, v3, v2, v3⟩
      ⟨(1, 0), (0, 0), (0, -1), (0, 0)⟩
    h_2323P_23PP'P := red B.p2323P B.p23PP'P ⟨v2, v3, v2, v3, P, P', P, v3⟩
      ⟨(0, 0), (0, 0), (-1, 0), (0, 0)⟩
    h_23PP'P_2323P := red B.p23PP'P B.p2323P ⟨v2, v3, P, P', P, v3, v2, v3⟩
      ⟨(0, 0), (0, 0), (0, -1), (0, 0)⟩
    h_2123P_23P3P := red B.p2123P B.p23P3P ⟨v2, v1, v2, v3, P, v3, P, v3⟩
      ⟨(0, 0), (0, 0), (-1, 0), (0, 0)⟩
    h_23P3P_23P3P := rfl
    h_23Q3P_23P3P := red B.p23Q3P B.p23P3P ⟨v2, v3, Q, v3, P, v3, P, v3⟩
      ⟨(0, 0), (0, 0), (-1, 0), (-1, 0)⟩
    h_23PP'P_23P3P := red B.p23PP'P B.p23P3P ⟨v2, v3, P, P', P, v3, P, v3⟩
      ⟨(0, 0), (0, 0), (0, 0), (-1, 0)⟩
    h_2323Q_2123Q := red B.p2323Q B.p2123Q ⟨v2, v3, v2, v3, Q, v3, v2, v1⟩
      ⟨(-1, 0), (0, 0), (0, 0), (0, 0)⟩
    h_2123Q_2323Q := red B.p2123Q B.p2323Q ⟨v2, v1, v2, v3, Q, v3, v2, v3⟩
      ⟨(-1, 0), (0, 0), (0, 0), (0, 0)⟩
    h_2323Q_2323Q := red B.p2323Q B.p2323Q ⟨v2, v3, v2, v3, Q, v3, v2, v3⟩
      ⟨(1, 0), (0, 0), (0, 0), (0, 0)⟩
    h_2323Q_23P3Q := red B.p2323Q B.p23P3Q ⟨v2, v3, v2, v3, Q, v3, P, v3⟩
      ⟨(0, 1), (0, 0), (-1, 0), (0, 0)⟩
    h_23P3Q_2323Q := red B.p23P3Q B.p2323Q ⟨v2, v3, P, v3, Q, v3, v2, v3⟩
      ⟨(0, 1), (0, 0), (0, -1), (0, 0)⟩
    h_2323Q_23Q3Q := red B.p2323Q B.p23Q3Q ⟨v2, v3, v2, v3, Q, v3, Q, v3⟩
      ⟨(-1, -1), (0, 0), (1, 0), (0, 0)⟩
    h_23Q3Q_2323Q := red B.p23Q3Q B.p2323Q ⟨v2, v3, Q, v3, Q, v3, v2, v3⟩
      ⟨(-1, -1), (0, 0), (0, 1), (0, 0)⟩
    h_2323Q_23QQ'Q := red B.p2323Q B.p23QQ'Q ⟨v2, v3, v2, v3, Q, Q', Q, v3⟩
      ⟨(1, 1), (0, 0), (-1, 0), (0, 0)⟩
    h_23QQ'Q_2323Q := red B.p23QQ'Q B.p2323Q ⟨v2, v3, Q, Q', Q, v3, v2, v3⟩
      ⟨(1, 1), (0, 0), (0, -1), (0, 0)⟩
    h_P323Q_P323Q := red B.pP323Q B.pP323Q ⟨P, v3, v2, v3, Q, v3, v2, v3⟩
      ⟨(1, 0), (0, -1), (0, 0), (0, 0)⟩
    h_P323Q_P3P3Q := red B.pP323Q B.pP3P3Q ⟨P, v3, v2, v3, Q, v3, P, v3⟩
      ⟨(0, 0), (0, 0), (0, -1), (0, -1)⟩
    h_P3P3Q_P323Q := red B.pP3P3Q B.pP323Q ⟨P, v3, P, v3, Q, v3, v2, v3⟩
      ⟨(0, 0), (0, 0), (-1, 0), (0, -1)⟩
    h_P323Q_P3Q3Q := red B.pP323Q B.pP3Q3Q ⟨P, v3, v2, v3, Q, v3, Q, v3⟩
      ⟨(-1, 0), (0, 1), (0, 1), (0, 1)⟩
    h_P3Q3Q_P323Q := red B.pP3Q3Q B.pP323Q ⟨P, v3, Q, v3, Q, v3, v2, v3⟩
      ⟨(-1, 0), (0, 1), (1, 0), (0, 1)⟩
    h_P323Q_PP'P3Q := red B.pP323Q B.pPP'P3Q ⟨P, v3, v2, v3, Q, v3, P, P'⟩
      ⟨(0, 0), (0, 0), (0, 1), (0, 1)⟩
    h_PP'P3Q_P323Q := red B.pPP'P3Q B.pP323Q ⟨P, P', P, v3, Q, v3, v2, v3⟩
      ⟨(0, 0), (0, 0), (1, 0), (0, 1)⟩
    h_P323Q_P3QQ'Q := red B.pP323Q B.pP3QQ'Q ⟨P, v3, v2, v3, Q, Q', Q, v3⟩
      ⟨(1, 0), (0, -1), (0, -1), (0, -1)⟩
    h_P3QQ'Q_P323Q := red B.pP3QQ'Q B.pP323Q ⟨P, v3, Q, Q', Q, v3, v2, v3⟩
      ⟨(1, 0), (0, -1), (-1, 0), (0, -1)⟩ }

end ReductionTable


section LopsidedConversions

variable {V : Type*} {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]

/-- Diagonal specialization of `GPA4.toLopsided_ofPath4`: for `p = q`, the six interior square
roots pair off into `dim p.v₁ * dim p.v₂ * dim p.v₃`. -/
private lemma toLopsided_ofPath4_diag {δ : ℝ} (E : PositiveEigenvector G δ) (S : GPA4 G)
    {a b : V} (p : Path4 G a b) :
    S.toLopsided E.dim (Loop8.ofPath4 p p) =
      ((E.dim a * E.dim b * E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ : ℝ) : ℂ) *
        S (Loop8.ofPath4 p p) := by
  rw [GPA4.toLopsided_ofPath4 E.pos]
  have hpos : 0 ≤ E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ := by
    have := E.pos p.v₁; have := E.pos p.v₂; have := E.pos p.v₃; positivity
  congr 1; congr 1
  rw [show E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ * E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ =
      (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃) * (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃) by ring,
    Real.sqrt_mul_self hpos]
  ring

private lemma sqrt_prod6_of_ends_eq (x y z : ℝ) :
    Real.sqrt (x * y * x * x * z * x) = x ^ 2 * Real.sqrt (y * z) := by
  rw [show x * y * x * x * z * x = (x ^ 2 * x ^ 2) * (y * z) by ring,
    Real.sqrt_mul (mul_nonneg (sq_nonneg x) (sq_nonneg x)), Real.sqrt_mul_self (sq_nonneg x)]

/-- Conversion from `S_{0123P, 0123P}` to the lopsided variable `u0 = U(0123P, 0123P)`. -/
theorem u0_eq (B : BeginsLikeGamma G) {δ : ℝ} (E : PositiveEigenvector G δ) (S : GPA4 G) :
    S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P) =
      ((E.dim B.v0 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3 : ℝ) : ℂ) *
        S (Loop8.ofPath4 B.p0123P B.p0123P) :=
  toLopsided_ofPath4_diag E S B.p0123P

/-- Conversion from `S_{23P32, 23P32}` to the lopsided variable `u1 = U(23P32, 23P32)`. -/
theorem u1_eq (B : BeginsLikeGamma G) {δ : ℝ} (E : PositiveEigenvector G δ) (S : GPA4 G) :
    S.toLopsided E.dim (Loop8.ofPath4 B.p23P32 B.p23P32) =
      ((E.dim B.v2 ^ 2 * E.dim B.v3 ^ 2 * E.dim B.vP : ℝ) : ℂ) *
        S (Loop8.ofPath4 B.p23P32 B.p23P32) := by
  rw [toLopsided_ofPath4_diag]
  congr 1; congr 1
  simp only [BeginsLikeGamma.p23P32]; ring

/-- Conversion from `S_{2323P, 23P3P}` to the lopsided variable `u2 = U(2323P, 23P3P)`. -/
theorem u2_eq (B : BeginsLikeGamma G) {δ : ℝ} (E : PositiveEigenvector G δ) (S : GPA4 G) :
    S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P) =
      ((E.dim B.v2 * E.dim B.vP * E.dim B.v3 ^ 2 *
        Real.sqrt (E.dim B.v2 * E.dim B.vP) : ℝ) : ℂ) *
        S (Loop8.ofPath4 B.p2323P B.p23P3P) := by
  rw [GPA4.toLopsided_ofPath4 E.pos]
  congr 1; congr 1
  simp only [BeginsLikeGamma.p2323P, BeginsLikeGamma.p23P3P, sqrt_prod6_of_ends_eq]; ring

/-- Conversion from `S_{23P3P, 23P3P}` to the lopsided variable `u3 = U(23P3P, 23P3P)`. -/
theorem u3_eq (B : BeginsLikeGamma G) {δ : ℝ} (E : PositiveEigenvector G δ) (S : GPA4 G) :
    S.toLopsided E.dim (Loop8.ofPath4 B.p23P3P B.p23P3P) =
      ((E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2 : ℝ) : ℂ) *
        S (Loop8.ofPath4 B.p23P3P B.p23P3P) := by
  rw [toLopsided_ofPath4_diag]
  congr 1; congr 1
  simp only [BeginsLikeGamma.p23P3P]; ring

end LopsidedConversions

section SixLopsidedEquations

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]

/-- Diagonal specialization of `satisfiesS2Block_lopsided`, simplifying the interior square root
for `p = q`. -/
private lemma satisfiesS2Block_lopsided_diag {δ r : ℝ} (E : PositiveEigenvector G δ) {S : GPA4 G}
    {a b : V} (hS2 : SatisfiesS2Block E r S a b) (p : Path4 G a b) :
    ∑ γ : Path4 G a b,
      S.toLopsided E.dim (Loop8.ofPath4 p γ) * S.toLopsided E.dim (Loop8.ofPath4 γ p) /
        ((E.dim a * E.dim b * E.dim γ.v₁ * E.dim γ.v₂ * E.dim γ.v₃ : ℝ) : ℂ) =
      ((1 - r : ℝ) : ℂ) * S.toLopsided E.dim (Loop8.ofPath4 p p) +
        (r : ℂ) * ((E.dim a * E.dim b * E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ : ℝ) : ℂ) *
          jw4Matrix E a b p p := by
  have h := satisfiesS2Block_lopsided E hS2 p p
  have hpos : 0 ≤ E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ := by
    have := E.pos p.v₁; have := E.pos p.v₂; have := E.pos p.v₃; positivity
  rw [show E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ * E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃ =
      (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃) * (E.dim p.v₁ * E.dim p.v₂ * E.dim p.v₃) by ring,
    Real.sqrt_mul_self hpos] at h
  refine h.trans ?_
  congr 3
  congr 1
  ring

local macro "dim_ring" : tactic =>
  `(tactic| (
    first
    | rfl
    | dsimp only [BeginsLikeGamma.p2123P, BeginsLikeGamma.p2323P, BeginsLikeGamma.p23P3P,
        BeginsLikeGamma.p23Q3P, BeginsLikeGamma.p23PP'P, BeginsLikeGamma.p2123Q,
        BeginsLikeGamma.p2323Q, BeginsLikeGamma.p23P3Q, BeginsLikeGamma.p23Q3Q,
        BeginsLikeGamma.p23QQ'Q, BeginsLikeGamma.p23P32, BeginsLikeGamma.p23Q32,
        BeginsLikeGamma.pP323Q, BeginsLikeGamma.pP3P3Q, BeginsLikeGamma.pP3Q3Q,
        BeginsLikeGamma.pPP'P3Q, BeginsLikeGamma.pP3QQ'Q]
      ring))

private lemma div5_ofReal_congr {a₁ a₂ a₃ a₄ a₅ a₁' a₂' a₃' a₄' a₅' : ℂ}
    {b₁ b₂ b₃ b₄ b₅ b₁' b₂' b₃' b₄' b₅' : ℝ}
    (h₁ : a₁ = a₁' := by ring) (hb₁ : b₁ = b₁' := by dim_ring)
    (h₂ : a₂ = a₂' := by ring) (hb₂ : b₂ = b₂' := by dim_ring)
    (h₃ : a₃ = a₃' := by ring) (hb₃ : b₃ = b₃' := by dim_ring)
    (h₄ : a₄ = a₄' := by ring) (hb₄ : b₄ = b₄' := by dim_ring)
    (h₅ : a₅ = a₅' := by ring) (hb₅ : b₅ = b₅' := by dim_ring) :
    a₁ / (b₁ : ℂ) + a₂ / (b₂ : ℂ) + a₃ / (b₃ : ℂ) + a₄ / (b₄ : ℂ) + a₅ / (b₅ : ℂ) =
    a₁' / (b₁' : ℂ) + a₂' / (b₂' : ℂ) + a₃' / (b₃' : ℂ) + a₄' / (b₄' : ℂ) + a₅' / (b₅' : ℂ) := by
  rw [h₁, hb₁, h₂, hb₂, h₃, hb₃, h₄, hb₄, h₅, hb₅]

private lemma rhs_ofReal_mul {r : ℝ} {x y z : ℝ} {c : ℂ} (h : x * y = z) :
    c + (r : ℂ) * (x : ℂ) * (y : ℂ) = c + (r : ℂ) * (z : ℂ) := by
  rw [mul_assoc (r : ℂ), ← Complex.ofReal_mul, h]

/-- Component 1: the `(0123Q, 0123Q)` matrix-product equation in lopsided coordinates. -/
theorem eq_0123Q_0123Q (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) {ω : ℂ} (hω : ω ^ 2 = 1) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim ω) (hlw : S.IsLowestWeight E.dim)
    (hS2 : SatisfiesS2Block E r S B.v0 B.vQ) :
    let u0 := S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P)
    u0 ^ 2 / ((E.dim B.v0 * E.dim B.vQ * E.dim B.v1 * E.dim B.v2 * E.dim B.v3 : ℝ) : ℂ) =
      ((1 - r : ℝ) : ℂ) * (-u0) +
        (r : ℂ) * ((E.dim B.v0 * E.dim B.vQ * E.dim B.v1 * E.dim B.v2 * E.dim B.v3 : ℝ) : ℂ) := by
  intro u0
  have T := buildLopsidedTable B hω hrot hlw
  have h := satisfiesS2Block_lopsided_diag E hS2 B.p0123Q
  rw [B.sum_path4_0Q, T.h_0123Q_0123Q, lemma4_jw_0123Q B hq E, mul_one] at h
  exact (by congr 1; ring : u0 ^ 2 / _ = _).trans h

/-- Component 2: the `(23232, 23P32)` matrix-product equation in lopsided coordinates. -/
theorem eq_23232_23P32 (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    {ω : ℂ} (hω : ω ^ 2 = 1) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim ω) (hlw : S.IsLowestWeight E.dim)
    (hS2 : SatisfiesS2Block E r S B.v2 B.v2) :
    let u0 := S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P)
    let u1 := S.toLopsided E.dim (Loop8.ofPath4 B.p23P32 B.p23P32)
    (-ω * u0) * u1 / ((E.dim B.v2 ^ 2 * E.dim B.v3 ^ 2 * E.dim B.vP : ℝ) : ℂ) +
      (ω * u0) * (ω * u0 - u1) / ((E.dim B.v2 ^ 2 * E.dim B.v3 ^ 2 * E.dim B.vQ : ℝ) : ℂ) =
    ((1 - r : ℝ) : ℂ) * (-ω * u0) +
      (r : ℂ) * ((-E.dim B.v2 ^ 2 * E.dim B.v3 ^ 2 * E.dim B.vP *
        q ^ 8 / ((1 + q ^ 4) ^ 2 * (1 + q ^ 2 + q ^ 4) ^ 2) : ℝ) : ℂ) := by
  intro u0 u1
  have T := buildLopsidedTable B hω hrot hlw
  have h := satisfiesS2Block_lopsided E hS2 B.p23232 B.p23P32
  rw [B.sum_path4_22, T.h_23232_21012, T.h_23232_21212, T.h_23232_21232, T.h_23232_23212,
    T.h_23232_23232, T.h_23232_23P32, T.h_23232_23Q32, T.h_23P32_23P32, T.h_23Q32_23P32,
    lemma4_jw_23232_23P32 B hq E hdim0] at h
  simp only [zero_mul, zero_div, zero_add] at h
  refine (congrArg₂ (· + ·) (by congr 1; congr 1; dsimp only [BeginsLikeGamma.p23P32]; ring)
    (by congr 1; congr 1; dsimp only [BeginsLikeGamma.p23Q32]; ring)).trans
    (h.trans (rhs_ofReal_mul ?_))
  dsimp only [BeginsLikeGamma.p23232, BeginsLikeGamma.p23P32]
  rw [sqrt_prod6_of_ends_eq]
  have h2pos := E.pos B.v2
  have hPpos := E.pos B.vP
  rw [Real.sqrt_mul (le_of_lt h2pos), Real.sqrt_div (le_of_lt hPpos)]
  have hs2 : Real.sqrt (E.dim B.v2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2pos)
  field_simp [hs2]
  rw [Real.sq_sqrt (le_of_lt hPpos)]

/-- Component 3: the `(2323P, 2323P)` matrix-product equation in lopsided coordinates. -/
theorem eq_2323P_2323P (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    {ω : ℂ} (hω : ω ^ 2 = 1) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim ω) (hlw : S.IsLowestWeight E.dim)
    (hS2 : SatisfiesS2Block E r S B.v2 B.vP) :
    let u0 := S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P)
    let u2 := S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P)
    u0 ^ 2 / ((E.dim B.v2 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3 : ℝ) : ℂ) +
      u0 ^ 2 / ((E.dim B.v2 ^ 2 * E.dim B.vP * E.dim B.v3 ^ 2 : ℝ) : ℂ) +
      ω * u2 ^ 2 / ((E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2 : ℝ) : ℂ) +
      (u0 - u2) * (u0 - ω * u2) /
        ((E.dim B.v2 * E.dim B.vP * E.dim B.vQ * E.dim B.v3 ^ 2 : ℝ) : ℂ) +
      ω * u2 ^ 2 / ((E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 * E.dim B.vP' : ℝ) : ℂ) =
    ((1 - r : ℝ) : ℂ) * (-u0) +
      (r : ℂ) * ((E.dim B.v2 ^ 2 * E.dim B.vP * E.dim B.v3 ^ 2 *
        ((q ^ 2 - 1 + q ^ (-2 : ℤ)) / (q ^ 4 + 2 + q ^ (-4 : ℤ))) : ℝ) : ℂ) := by
  intro u0 u2
  have T := buildLopsidedTable B hω hrot hlw
  have h := satisfiesS2Block_lopsided_diag E hS2 B.p2323P
  rw [B.sum_path4_2P, T.h_2323P_2123P, T.h_2123P_2323P, T.h_2323P_2323P, T.h_2323P_23P3P,
    T.h_23P3P_2323P, T.h_2323P_23Q3P, T.h_23Q3P_2323P, T.h_2323P_23PP'P, T.h_23PP'P_2323P,
    lemma4_jw_2323P B hq E hdim0] at h
  exact (div5_ofReal_congr).trans (h.trans (rhs_ofReal_mul
    (by dsimp only [BeginsLikeGamma.p2323P]; ring)))

/-- Component 4: the `(2323Q, 2323Q)` matrix-product equation in lopsided coordinates. -/
theorem eq_2323Q_2323Q (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    {ω : ℂ} (hω : ω ^ 2 = 1) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim ω) (hlw : S.IsLowestWeight E.dim)
    (hS2 : SatisfiesS2Block E r S B.v2 B.vQ) :
    let u0 := S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P)
    let u2 := S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P)
    u0 ^ 2 / ((E.dim B.v2 * E.dim B.vQ * E.dim B.v1 * E.dim B.v2 * E.dim B.v3 : ℝ) : ℂ) +
      u0 ^ 2 / ((E.dim B.v2 ^ 2 * E.dim B.vQ * E.dim B.v3 ^ 2 : ℝ) : ℂ) +
      (ω * u0 - u2) * (ω * (u0 - u2)) /
        ((E.dim B.v2 * E.dim B.vQ * E.dim B.vP * E.dim B.v3 ^ 2 : ℝ) : ℂ) +
      (-(1 + ω) * u0 + u2) * (-(1 + ω) * u0 + ω * u2) /
        ((E.dim B.v2 * E.dim B.vQ ^ 2 * E.dim B.v3 ^ 2 : ℝ) : ℂ) +
      ((1 + ω) * u0 - u2) * ((1 + ω) * u0 - ω * u2) /
        ((E.dim B.v2 * E.dim B.vQ ^ 2 * E.dim B.v3 * E.dim B.vQ' : ℝ) : ℂ) =
    ((1 - r : ℝ) : ℂ) * u0 +
      (r : ℂ) * ((E.dim B.v2 ^ 2 * E.dim B.vQ * E.dim B.v3 ^ 2 *
        ((q ^ 2 - 1 + q ^ (-2 : ℤ)) / (q ^ 4 + 2 + q ^ (-4 : ℤ))) : ℝ) : ℂ) := by
  intro u0 u2
  have T := buildLopsidedTable B hω hrot hlw
  have h := satisfiesS2Block_lopsided_diag E hS2 B.p2323Q
  rw [B.sum_path4_2Q, T.h_2323Q_2123Q, T.h_2123Q_2323Q, T.h_2323Q_2323Q, T.h_2323Q_23P3Q,
    T.h_23P3Q_2323Q, T.h_2323Q_23Q3Q, T.h_23Q3Q_2323Q, T.h_2323Q_23QQ'Q, T.h_23QQ'Q_2323Q,
    lemma4_jw_2323Q B hq E hdim0] at h
  exact (div5_ofReal_congr).trans (h.trans (rhs_ofReal_mul
    (by dsimp only [BeginsLikeGamma.p2323Q]; ring)))

/-- Component 5: the `(2323P, 23P3P)` matrix-product equation in lopsided coordinates. -/
theorem eq_2323P_23P3P (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ) {ω : ℂ} (hω : ω ^ 2 = 1) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim ω) (hlw : S.IsLowestWeight E.dim)
    (hS2 : SatisfiesS2Block E r S B.v2 B.vP) :
    let u0 := S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P)
    let u2 := S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P)
    let u3 := S.toLopsided E.dim (Loop8.ofPath4 B.p23P3P B.p23P3P)
    (-(u0 * u2)) / ((E.dim B.v2 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3 : ℝ) : ℂ) +
      (-(u0 * u2)) / ((E.dim B.v2 ^ 2 * E.dim B.vP * E.dim B.v3 ^ 2 : ℝ) : ℂ) +
      u2 * u3 / ((E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2 : ℝ) : ℂ) +
      (u0 - u2) * (-u2 - u3) /
        ((E.dim B.v2 * E.dim B.vP * E.dim B.vQ * E.dim B.v3 ^ 2 : ℝ) : ℂ) +
      u2 * u3 / ((E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 * E.dim B.vP' : ℝ) : ℂ) =
    ((1 - r : ℝ) : ℂ) * u2 +
      (r : ℂ) * ((E.dim B.v2 * E.dim B.vP * E.dim B.v3 ^ 2 * (1 / (1 + r)) *
        (((q ^ 2 + q ^ 6) - r * (1 + q ^ 4 + q ^ 8)) / (1 + q ^ 4) ^ 2) : ℝ) : ℂ) := by
  intro u0 u2 u3
  have T := buildLopsidedTable B hω hrot hlw
  have h := satisfiesS2Block_lopsided E hS2 B.p2323P B.p23P3P
  rw [B.sum_path4_2P, T.h_2323P_2123P, T.h_2123P_23P3P, T.h_2323P_2323P, T.h_2323P_23P3P,
    T.h_23P3P_23P3P, T.h_2323P_23Q3P, T.h_23Q3P_23P3P, T.h_2323P_23PP'P, T.h_23PP'P_23P3P,
    lemma4_jw_2323P_23P3P B hq E hdim0 hr] at h
  refine (div5_ofReal_congr).trans (h.trans (rhs_ofReal_mul ?_))
  dsimp only [BeginsLikeGamma.p2323P, BeginsLikeGamma.p23P3P]
  rw [sqrt_prod6_of_ends_eq]
  have hs : Real.sqrt (E.dim B.v2 * E.dim B.vP) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (mul_pos (E.pos B.v2) (E.pos B.vP)))
  field_simp [hs]

/-- Component 6: the `(P323Q, P323Q)` matrix-product equation in lopsided coordinates. -/
theorem eq_P323Q_P323Q (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    {ω : ℂ} (hω : ω ^ 2 = 1) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim ω) (hlw : S.IsLowestWeight E.dim)
    (hS2 : SatisfiesS2Block E r S B.vP B.vQ) :
    let u0 := S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P)
    let u1 := S.toLopsided E.dim (Loop8.ofPath4 B.p23P32 B.p23P32)
    let u2 := S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P)
    let u3 := S.toLopsided E.dim (Loop8.ofPath4 B.p23P3P B.p23P3P)
    (u0 - ω * u1) ^ 2 / ((E.dim B.vP * E.dim B.vQ * E.dim B.v2 * E.dim B.v3 ^ 2 : ℝ) : ℂ) +
      (-ω * u2 - ω * u3) * (-u2 - ω * u3) /
        ((E.dim B.vP ^ 2 * E.dim B.vQ * E.dim B.v3 ^ 2 : ℝ) : ℂ) +
      (-u0 + ω * u1 + ω * u2 + ω * u3) * (-u0 + ω * u1 + u2 + ω * u3) /
        ((E.dim B.vP * E.dim B.vQ ^ 2 * E.dim B.v3 ^ 2 : ℝ) : ℂ) +
      (ω * u2 + ω * u3) * (u2 + ω * u3) /
        ((E.dim B.vP ^ 2 * E.dim B.vQ * E.dim B.vP' * E.dim B.v3 : ℝ) : ℂ) +
      (u0 - ω * u1 - ω * u2 - ω * u3) * (u0 - ω * u1 - u2 - ω * u3) /
        ((E.dim B.vP * E.dim B.vQ ^ 2 * E.dim B.v3 * E.dim B.vQ' : ℝ) : ℂ) =
    ((1 - r : ℝ) : ℂ) * (u0 - ω * u1) +
      (r : ℂ) * ((E.dim B.vP * E.dim B.vQ * E.dim B.v2 * E.dim B.v3 ^ 2 *
        ((1 - q ^ 2 + q ^ 4 - q ^ 6 + q ^ 8) / (1 + q ^ 4) ^ 2) : ℝ) : ℂ) := by
  intro u0 u1 u2 u3
  have T := buildLopsidedTable B hω hrot hlw
  have h := satisfiesS2Block_lopsided_diag E hS2 B.pP323Q
  rw [B.sum_path4_PQ, T.h_P323Q_P323Q, T.h_P323Q_P3P3Q, T.h_P3P3Q_P323Q, T.h_P323Q_P3Q3Q,
    T.h_P3Q3Q_P323Q, T.h_P323Q_PP'P3Q, T.h_PP'P3Q_P323Q, T.h_P323Q_P3QQ'Q, T.h_P3QQ'Q_P323Q,
    lemma4_jw_P323Q B hq E hdim0] at h
  exact (div5_ofReal_congr).trans (h.trans (rhs_ofReal_mul
    (by dsimp only [BeginsLikeGamma.pP323Q]; ring)))

end SixLopsidedEquations

end Papers.arxiv_1302_5148
