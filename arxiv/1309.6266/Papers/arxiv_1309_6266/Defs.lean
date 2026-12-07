/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pirzada, Mushtaq A. Bhat, "Energy of
   signed digraphs", arXiv:1309.6266v1, https://arxiv.org/abs/1309.6266. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.SignedGraph.Basic
public import PaperLib.Combinatorics.SkewSpectrum.MatchingSachs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Signed Digraphs, Spectra, Standard Families, and Directed Sachs Coefficient Theorem

This module formalizes the foundational definitions and Theorem 1.1 of S. Pirzada and Mushtaq A.
Bhat, *Energy of signed digraphs* (`arXiv:1309.6266v1`), under standard Lean axioms.

## Main declarations

- **Core types, spectra, and operations**: `SignedDigraph`, `SignedSimpleGraph`,
  `SignedDigraph.digraph`, `SignedDigraph.sign`, `SignedDigraph.adjMatrix`,
  `SignedDigraph.charpolyInt`, `SignedDigraph.charpoly`, `SignedDigraph.eigenvalues`,
  `matrixEnergy`, `polyRealPartEnergy`, `SignedDigraph.energy`, `SignedDigraph.toUnsigned`,
  `SignedDigraph.neg`, `SignedDigraph.reverse`, `SignedDigraph.induce`, `SignedDigraph.ofMatrix`,
  `SignedDigraph.equivSignMatrix`, `SignedDigraph.IsLoopless`, `SignedDigraph.IsAllPos`,
  `SignedDigraph.IsAllNeg`, `SignedDigraph.IsHomogeneous`, `SignedDigraph.IsHeterogeneous`,
  `SignedDigraph.IsAcyclic`, `SignedDigraph.IsSymmetric`, `SignedDigraph.IsSkewSymmetric`,
  `SignedDigraph.cycleSignList`, `SignedDigraph.IsCycleBalanced`, `SignedDigraph.IsCospectral`,
  `SignedDigraph.IsQuasicospectral`, `SignedDigraph.IsEquienergetic`, `SignedDigraph.Iso`,
  `SignedDigraph.cartesianProd`, `SignedDigraph.kroneckerProd`, `SignedDigraph.directSum`,
  `SignedDigraph.directSumFamily`, `SignedSimpleGraph.toSymmSignedDigraph`,
  `SignedDigraph.posCycle`, `SignedDigraph.negCycle`, `SignedDigraph.skewStar`,
  `SignedDigraph.skewComplete`, `SignedDigraph.unicyclicTailCycle`,
  `SignedSimpleGraph.completeTwo`.
- **Linear subdigraphs and directed Sachs coefficient theorem**: `LinearSubdigraph`,
  `SignedDigraph.linearSubdigraphs`, `SignedDigraph.skewCharpolyCoeff_eq_sum_linearSubdigraphs`.

## Source correspondence

- Section 1 (`arXiv:1309.6266v1`): definitions of sidigraphs, underlying unsigned digraph/sigraph,
  directed cycles, linear subdigraphs, cycle balance, symmetric/skew-symmetric sidigraphs,
  cospectral/quasicospectral sidigraphs, matrix correspondence, Cartesian/Kronecker products,
  adjacency matrix, characteristic polynomial, and Theorem 1.1 (directed Sachs coefficient
  theorem).
- Section 2 (`arXiv:1309.6266v1`): Definition 2.1 (sidigraph energy `E(S) = ∑ |Re z_j|`).

## Formalization Notes

None.
-/

public section

open scoped Polynomial Kronecker Matrix

namespace Papers.arxiv_1309_6266

/-! ### 1. Signed Arc Labels, `SignedDigraph`, and `SignedSimpleGraph` -/

section CoreTypes

/-- Map an optional edge/arc sign to `ℤ`: `none ↦ 0`, `some .pos ↦ 1`, `some .neg ↦ -1`. -/
@[expose] def arcSignInt : Option Graph.Sign → ℤ
  | none => 0
  | some .pos => 1
  | some .neg => -1

theorem arcSignInt_def (a : Option Graph.Sign) :
    arcSignInt a = match a with | none => 0 | some .pos => 1 | some .neg => -1 := by rfl

@[simp, grind =] theorem arcSignInt_none : arcSignInt none = 0 := by rfl
@[simp, grind =] theorem arcSignInt_pos : arcSignInt (some .pos) = 1 := by rfl
@[simp, grind =] theorem arcSignInt_neg : arcSignInt (some .neg) = -1 := by rfl

/-- Negate an optional arc sign (`pos ↔ neg`, fixing `none`). -/
@[expose] def negArcSign : Option Graph.Sign → Option Graph.Sign
  | none => none
  | some .pos => some .neg
  | some .neg => some .pos

@[simp, grind =] theorem negArcSign_none : negArcSign none = none := by rfl
@[simp, grind =] theorem negArcSign_pos : negArcSign (some .pos) = some .neg := by rfl
@[simp, grind =] theorem negArcSign_neg : negArcSign (some .neg) = some .pos := by rfl

@[simp] theorem arcSignInt_negArcSign (a : Option Graph.Sign) :
    arcSignInt (negArcSign a) = -arcSignInt a := by
  rcases a with _ | (_ | _) <;> rfl

/-- Multiply two optional arc signs (`none` absorbs; same signs give `.pos`, opposite `.neg`). -/
@[expose] def mulArcSign : Option Graph.Sign → Option Graph.Sign → Option Graph.Sign
  | none, _ => none
  | _, none => none
  | some .pos, some s => some s
  | some .neg, some .pos => some .neg
  | some .neg, some .neg => some .pos

@[simp, grind =] theorem mulArcSign_none_left (b : Option Graph.Sign) :
    mulArcSign none b = none := by rfl

@[simp, grind =] theorem mulArcSign_none_right (a : Option Graph.Sign) :
    mulArcSign a none = none := by rcases a with _ | (_ | _) <;> rfl

@[simp, grind =] theorem mulArcSign_pos_left (s : Graph.Sign) :
    mulArcSign (some .pos) (some s) = some s := by rfl

@[simp, grind =] theorem mulArcSign_pos_right (s : Graph.Sign) :
    mulArcSign (some s) (some .pos) = some s := by cases s <;> rfl

@[simp, grind =] theorem mulArcSign_neg_neg :
    mulArcSign (some .neg) (some .neg) = some .pos := by rfl

@[simp] theorem arcSignInt_mulArcSign (a b : Option Graph.Sign) :
    arcSignInt (mulArcSign a b) = arcSignInt a * arcSignInt b := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

theorem mulArcSign_isSome (a b : Option Graph.Sign) :
    (mulArcSign a b).isSome ↔ a.isSome ∧ b.isSome := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp

theorem arcSignInt_eq_zero_iff {a : Option Graph.Sign} : arcSignInt a = 0 ↔ a = none := by
  rcases a with _ | (_ | _) <;> simp

theorem arcSignInt_ne_zero_iff {a : Option Graph.Sign} : arcSignInt a ≠ 0 ↔ a.isSome := by
  rcases a with _ | (_ | _) <;> simp

theorem arcSignInt_sq_of_isSome {a : Option Graph.Sign} (ha : a.isSome) :
    arcSignInt a * arcSignInt a = 1 := by
  rcases a with _ | (_ | _) <;> simp at ha ⊢

theorem arcSignInt_eq_one_or_neg_one {a : Option Graph.Sign} (ha : a.isSome) :
    arcSignInt a = 1 ∨ arcSignInt a = -1 := by
  rcases a with _ | (_ | _) <;> simp at ha ⊢

/-- A signed digraph (sidigraph) `S` on vertex type `V`, represented canonically via its optional
arc-sign assignment `arcSign : V → V → Option Graph.Sign` (`none` off arcs, `some .pos` on positive
arcs, `some .neg` on negative arcs). -/
@[ext]
structure SignedDigraph (V : Type*) where
  /-- The optional sign assigned to each ordered vertex pair `(u, v)`. -/
  arcSign : V → V → Option Graph.Sign

namespace SignedDigraph

section Basics

variable {V W : Type*}

/-- Underlying unsigned digraph `D(S)` of a signed digraph `S`. -/
@[expose] def digraph (S : SignedDigraph V) : Digraph V where
  Adj u v := (S.arcSign u v).isSome

theorem digraph_def (S : SignedDigraph V) : S.digraph = ⟨fun u v ↦ (S.arcSign u v).isSome⟩ := by rfl

@[simp, grind =] theorem digraph_adj (S : SignedDigraph V) (u v : V) :
    S.digraph.Adj u v ↔ (S.arcSign u v).isSome := .rfl

/-- Positive-arc subdigraph `A⁺(S)`. -/
@[expose] def posDigraph (S : SignedDigraph V) : Digraph V where
  Adj u v := S.arcSign u v = some .pos

@[simp, grind =] theorem posDigraph_adj (S : SignedDigraph V) (u v : V) :
    S.posDigraph.Adj u v ↔ S.arcSign u v = some .pos := .rfl

/-- Negative-arc subdigraph `A⁻(S)`. -/
@[expose] def negDigraph (S : SignedDigraph V) : Digraph V where
  Adj u v := S.arcSign u v = some .neg

@[simp, grind =] theorem negDigraph_adj (S : SignedDigraph V) (u v : V) :
    S.negDigraph.Adj u v ↔ S.arcSign u v = some .neg := .rfl

/-- Integer sign function `σ(u, v) ∈ {-1, 0, 1}` of `S` (`0` off arcs). -/
@[expose] def sign (S : SignedDigraph V) (u v : V) : ℤ := arcSignInt (S.arcSign u v)

theorem sign_def (S : SignedDigraph V) (u v : V) : S.sign u v = arcSignInt (S.arcSign u v) := by rfl

theorem sign_eq_zero_iff {S : SignedDigraph V} {u v : V} :
    S.sign u v = 0 ↔ ¬ S.digraph.Adj u v := by
  simp [sign_def, arcSignInt_eq_zero_iff]

theorem sign_ne_zero_iff {S : SignedDigraph V} {u v : V} :
    S.sign u v ≠ 0 ↔ S.digraph.Adj u v := by
  simp [sign_def, arcSignInt_ne_zero_iff]

theorem sign_eq_one_or_neg_one {S : SignedDigraph V} {u v : V} (h : S.digraph.Adj u v) :
    S.sign u v = 1 ∨ S.sign u v = -1 :=
  arcSignInt_eq_one_or_neg_one h

theorem sign_sq_of_adj {S : SignedDigraph V} {u v : V} (h : S.digraph.Adj u v) :
    S.sign u v * S.sign u v = 1 :=
  arcSignInt_sq_of_isSome h

/-- Underlying unsigned sidigraph `S^u` obtained by replacing every arc sign with `.pos`. -/
@[expose] def toUnsigned (S : SignedDigraph V) : SignedDigraph V where
  arcSign u v := (S.arcSign u v).map (fun _ ↦ .pos)

theorem toUnsigned_def (S : SignedDigraph V) :
    S.toUnsigned = ⟨fun u v ↦ (S.arcSign u v).map (fun _ ↦ .pos)⟩ := by rfl

@[simp, grind =] theorem toUnsigned_arcSign (S : SignedDigraph V) (u v : V) :
    S.toUnsigned.arcSign u v = (S.arcSign u v).map (fun _ ↦ .pos) := by rfl

@[simp] theorem toUnsigned_digraph (S : SignedDigraph V) : S.toUnsigned.digraph = S.digraph := by
  ext u v; simp [digraph_adj]

@[simp] theorem toUnsigned_toUnsigned (S : SignedDigraph V) :
    S.toUnsigned.toUnsigned = S.toUnsigned := by
  ext u v; rcases h : S.arcSign u v with _ | (_ | _) <;> simp [h]

theorem toUnsigned_sign_of_adj {S : SignedDigraph V} {u v : V} (h : S.digraph.Adj u v) :
    S.toUnsigned.sign u v = 1 := by
  rw [digraph_adj, Option.isSome_iff_exists] at h
  rcases h with ⟨s, hs⟩
  simp [sign_def, hs]

theorem toUnsigned_sign_of_not_adj {S : SignedDigraph V} {u v : V} (h : ¬ S.digraph.Adj u v) :
    S.toUnsigned.sign u v = 0 :=
  sign_eq_zero_iff.mpr (by simpa using h)

/-- Negation `-S` flipping positive and negative arc signs. -/
@[expose] def neg (S : SignedDigraph V) : SignedDigraph V where
  arcSign u v := negArcSign (S.arcSign u v)

@[simp, grind =] theorem neg_arcSign (S : SignedDigraph V) (u v : V) :
    S.neg.arcSign u v = negArcSign (S.arcSign u v) := by rfl

@[simp] theorem neg_sign (S : SignedDigraph V) (u v : V) : S.neg.sign u v = -S.sign u v :=
  arcSignInt_negArcSign (S.arcSign u v)

@[simp] theorem neg_digraph (S : SignedDigraph V) : S.neg.digraph = S.digraph := by
  ext u v; rcases h : S.arcSign u v with _ | (_ | _) <;> simp [digraph_adj, h]

/-- Converse `S.reverse` reversing all arc directions while preserving signs. -/
@[expose] def reverse (S : SignedDigraph V) : SignedDigraph V where
  arcSign u v := S.arcSign v u

@[simp, grind =] theorem reverse_arcSign (S : SignedDigraph V) (u v : V) :
    S.reverse.arcSign u v = S.arcSign v u := by rfl

@[simp] theorem reverse_digraph (S : SignedDigraph V) : S.reverse.digraph = S.digraph.reverse := by
  ext u v; simp [Digraph.reverse_adj]

/-- Induced subdigraph of `S` on a vertex subset `T : Set V`. -/
@[expose] def induce (S : SignedDigraph V) (T : Set V) : SignedDigraph T where
  arcSign u v := S.arcSign u.1 v.1

@[simp, grind =] theorem induce_arcSign (S : SignedDigraph V) (T : Set V) (u v : T) :
    (S.induce T).arcSign u v = S.arcSign u.1 v.1 := by rfl

@[simp] theorem induce_sign (S : SignedDigraph V) (T : Set V) (u v : T) :
    (S.induce T).sign u v = S.sign u.1 v.1 := by rfl

@[simp] theorem induce_digraph (S : SignedDigraph V) (T : Set V) :
    (S.induce T).digraph = S.digraph.induce T := by
  ext u v; simp [Digraph.induce_adj]

/-- Build a signed digraph from an unsigned `Digraph V` and a sign map `V → V → Graph.Sign`. -/
@[expose] noncomputable def ofDigraph (D : Digraph V) (σ : V → V → Graph.Sign) :
    SignedDigraph V where
  arcSign u v := by classical exact if D.Adj u v then some (σ u v) else none

theorem ofDigraph_arcSign (D : Digraph V) (σ : V → V → Graph.Sign) (u v : V) :
    (ofDigraph D σ).arcSign u v =
      by classical exact if D.Adj u v then some (σ u v) else none := by rfl

@[simp] theorem ofDigraph_digraph (D : Digraph V) (σ : V → V → Graph.Sign) :
    (ofDigraph D σ).digraph = D := by
  classical ext u v; simp [ofDigraph, digraph_adj]

/-- Build a signed digraph from a `(-1, 0, 1)` integer matrix (sending non-`±1` entries to `none`).
-/
@[expose] def ofMatrix (M : Matrix V V ℤ) : SignedDigraph V where
  arcSign u v := if M u v = 1 then some .pos else if M u v = -1 then some .neg else none

@[simp] theorem ofMatrix_sign {M : Matrix V V ℤ}
    (hM : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) (u v : V) :
    (ofMatrix M).sign u v = M u v := by
  rcases hM u v with h | h | h <;> simp [ofMatrix, sign_def, h]

/-- Adjacency matrix `A(S)` over an arbitrary ring `R`. -/
@[expose] def adjMatrix (S : SignedDigraph V) (R : Type*) [Ring R] : Matrix V V R :=
  Matrix.of fun u v ↦ (S.sign u v : R)

theorem adjMatrix_def (S : SignedDigraph V) (R : Type*) [Ring R] :
    S.adjMatrix R = Matrix.of fun u v ↦ (S.sign u v : R) := by rfl

@[simp, grind =] theorem adjMatrix_apply (S : SignedDigraph V) (R : Type*) [Ring R] (u v : V) :
    S.adjMatrix R u v = (S.sign u v : R) := by rfl

theorem adjMatrix_map (S : SignedDigraph V) {R R' : Type*} [Ring R] [Ring R'] (f : R →+* R') :
    (S.adjMatrix R).map f = S.adjMatrix R' := by
  ext u v; simp [adjMatrix_apply]

theorem adjMatrix_neg (S : SignedDigraph V) (R : Type*) [Ring R] :
    S.neg.adjMatrix R = -S.adjMatrix R := by
  ext u v; simp [adjMatrix_apply]

/-- Canonical bijection between signed digraphs on `V` and integral `(-1, 0, 1)` matrices. -/
@[expose] def equivSignMatrix :
    SignedDigraph V ≃ { M : Matrix V V ℤ // ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1 } where
  toFun S := ⟨S.adjMatrix ℤ, fun i j ↦ by
    rcases h : S.arcSign i j with _ | (_ | _) <;> simp [adjMatrix_apply, sign_def, h]⟩
  invFun M := ofMatrix M.1
  left_inv S := by
    ext u v
    rcases h : S.arcSign u v with _ | (_ | _) <;>
      simp [ofMatrix, adjMatrix_apply, sign_def, h]
  right_inv M := Subtype.ext <| by ext u v; exact ofMatrix_sign M.2 u v

theorem equivSignMatrix_apply (S : SignedDigraph V) :
    (equivSignMatrix S).1 = S.adjMatrix ℤ := by rfl

theorem equivSignMatrix_symm_apply
    (M : { M : Matrix V V ℤ // ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1 }) :
    equivSignMatrix.symm M = ofMatrix M.1 := by rfl

/-- A signed digraph `S` is loopless if `S.digraph` has no self-loops. -/
@[expose] def IsLoopless (S : SignedDigraph V) : Prop := S.digraph.IsLoopless

theorem isLoopless_def (S : SignedDigraph V) : S.IsLoopless = S.digraph.IsLoopless := by rfl

@[simp, grind =] theorem isLoopless_iff {S : SignedDigraph V} :
    S.IsLoopless ↔ ∀ v : V, ¬ S.digraph.Adj v v := Digraph.isLoopless_iff

theorem IsLoopless.adjMatrix_diag {S : SignedDigraph V} (h : S.IsLoopless) (R : Type*) [Ring R]
    (v : V) : S.adjMatrix R v v = 0 := by
  simp [adjMatrix_apply, sign_eq_zero_iff.mpr (isLoopless_iff.mp h v)]

/-- All arcs of `S` are positive. -/
@[expose] def IsAllPos (S : SignedDigraph V) : Prop := ∀ u v : V, S.arcSign u v ≠ some .neg

/-- All arcs of `S` are negative. -/
@[expose] def IsAllNeg (S : SignedDigraph V) : Prop := ∀ u v : V, S.arcSign u v ≠ some .pos

/-- `S` is homogeneous if all arcs have the same sign. -/
@[expose] def IsHomogeneous (S : SignedDigraph V) : Prop := S.IsAllPos ∨ S.IsAllNeg

/-- `S` is heterogeneous if it has both positive and negative arcs. -/
@[expose] def IsHeterogeneous (S : SignedDigraph V) : Prop := ¬ S.IsHomogeneous

/-- `S` is acyclic if `S.digraph` has no directed cycles. -/
@[expose] def IsAcyclic (S : SignedDigraph V) : Prop := S.digraph.IsAcyclic

theorem isAcyclic_def (S : SignedDigraph V) : S.IsAcyclic = S.digraph.IsAcyclic := by rfl

/-- `S` is symmetric if `(u, v)` and `(v, u)` always carry the same optional arc sign. -/
@[expose] def IsSymmetric (S : SignedDigraph V) : Prop := ∀ u v : V, S.arcSign u v = S.arcSign v u

theorem isSymmetric_iff_transpose_eq {S : SignedDigraph V} :
    S.IsSymmetric ↔ (S.adjMatrix ℤ)ᵀ = S.adjMatrix ℤ := by
  refine ⟨fun h ↦ by ext i j; simp [adjMatrix_apply, sign_def, h j i], fun h u v ↦ ?_⟩
  have hij := congrFun (congrFun h u) v
  simp only [Matrix.transpose_apply, adjMatrix_apply, sign_def] at hij
  rcases h1 : S.arcSign u v with _ | (_ | _) <;> rcases h2 : S.arcSign v u with _ | (_ | _) <;>
    simp_all

/-- `S` is skew-symmetric if its adjacency matrix satisfies `Aᵀ = -A`. -/
@[expose] def IsSkewSymmetric (S : SignedDigraph V) : Prop := ∀ u v : V, S.sign v u = -S.sign u v

theorem isSkewSymmetric_def (S : SignedDigraph V) :
    S.IsSkewSymmetric = ∀ u v : V, S.sign v u = -S.sign u v := by rfl

theorem isSkewSymmetric_iff_transpose_eq_neg {S : SignedDigraph V} :
    S.IsSkewSymmetric ↔ (S.adjMatrix ℤ)ᵀ = -S.adjMatrix ℤ := by
  refine ⟨fun h ↦ by ext i j; simp [adjMatrix_apply, h j i], fun h u v ↦ ?_⟩
  have hij := congrFun (congrFun h u) v
  simpa [Matrix.transpose_apply, adjMatrix_apply] using hij

theorem isSkewSymmetric_iff_transpose_eq_neg_real {S : SignedDigraph V} :
    S.IsSkewSymmetric ↔ (S.adjMatrix ℝ)ᵀ = -S.adjMatrix ℝ := by
  rw [isSkewSymmetric_iff_transpose_eq_neg]
  constructor
  · intro h; ext i j
    have hij := congrFun (congrFun h i) j
    simpa [Matrix.transpose_apply, adjMatrix_apply, ← Int.cast_neg] using
      congrArg (Int.cast (R := ℝ)) hij
  · intro h; ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, adjMatrix_apply] at hij
    exact Int.cast_injective (by simpa using hij)

theorem IsSkewSymmetric.isLoopless {S : SignedDigraph V} (h : S.IsSkewSymmetric) :
    S.IsLoopless := by
  rw [isLoopless_iff]
  intro v hv
  have hv0 : S.sign v v = -S.sign v v := h v v
  have hzero : S.sign v v = 0 := by omega
  exact sign_ne_zero_iff.mpr hv hzero

/-- Sign product of `S` along a vertex list `C` viewed cyclically (`C[i] → C[(i+1) % C.length]`).
-/
@[expose] def cycleSignList (S : SignedDigraph V) (C : List V) : ℤ :=
  (List.zipWith S.sign C (C.rotate 1)).prod

theorem cycleSignList_def (S : SignedDigraph V) (C : List V) :
    S.cycleSignList C = (List.zipWith S.sign C (C.rotate 1)).prod := by rfl

theorem cycleSignList_eq_prod_fin (S : SignedDigraph V) (C : List V) :
    S.cycleSignList C =
      ∏ i : Fin C.length,
        S.sign C[i.1] (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))) := by
  rw [cycleSignList_def, ← Fin.prod_ofFn]
  congr 1
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · simp [List.length_rotate]
  · simp only [List.length_zipWith, List.length_rotate, min_self] at hi1
    simp [List.getElem_zipWith, List.getElem_rotate, List.getElem_ofFn]

/-- A list `C : List V` is a directed cycle of `S` if it is nonempty, duplicate-free, chained by
`S.digraph.Adj`, and closes from its last vertex back to its first vertex. -/
@[expose] def IsDirectedCycle' (S : SignedDigraph V) (C : List V) : Prop :=
  ∃ h : C ≠ [], C.Nodup ∧ C.IsChain S.digraph.Adj ∧ S.digraph.Adj (C.getLast h) (C.head h)

theorem isDirectedCycle'_iff_forall {S : SignedDigraph V} {C : List V} :
    S.IsDirectedCycle' C ↔
      C ≠ [] ∧ C.Nodup ∧
        ∀ i (hi : i < C.length),
          S.digraph.Adj C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
  constructor
  · rintro ⟨hne, hnd, hch, hcl⟩
    refine ⟨hne, hnd, fun i hi ↦ ?_⟩
    by_cases hlt : i + 1 < C.length
    · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hlt
      simpa [hmod] using List.isChain_iff_getElem.mp hch i hlt
    · have hilast : i = C.length - 1 := by omega
      have hmod : (i + 1) % C.length = 0 := by
        rw [hilast, Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega)), Nat.mod_self]
      have hl : C[i]'hi = C.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1
      have hh : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C.head hne := by
        rw [List.head_eq_getElem_zero]; congr 1
      rw [hl, hh]; exact hcl
  · rintro ⟨hne, hnd, hadj⟩
    refine ⟨hne, hnd, List.isChain_iff_getElem.mpr fun i hi ↦ ?_, ?_⟩
    · simpa [Nat.mod_eq_of_lt hi] using hadj i (by omega)
    · rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      have hpos : 0 < C.length := List.length_pos_iff.mpr hne
      simpa [Nat.sub_add_cancel hpos, Nat.mod_self] using hadj (C.length - 1) (by omega)

/-- `S` is cycle balanced if every directed cycle of `S` has sign product `+1`. -/
@[expose] def IsCycleBalanced (S : SignedDigraph V) : Prop :=
  ∀ C : List V, S.IsDirectedCycle' C → S.cycleSignList C = 1

theorem isCycleBalanced_def (S : SignedDigraph V) :
    S.IsCycleBalanced = ∀ C : List V, S.IsDirectedCycle' C → S.cycleSignList C = 1 := by rfl

end Basics

end SignedDigraph

end CoreTypes

/-! ### 2. Characteristic Polynomial, Complex Eigenvalues, and Energy (Definition 2.1) -/

section SpectraAndEnergy

/-- Sum of `|Re z|` over all complex roots of a complex polynomial `p : ℂ[X]`. -/
@[expose] noncomputable def polyRealPartEnergy (p : ℂ[X]) : ℝ :=
  (p.roots.map fun z : ℂ ↦ |z.re|).sum

theorem polyRealPartEnergy_def (p : ℂ[X]) :
    polyRealPartEnergy p = (p.roots.map fun z : ℂ ↦ |z.re|).sum := by rfl

theorem polyRealPartEnergy_nonneg (p : ℂ[X]) : 0 ≤ polyRealPartEnergy p := by
  refine Multiset.sum_nonneg fun x hx ↦ ?_
  rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩
  exact abs_nonneg _

theorem polyRealPartEnergy_mul {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    polyRealPartEnergy (p * q) = polyRealPartEnergy p + polyRealPartEnergy q := by
  simp only [polyRealPartEnergy_def, Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.map_add,
    Multiset.sum_add]

@[simp] theorem polyRealPartEnergy_X_pow (m : ℕ) : polyRealPartEnergy (Polynomial.X ^ m) = 0 := by
  simp [polyRealPartEnergy_def, Multiset.map_nsmul, Multiset.sum_nsmul]

/-- Real-part spectral energy `∑_{j=1}^n |Re z_j|` of a real square matrix `M`. -/
@[expose]
noncomputable def matrixEnergy {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) : ℝ :=
  polyRealPartEnergy (M.charpoly.map (algebraMap ℝ ℂ))

theorem matrixEnergy_def {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    matrixEnergy M = polyRealPartEnergy (M.charpoly.map (algebraMap ℝ ℂ)) := by rfl

theorem matrixEnergy_nonneg {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    0 ≤ matrixEnergy M :=
  polyRealPartEnergy_nonneg _

theorem matrixEnergy_eq_of_charpoly_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {M : Matrix V V ℝ} {N : Matrix W W ℝ}
    (h : M.charpoly = N.charpoly) : matrixEnergy M = matrixEnergy N := by
  simp [matrixEnergy_def, h]

theorem matrixEnergy_reindex {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (M : Matrix V V ℝ) :
    matrixEnergy (Matrix.reindex e e M) = matrixEnergy M :=
  matrixEnergy_eq_of_charpoly_eq (Matrix.charpoly_reindex e M)

theorem matrixEnergy_zero {V : Type*} [Fintype V] [DecidableEq V] :
    matrixEnergy (0 : Matrix V V ℝ) = 0 := by
  simp [matrixEnergy_def, Matrix.charpoly_zero]

namespace SignedDigraph

section Spectral

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Integer characteristic polynomial `det (x I - A(S)) ∈ ℤ[X]` of a finite sidigraph `S`. -/
@[expose] noncomputable def charpolyInt (S : SignedDigraph V) : ℤ[X] := (S.adjMatrix ℤ).charpoly

theorem charpolyInt_def (S : SignedDigraph V) : S.charpolyInt = (S.adjMatrix ℤ).charpoly := by rfl

/-- Real characteristic polynomial `φ_S(x) = det (x I - A(S)) ∈ ℝ[X]` of `S`. -/
@[expose] noncomputable def charpoly (S : SignedDigraph V) : ℝ[X] := (S.adjMatrix ℝ).charpoly

theorem charpoly_def (S : SignedDigraph V) : S.charpoly = (S.adjMatrix ℝ).charpoly := by rfl

theorem charpoly_eq_map_charpolyInt (S : SignedDigraph V) :
    S.charpoly = S.charpolyInt.map (Int.castRingHom ℝ) := by
  rw [charpoly_def, charpolyInt, ← Matrix.charpoly_map, S.adjMatrix_map (Int.castRingHom ℝ)]

/-- Multiset of complex eigenvalues of `S`, counted with algebraic multiplicity. -/
@[expose] noncomputable def eigenvalues (S : SignedDigraph V) : Multiset ℂ :=
  (S.charpoly.map (algebraMap ℝ ℂ)).roots

theorem eigenvalues_def (S : SignedDigraph V) :
    S.eigenvalues = (S.charpoly.map (algebraMap ℝ ℂ)).roots := by rfl

theorem card_eigenvalues (S : SignedDigraph V) : S.eigenvalues.card = Fintype.card V := by
  have hsp : (S.charpoly.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  rw [eigenvalues_def, hsp.natDegree_eq_card_roots.symm,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, charpoly_def,
    Matrix.charpoly_natDegree_eq_dim]

/-- Energy `E(S) = ∑_{j=1}^n |Re z_j|` of a finite signed digraph. -/
@[expose] noncomputable def energy (S : SignedDigraph V) : ℝ := matrixEnergy (S.adjMatrix ℝ)

theorem energy_def (S : SignedDigraph V) : S.energy = matrixEnergy (S.adjMatrix ℝ) := by rfl

theorem energy_eq_sum_abs_re (S : SignedDigraph V) :
    S.energy = (S.eigenvalues.map fun z : ℂ ↦ |z.re|).sum := by rfl

theorem energy_nonneg (S : SignedDigraph V) : 0 ≤ S.energy :=
  matrixEnergy_nonneg _

/-- Two finite sidigraphs are cospectral if they have the same characteristic polynomial. -/
@[expose] def IsCospectral (S₁ : SignedDigraph V) (S₂ : SignedDigraph W) : Prop :=
  S₁.charpoly = S₂.charpoly

theorem isCospectral_def (S₁ : SignedDigraph V) (S₂ : SignedDigraph W) :
    S₁.IsCospectral S₂ ↔ S₁.charpoly = S₂.charpoly := Iff.rfl

theorem isCospectral_iff_eigenvalues_eq {S₁ : SignedDigraph V} {S₂ : SignedDigraph W} :
    IsCospectral S₁ S₂ ↔ S₁.eigenvalues = S₂.eigenvalues := by
  constructor
  · intro h; simp only [eigenvalues_def]; rw [h]
  · intro h
    have h1 : (S₁.charpoly.map (algebraMap ℝ ℂ)).Monic :=
      (Matrix.charpoly_monic _).map (algebraMap ℝ ℂ)
    have h2 : (S₂.charpoly.map (algebraMap ℝ ℂ)).Monic :=
      (Matrix.charpoly_monic _).map (algebraMap ℝ ℂ)
    have hc : S₁.charpoly.map (algebraMap ℝ ℂ) = S₂.charpoly.map (algebraMap ℝ ℂ) := by
      rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic h1,
        (IsAlgClosed.splits _).eq_prod_roots_of_monic h2, ← eigenvalues_def, ← eigenvalues_def, h]
    exact Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective hc

theorem IsCospectral.energy_eq {S₁ : SignedDigraph V} {S₂ : SignedDigraph W}
    (h : IsCospectral S₁ S₂) : S₁.energy = S₂.energy :=
  matrixEnergy_eq_of_charpoly_eq h

/-- Two finite unsigned digraphs are quasicospectral if they admit cospectral signed
orientations. -/
@[expose] def IsQuasicospectral (D₁ : Digraph V) (D₂ : Digraph W) : Prop :=
  ∃ (S₁ : SignedDigraph V) (S₂ : SignedDigraph W),
    S₁.digraph = D₁ ∧ S₂.digraph = D₂ ∧ IsCospectral S₁ S₂

/-- Two finite sidigraphs are equienergetic if they have equal order and equal energy. -/
@[expose] def IsEquienergetic (S₁ : SignedDigraph V) (S₂ : SignedDigraph W) : Prop :=
  Fintype.card V = Fintype.card W ∧ S₁.energy = S₂.energy

end Spectral

section MorphismsAndProducts

/-- Isomorphism predicate for a vertex bijection `e : V ≃ W` between signed digraphs. -/
@[expose]
def IsIso {V W : Type*} (S₁ : SignedDigraph V) (S₂ : SignedDigraph W) (e : V ≃ W) : Prop :=
  ∀ u v : V, S₂.arcSign (e u) (e v) = S₁.arcSign u v

/-- Isomorphisms between signed digraphs, preserving arc existence and signs. -/
abbrev Iso {V W : Type*} (S₁ : SignedDigraph V) (S₂ : SignedDigraph W) :=
  { e : V ≃ W // S₁.IsIso S₂ e }

theorem Iso.adjMatrix_reindex {V W : Type*} {S₁ : SignedDigraph V} {S₂ : SignedDigraph W}
    (φ : S₁.Iso S₂) (R : Type*) [Ring R] :
    Matrix.reindex φ.1 φ.1 (S₁.adjMatrix R) = S₂.adjMatrix R := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, adjMatrix_apply, sign_def]
  have h := φ.2 (φ.1.symm u) (φ.1.symm v)
  simpa using congrArg (fun x ↦ (arcSignInt x : R)) h.symm

theorem Iso.charpoly_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {S₁ : SignedDigraph V} {S₂ : SignedDigraph W}
    (φ : S₁.Iso S₂) : S₁.charpoly = S₂.charpoly := by
  rw [charpoly_def, ← Matrix.charpoly_reindex φ.1 (S₁.adjMatrix ℝ), φ.adjMatrix_reindex ℝ,
    ← charpoly_def]

theorem Iso.energy_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {S₁ : SignedDigraph V} {S₂ : SignedDigraph W}
    (φ : S₁.Iso S₂) : S₁.energy = S₂.energy :=
  matrixEnergy_eq_of_charpoly_eq φ.charpoly_eq

/-- Cartesian product `S₁ × S₂` of signed digraphs. -/
@[expose] def cartesianProd {V W : Type*} [DecidableEq V] [DecidableEq W]
    (S₁ : SignedDigraph V) (S₂ : SignedDigraph W) : SignedDigraph (V × W) where
  arcSign p q :=
    if p.1 = q.1 ∧ p.2 = q.2 then
      match S₁.arcSign p.1 q.1, S₂.arcSign p.2 q.2 with
      | some s, none => some s
      | none, some s => some s
      | _, _ => none
    else if p.2 = q.2 then S₁.arcSign p.1 q.1
    else if p.1 = q.1 then S₂.arcSign p.2 q.2
    else none

theorem cartesianProd_adjMatrix_of_isLoopless_right {V W : Type*} [DecidableEq V] [DecidableEq W]
    (S₁ : SignedDigraph V) {S₂ : SignedDigraph W} (h₂ : S₂.IsLoopless)
    (R : Type*) [CommRing R] :
    (cartesianProd S₁ S₂).adjMatrix R =
      S₁.adjMatrix R ⊗ₖ (1 : Matrix W W R) + (1 : Matrix V V R) ⊗ₖ S₂.adjMatrix R := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, adjMatrix_apply, Matrix.one_apply,
    cartesianProd, sign_def]
  have hn2 : S₂.arcSign v₁ v₁ = none :=
    arcSignInt_eq_zero_iff.mp (sign_eq_zero_iff.mpr (isLoopless_iff.mp h₂ v₁))
  by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂
  · subst hu; subst hv
    rw [hn2]
    rcases S₁.arcSign u₁ u₁ with _ | (_ | _) <;> simp
  · subst hu; simp [hv]
  · subst hv; simp [hu]
  · simp [hu, hv]

theorem cartesianProd_adjMatrix_of_isLoopless {V W : Type*} [DecidableEq V] [DecidableEq W]
    {S₁ : SignedDigraph V} {S₂ : SignedDigraph W} (_h₁ : S₁.IsLoopless) (h₂ : S₂.IsLoopless)
    (R : Type*) [CommRing R] :
    (cartesianProd S₁ S₂).adjMatrix R =
      S₁.adjMatrix R ⊗ₖ (1 : Matrix W W R) + (1 : Matrix V V R) ⊗ₖ S₂.adjMatrix R :=
  cartesianProd_adjMatrix_of_isLoopless_right S₁ h₂ R

/-- Kronecker product `S₁ ⊗ S₂` of signed digraphs. -/
@[expose] def kroneckerProd {V W : Type*} (S₁ : SignedDigraph V) (S₂ : SignedDigraph W) :
    SignedDigraph (V × W) where
  arcSign p q := mulArcSign (S₁.arcSign p.1 q.1) (S₂.arcSign p.2 q.2)

@[simp] theorem kroneckerProd_adjMatrix {V W : Type*} (S₁ : SignedDigraph V)
    (S₂ : SignedDigraph W) (R : Type*) [Ring R] :
    (kroneckerProd S₁ S₂).adjMatrix R = S₁.adjMatrix R ⊗ₖ S₂.adjMatrix R := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  simp [kroneckerProd, adjMatrix_apply, sign_def]

/-- Binary direct sum `S₁ ⊕ S₂` of signed digraphs on `V ⊕ W`. -/
@[expose] def directSum {V W : Type*} (S₁ : SignedDigraph V) (S₂ : SignedDigraph W) :
    SignedDigraph (V ⊕ W) where
  arcSign
    | .inl u, .inl v => S₁.arcSign u v
    | .inr u, .inr v => S₂.arcSign u v
    | _, _ => none

@[simp, grind =] theorem directSum_arcSign_inl_inl {V W : Type*} (S₁ : SignedDigraph V)
    (S₂ : SignedDigraph W) (u v : V) :
    (S₁.directSum S₂).arcSign (.inl u) (.inl v) = S₁.arcSign u v := by rfl

@[simp, grind =] theorem directSum_arcSign_inr_inr {V W : Type*} (S₁ : SignedDigraph V)
    (S₂ : SignedDigraph W) (u v : W) :
    (S₁.directSum S₂).arcSign (.inr u) (.inr v) = S₂.arcSign u v := by rfl

@[simp, grind =] theorem directSum_arcSign_inl_inr {V W : Type*} (S₁ : SignedDigraph V)
    (S₂ : SignedDigraph W) (u : V) (v : W) :
    (S₁.directSum S₂).arcSign (.inl u) (.inr v) = none := by rfl

@[simp, grind =] theorem directSum_arcSign_inr_inl {V W : Type*} (S₁ : SignedDigraph V)
    (S₂ : SignedDigraph W) (u : W) (v : V) :
    (S₁.directSum S₂).arcSign (.inr u) (.inl v) = none := by rfl

/-- Indexed direct sum `⨁ i, S i` on `Σ i, V i`. -/
@[expose] def directSumFamily {ι : Type*} {V : ι → Type*} (S : ∀ i, SignedDigraph (V i))
    [DecidableEq ι] : SignedDigraph (Σ i, V i) where
  arcSign p q := if h : p.1 = q.1 then (S p.1).arcSign p.2 (h ▸ q.2) else none

@[simp, grind =] theorem directSumFamily_arcSign {ι : Type*} {V : ι → Type*}
    (S : ∀ i, SignedDigraph (V i)) [DecidableEq ι] (p q : Σ i, V i) :
    (directSumFamily S).arcSign p q =
      if h : p.1 = q.1 then (S p.1).arcSign p.2 (h ▸ q.2) else none := by rfl

end MorphismsAndProducts

section StandardFamilies

/-- Positive directed cycle `C_n` on `Fin n` with all forward arcs `(i, i + 1) : Fin n` positive. -/
@[expose] def posCycle (n : ℕ) : SignedDigraph (Fin n) where
  arcSign i j := if (i.1 + 1) % n = j.1 then some .pos else none

@[simp, grind =] theorem posCycle_arcSign (n : ℕ) (i j : Fin n) :
    (posCycle n).arcSign i j = if (i.1 + 1) % n = j.1 then some .pos else none := by rfl

/-- Negative directed cycle `{\bf C}_n` on `Fin n` with `(n - 1, 0)` negative and all other forward
arcs positive. -/
@[expose] def negCycle (n : ℕ) : SignedDigraph (Fin n) where
  arcSign i j :=
    if (i.1 + 1) % n = j.1 then some (if i.1 + 1 = n then .neg else .pos) else none

@[simp, grind =] theorem negCycle_arcSign (n : ℕ) (i j : Fin n) :
    (negCycle n).arcSign i j =
      if (i.1 + 1) % n = j.1 then some (if i.1 + 1 = n then .neg else .pos) else none := by rfl

/-- Skew-symmetric star `{\bf S}_n` on `Fin n` (`0 → j` positive, `j → 0` negative for `j ≠ 0`).
-/
@[expose] def skewStar (n : ℕ) : SignedDigraph (Fin n) where
  arcSign i j :=
    if i.1 = 0 ∧ j.1 ≠ 0 then some .pos
    else if j.1 = 0 ∧ i.1 ≠ 0 then some .neg
    else none

@[simp, grind =] theorem skewStar_arcSign (n : ℕ) (i j : Fin n) :
    (skewStar n).arcSign i j =
      if i.1 = 0 ∧ j.1 ≠ 0 then some .pos
      else if j.1 = 0 ∧ i.1 ≠ 0 then some .neg
      else none := by rfl

theorem isSkewSymmetric_skewStar (n : ℕ) : (skewStar n).IsSkewSymmetric := by
  intro i j
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [skewStar, sign_def, hi, hj]

/-- Skew-symmetric complete tournament on `Fin n` (`i → j` positive iff `i < j`, negative iff
`j < i`). -/
@[expose] def skewComplete (n : ℕ) : SignedDigraph (Fin n) where
  arcSign i j :=
    if i.1 < j.1 then some .pos else if j.1 < i.1 then some .neg else none

@[simp, grind =] theorem skewComplete_arcSign (n : ℕ) (i j : Fin n) :
    (skewComplete n).arcSign i j =
      if i.1 < j.1 then some .pos else if j.1 < i.1 then some .neg else none := by rfl

theorem isSkewSymmetric_skewComplete (n : ℕ) : (skewComplete n).IsSkewSymmetric := by
  intro i j
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · simp [skewComplete, sign_def, Fin.lt_def.mpr h, Fin.not_lt.mpr h.le]
  · simp [skewComplete, sign_def, Fin.ext h]
  · simp [skewComplete, sign_def, Fin.lt_def.mpr h, Fin.not_lt.mpr h.le]

/-- Unicyclic sidigraph `P_n^l` (`1 ≤ l ≤ n`) obtained by attaching a positive directed path from
`n - 1` down to `l - 1` onto the negative cycle `{\bf C}_l` on `{0, ..., l - 1}`. -/
@[expose] def unicyclicTailCycle (n l : ℕ) : SignedDigraph (Fin n) where
  arcSign i j :=
    if i.1 < l ∧ j.1 < l ∧ (i.1 + 1) % l = j.1 then
      some (if i.1 + 1 = l then .neg else .pos)
    else if l ≤ i.1 ∧ i.1 = j.1 + 1 then some .pos
    else none

@[simp, grind =] theorem unicyclicTailCycle_arcSign (n l : ℕ) (i j : Fin n) :
    (unicyclicTailCycle n l).arcSign i j =
      if i.1 < l ∧ j.1 < l ∧ (i.1 + 1) % l = j.1 then
        some (if i.1 + 1 = l then .neg else .pos)
      else if l ≤ i.1 ∧ i.1 = j.1 + 1 then some .pos
      else none := by rfl

end StandardFamilies

end SignedDigraph

/-- An undirected signed simple graph `Sg` on vertex type `V`. -/
@[ext]
structure SignedSimpleGraph (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- The sign assigned to each unordered vertex pair. -/
  sign : Sym2 V → Graph.Sign

namespace SignedSimpleGraph

variable {V : Type*}

/-- Integer sign (`±1`) assigned to an edge `e : Sym2 V`. -/
@[expose] def signInt (Sg : SignedSimpleGraph V) (e : Sym2 V) : ℤ :=
  match Sg.sign e with | .pos => 1 | .neg => -1

theorem signInt_def (Sg : SignedSimpleGraph V) (e : Sym2 V) :
    Sg.signInt e = match Sg.sign e with | .pos => 1 | .neg => -1 := by rfl

@[simp] theorem signInt_sq (Sg : SignedSimpleGraph V) (e : Sym2 V) :
    Sg.signInt e * Sg.signInt e = 1 := by
  rcases h : Sg.sign e with _ | _ <;> simp [signInt, h]

/-- Underlying unsigned simple graph viewed as an all-positive signed simple graph. -/
@[expose] def toUnsigned (Sg : SignedSimpleGraph V) : SignedSimpleGraph V where
  graph := Sg.graph
  sign _ := .pos

/-- Symmetric sidigraph `\overleftrightarrow{Sg}` obtained by replacing each signed edge `{u, v}`
with opposite directed arcs `(u, v)` and `(v, u)` of the same sign. -/
@[expose] noncomputable def toSymmSignedDigraph (Sg : SignedSimpleGraph V) : SignedDigraph V where
  arcSign u v := by classical exact if Sg.graph.Adj u v then some (Sg.sign s(u, v)) else none

@[simp, grind =] theorem toSymmSignedDigraph_arcSign (Sg : SignedSimpleGraph V) (u v : V)
    [Decidable (Sg.graph.Adj u v)] :
    Sg.toSymmSignedDigraph.arcSign u v =
      if Sg.graph.Adj u v then some (Sg.sign s(u, v)) else none := by
  classical
  simp [toSymmSignedDigraph]

theorem toSymmSignedDigraph_digraph_adj (Sg : SignedSimpleGraph V) (u v : V) :
    Sg.toSymmSignedDigraph.digraph.Adj u v ↔ Sg.graph.Adj u v := by
  classical simp [SignedDigraph.digraph_adj, toSymmSignedDigraph]

@[simp] theorem toSymmSignedDigraph_sign (Sg : SignedSimpleGraph V) (u v : V)
    [Decidable (Sg.graph.Adj u v)] :
    Sg.toSymmSignedDigraph.sign u v =
      if Sg.graph.Adj u v then Sg.signInt s(u, v) else 0 := by
  rw [SignedDigraph.sign_def, toSymmSignedDigraph_arcSign]
  by_cases h : Sg.graph.Adj u v
  · simp only [h, ↓reduceIte, signInt]
    cases Sg.sign s(u, v) <;> rfl
  · simp [h]

@[simp] theorem toSymmSignedDigraph_sign_of_adj (Sg : SignedSimpleGraph V) {u v : V}
    (h : Sg.graph.Adj u v) : Sg.toSymmSignedDigraph.sign u v = Sg.signInt s(u, v) := by
  classical
  exact (toSymmSignedDigraph_sign Sg u v).trans (by simp [h])

theorem isSymmetric_toSymmSignedDigraph (Sg : SignedSimpleGraph V) :
    Sg.toSymmSignedDigraph.IsSymmetric := by
  classical
  intro u v
  simp only [toSymmSignedDigraph, Sg.graph.adj_comm, Sym2.eq_swap]

theorem isLoopless_toSymmSignedDigraph (Sg : SignedSimpleGraph V) :
    Sg.toSymmSignedDigraph.IsLoopless := by
  classical
  rw [SignedDigraph.isLoopless_iff]
  intro v hv
  simp [toSymmSignedDigraph, SignedDigraph.digraph_adj] at hv

theorem toUnsigned_toSymmSignedDigraph (Sg : SignedSimpleGraph V) :
    Sg.toSymmSignedDigraph.toUnsigned = Sg.toUnsigned.toSymmSignedDigraph := by
  classical
  ext u v
  by_cases hadj : Sg.graph.Adj u v <;>
    simp [toSymmSignedDigraph, toUnsigned, hadj]

/-- Adjacency matrix `A(Sg)` of an undirected signed simple graph over `R`. -/
@[expose]
noncomputable def adjMatrix (Sg : SignedSimpleGraph V) (R : Type*) [Ring R] : Matrix V V R :=
  Sg.toSymmSignedDigraph.adjMatrix R

/-- Energy of an undirected signed simple graph, coinciding with `E(\overleftrightarrow{Sg})`. -/
@[expose] noncomputable def energy [Fintype V] [DecidableEq V] (Sg : SignedSimpleGraph V) : ℝ :=
  Sg.toSymmSignedDigraph.energy

/-- An undirected signed simple graph is balanced if every simple graph cycle has sign product `+1`.
-/
@[expose] def IsBalanced (Sg : SignedSimpleGraph V) : Prop :=
  ∀ ⦃v : V⦄ (w : Sg.graph.Walk v v), w.IsCycle → (w.edges.map Sg.signInt).prod = 1

/-- Positive undirected edge `K_2` on `Fin 2`. -/
@[expose] def completeTwo : SignedSimpleGraph (Fin 2) where
  graph := ⊤
  sign _ := .pos

end SignedSimpleGraph

end SpectraAndEnergy

/-! ### 3. Linear Subdigraphs, Sachs Theorems (1.1 & 1.2), and Cycle Balance (1.3) -/

section SachsAndBalance

/-- A linear subdigraph represented by its finite arc set `arcs : Finset (V × V)` (every active
vertex has outdegree `1` and indegree `1`). -/
@[ext]
structure LinearSubdigraph (V : Type*) where
  /-- The directed arcs belonging to the linear subdigraph. -/
  arcs : Finset (V × V)

namespace LinearSubdigraph

variable {V : Type*} [DecidableEq V]

/-- Decidable equality on `LinearSubdigraph V`. -/
instance instDecidableEq : DecidableEq (LinearSubdigraph V) :=
  fun L₁ L₂ ↦ decidable_of_iff (L₁.arcs = L₂.arcs)
    ⟨fun h ↦ LinearSubdigraph.ext h, fun h ↦ h ▸ rfl⟩

/-- Active vertex set `V(L)` of a linear subdigraph `L`. -/
@[expose] def verts (L : LinearSubdigraph V) : Finset V := L.arcs.image Prod.fst

/-- Underlying digraph of `L` on `V`. -/
@[expose] def toDigraph (L : LinearSubdigraph V) : Digraph V where
  Adj u v := (u, v) ∈ L.arcs

/-- An arc set `A : Finset (V × V)` is linear if `Prod.fst` and `Prod.snd` are injective on `A`
with equal image sets (`outdegree = indegree = 1` on active vertices). -/
@[expose] def IsLinearArcSet (A : Finset (V × V)) : Prop :=
  Set.InjOn Prod.fst (A : Set (V × V)) ∧ Set.InjOn Prod.snd (A : Set (V × V)) ∧
    A.image Prod.fst = A.image Prod.snd

theorem isLinearArcSet_iff (A : Finset (V × V)) :
    IsLinearArcSet A ↔
      (∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁.1 = e₂.1 → e₁ = e₂) ∧
      (∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁.2 = e₂.2 → e₁ = e₂) ∧
      A.image Prod.fst = A.image Prod.snd :=
  Iff.rfl

/-- Next-vertex map induced by an arc set `A` (`u` maps to its unique out-neighbor, or `u`
outside `A.image Prod.fst`). -/
noncomputable def nextOfArcs (A : Finset (V × V)) (u : V) : V :=
  by classical exact if h : ∃ v : V, (u, v) ∈ A then h.choose else u

omit [DecidableEq V] in
theorem nextOfArcs_eq_of_mem {A : Finset (V × V)}
    (hinj : Set.InjOn Prod.fst (A : Set (V × V))) {u v : V} (huv : (u, v) ∈ A) :
    nextOfArcs A u = v := by
  classical
  have hex : ∃ w : V, (u, w) ∈ A := ⟨v, huv⟩
  simp only [nextOfArcs, hex, ↓reduceDIte]
  have h1 : (u, hex.choose) ∈ A := hex.choose_spec
  exact congrArg Prod.snd (hinj h1 huv rfl)

omit [DecidableEq V] in
theorem nextOfArcs_eq_self_of_notMem {A : Finset (V × V)} {u : V}
    (hnot : ∀ v : V, (u, v) ∉ A) : nextOfArcs A u = u := by
  classical
  have hnex : ¬ ∃ v : V, (u, v) ∈ A := fun ⟨v, hv⟩ ↦ hnot v hv
  simp [nextOfArcs, hnex]

theorem nextOfArcs_injective {A : Finset (V × V)} (hA : IsLinearArcSet A) :
    Function.Injective (nextOfArcs A) := by
  intro u₁ u₂ heq
  by_cases h1 : ∃ v₁, (u₁, v₁) ∈ A <;> by_cases h2 : ∃ v₂, (u₂, v₂) ∈ A
  · rcases h1 with ⟨v₁, hv₁⟩; rcases h2 with ⟨v₂, hv₂⟩
    rw [nextOfArcs_eq_of_mem hA.1 hv₁, nextOfArcs_eq_of_mem hA.1 hv₂] at heq
    subst heq
    exact congrArg Prod.fst (hA.2.1 hv₁ hv₂ rfl)
  · rcases h1 with ⟨v₁, hv₁⟩
    rw [nextOfArcs_eq_of_mem hA.1 hv₁, nextOfArcs_eq_self_of_notMem (fun v h ↦ h2 ⟨v, h⟩)] at heq
    have hu : u₂ ∈ A.image Prod.snd := heq ▸ Finset.mem_image.mpr ⟨(u₁, v₁), hv₁, rfl⟩
    rw [← hA.2.2, Finset.mem_image] at hu
    rcases hu with ⟨⟨a, b⟩, hab, ha⟩
    exact absurd ⟨b, ha.symm ▸ hab⟩ h2
  · rcases h2 with ⟨v₂, hv₂⟩
    rw [nextOfArcs_eq_self_of_notMem (fun v h ↦ h1 ⟨v, h⟩), nextOfArcs_eq_of_mem hA.1 hv₂] at heq
    have hu : u₁ ∈ A.image Prod.snd := heq.symm ▸ Finset.mem_image.mpr ⟨(u₂, v₂), hv₂, rfl⟩
    rw [← hA.2.2, Finset.mem_image] at hu
    rcases hu with ⟨⟨a, b⟩, hab, ha⟩
    exact absurd ⟨b, ha.symm ▸ hab⟩ h1
  · rw [nextOfArcs_eq_self_of_notMem (fun v h ↦ h1 ⟨v, h⟩),
      nextOfArcs_eq_self_of_notMem (fun v h ↦ h2 ⟨v, h⟩)] at heq
    exact heq

/-- The permutation on `V` induced by a finite linear subdigraph (`1` if `L` is invalid). -/
noncomputable def toPerm [Fintype V] (L : LinearSubdigraph V) : Equiv.Perm V := by
  classical
  exact if h : IsLinearArcSet L.arcs then
    Equiv.ofBijective (nextOfArcs L.arcs) ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨nextOfArcs_injective h, rfl⟩)
  else 1

theorem toPerm_eq_of_isLinear [Fintype V] {L : LinearSubdigraph V} (hL : IsLinearArcSet L.arcs)
    (u : V) : L.toPerm u = nextOfArcs L.arcs u := by
  classical
  simp only [toPerm, hL, ↓reduceDIte, Equiv.ofBijective_apply]

theorem toPerm_eq_of_mem [Fintype V] {L : LinearSubdigraph V} (hL : IsLinearArcSet L.arcs)
    {u v : V} (huv : (u, v) ∈ L.arcs) : L.toPerm u = v :=
  (toPerm_eq_of_isLinear hL u).trans (nextOfArcs_eq_of_mem hL.1 huv)

theorem toPerm_eq_self_of_notMem [Fintype V] {L : LinearSubdigraph V} (hL : IsLinearArcSet L.arcs)
    {u : V} (hnot : ∀ v : V, (u, v) ∉ L.arcs) : L.toPerm u = u :=
  (toPerm_eq_of_isLinear hL u).trans (nextOfArcs_eq_self_of_notMem hnot)

/-- Directed cycle containing arc `e` in `L`. -/
noncomputable def cycleOfArc [Fintype V] (L : LinearSubdigraph V) (e : V × V) : Finset (V × V) :=
  by classical exact L.arcs.filter fun e' ↦ L.toPerm.SameCycle e.1 e'.1

@[simp, grind =] theorem mem_cycleOfArc_iff [Fintype V] {L : LinearSubdigraph V} {e e' : V × V} :
    e' ∈ L.cycleOfArc e ↔ e' ∈ L.arcs ∧ L.toPerm.SameCycle e.1 e'.1 := by
  classical simp [cycleOfArc]

/-- The finset `c(L)` of directed cycle components of `L`. -/
@[expose] noncomputable def cycles [Fintype V] (L : LinearSubdigraph V) : Finset (Finset (V × V)) :=
  L.arcs.image L.cycleOfArc

theorem cycles_def [Fintype V] (L : LinearSubdigraph V) :
    L.cycles = L.arcs.image L.cycleOfArc := by rfl

@[simp, grind =] theorem mem_cycles_iff [Fintype V] {L : LinearSubdigraph V}
    {Z : Finset (V × V)} : Z ∈ L.cycles ↔ ∃ e ∈ L.arcs, L.cycleOfArc e = Z := Finset.mem_image

/-- Number of components `p(L)` of a linear subdigraph `L`. -/
@[expose] noncomputable def componentCount [Fintype V] (L : LinearSubdigraph V) : ℕ := L.cycles.card

theorem componentCount_def [Fintype V] (L : LinearSubdigraph V) :
    L.componentCount = L.cycles.card := by rfl

theorem mem_cycleOfArc_self [Fintype V] {L : LinearSubdigraph V} {e : V × V}
    (he : e ∈ L.arcs) : e ∈ L.cycleOfArc e := by
  classical
  simp [cycleOfArc, he, Equiv.Perm.SameCycle.rfl]

theorem cycleOfArc_eq_of_mem [Fintype V] {L : LinearSubdigraph V} {e e' : V × V}
    (h : e' ∈ L.cycleOfArc e) : L.cycleOfArc e' = L.cycleOfArc e := by
  classical
  simp only [cycleOfArc, Finset.mem_filter] at h ⊢
  ext a
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  exact ⟨fun ha ↦ h.2.trans ha, fun ha ↦ h.2.symm.trans ha⟩

theorem biUnion_cycles_eq_arcs [Fintype V] (L : LinearSubdigraph V) :
    L.cycles.biUnion id = L.arcs := by
  ext e
  simp only [cycles, Finset.mem_biUnion, Finset.mem_image, id_eq]
  refine ⟨?_, fun he ↦ ⟨L.cycleOfArc e, ⟨e, he, rfl⟩, mem_cycleOfArc_self he⟩⟩
  rintro ⟨Z, ⟨e₀, _, rfl⟩, heZ⟩
  classical exact (Finset.mem_filter.mp heZ).1

theorem pairwiseDisjoint_cycles [Fintype V] (L : LinearSubdigraph V) :
    (L.cycles : Set (Finset (V × V))).PairwiseDisjoint id := by
  intro Z₁ hZ₁ Z₂ hZ₂ hne
  rcases Finset.mem_image.mp hZ₁ with ⟨e₁, _, rfl⟩
  rcases Finset.mem_image.mp hZ₂ with ⟨e₂, _, rfl⟩
  refine Finset.disjoint_left.mpr fun e he1 he2 ↦ hne ?_
  rw [← cycleOfArc_eq_of_mem he1, ← cycleOfArc_eq_of_mem he2]

end LinearSubdigraph

namespace SignedDigraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate for `L` to be a linear subdigraph of `S` of order `k`. -/
@[expose] def IsLinearSubdigraph (S : SignedDigraph V) (k : ℕ) (L : LinearSubdigraph V) : Prop :=
  (∀ e ∈ L.arcs, S.digraph.Adj e.1 e.2) ∧
    LinearSubdigraph.IsLinearArcSet L.arcs ∧ L.arcs.card = k

omit [Fintype V] in
theorem isLinearSubdigraph_def (S : SignedDigraph V) (k : ℕ) (L : LinearSubdigraph V) :
    S.IsLinearSubdigraph k L ↔ (∀ e ∈ L.arcs, S.digraph.Adj e.1 e.2) ∧
      LinearSubdigraph.IsLinearArcSet L.arcs ∧ L.arcs.card = k := Iff.rfl

/-- Finite set `\pounds_k(S)` of all linear subdigraphs of `S` of order `k`. -/
noncomputable def linearSubdigraphs (S : SignedDigraph V) (k : ℕ) :
    Finset (LinearSubdigraph V) := by
  classical
  exact ((Finset.univ : Finset (V × V)).powersetCard k).image LinearSubdigraph.mk |>.filter
    (S.IsLinearSubdigraph k)

@[simp, grind =] theorem mem_linearSubdigraphs_iff {S : SignedDigraph V} {k : ℕ}
    {L : LinearSubdigraph V} :
    L ∈ S.linearSubdigraphs k ↔ S.IsLinearSubdigraph k L := by
  classical
  simp only [linearSubdigraphs, Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, and_iff_right_iff_imp]
  intro hL
  exact ⟨L.arcs, hL.2.2, LinearSubdigraph.ext rfl⟩

/-- Sign product `s(Z)` of the arcs in a cycle component `Z : Finset (V × V)`. -/
@[expose] def cycleSign (S : SignedDigraph V) (Z : Finset (V × V)) : ℤ :=
  ∏ e ∈ Z, S.sign e.1 e.2

omit [Fintype V] [DecidableEq V] in
theorem cycleSign_def (S : SignedDigraph V) (Z : Finset (V × V)) :
    S.cycleSign Z = ∏ e ∈ Z, S.sign e.1 e.2 := by rfl

/-- Total sign product `∏_{Z ∈ c(L)} s(Z)` of a linear subdigraph `L`. -/
@[expose] noncomputable def linearSign (S : SignedDigraph V) (L : LinearSubdigraph V) : ℤ :=
  ∏ Z ∈ L.cycles, S.cycleSign Z

theorem linearSign_def (S : SignedDigraph V) (L : LinearSubdigraph V) :
    S.linearSign L = ∏ Z ∈ L.cycles, S.cycleSign Z := by rfl

theorem linearSign_eq_prod_arcs (S : SignedDigraph V) (L : LinearSubdigraph V) :
    S.linearSign L = ∏ e ∈ L.arcs, S.sign e.1 e.2 := by
  simp only [linearSign, cycleSign]
  rw [← L.biUnion_cycles_eq_arcs]
  exact (Finset.prod_biUnion L.pairwiseDisjoint_cycles).symm

theorem cycleSign_eq_one_or_neg_one {S : SignedDigraph V} {k : ℕ} {L : LinearSubdigraph V}
    (hL : S.IsLinearSubdigraph k L) {Z : Finset (V × V)} (hZ : Z ∈ L.cycles) :
    S.cycleSign Z = 1 ∨ S.cycleSign Z = -1 := by
  classical
  rcases Finset.mem_image.mp hZ with ⟨e₀, _, rfl⟩
  have hsq : S.cycleSign (L.cycleOfArc e₀) * S.cycleSign (L.cycleOfArc e₀) = 1 := by
    rw [cycleSign, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun e he ↦ sign_sq_of_adj (hL.1 e (Finset.mem_filter.mp he).1)
  exact sq_eq_one_iff.mp (by simpa [sq] using hsq)

theorem linearSign_eq_one_or_neg_one {S : SignedDigraph V} {k : ℕ} {L : LinearSubdigraph V}
    (hL : S.IsLinearSubdigraph k L) : S.linearSign L = 1 ∨ S.linearSign L = -1 := by
  have hsq : S.linearSign L ^ 2 = 1 := by
    rw [linearSign_eq_prod_arcs, sq, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun e he ↦ sign_sq_of_adj (hL.1 e he)
  exact sq_eq_one_iff.mp hsq

section SachsProofHelpers

private noncomputable def permOrbits {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) : Finset (Finset α) :=
  (Finset.univ : Finset α).image fun x ↦ Finset.univ.filter fun y ↦ τ.SameCycle x y

private theorem card_permOrbits_eq_fixed_add_cycleFactors {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) :
    (permOrbits τ).card =
      (Finset.univ.filter fun x : α ↦ τ x = x).card + τ.cycleFactorsFinset.card := by
  let fixed : Finset α := Finset.univ.filter fun x ↦ τ x = x
  let singleOrbits : Finset (Finset α) := fixed.image singleton
  let cycOrbits : Finset (Finset α) := τ.cycleFactorsFinset.image Equiv.Perm.support
  have hdisj : Disjoint singleOrbits cycOrbits := by
    refine Finset.disjoint_left.mpr fun O hO1 hO2 ↦ ?_
    rcases Finset.mem_image.mp hO1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hO2 with ⟨c, hc, hEq⟩
    have h2 : 2 ≤ c.support.card :=
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
    have h1 : c.support.card = 1 := by rw [hEq, Finset.card_singleton]
    omega
  have hunion : permOrbits τ = singleOrbits ∪ cycOrbits := by
    ext O
    simp only [permOrbits, singleOrbits, cycOrbits, fixed, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : τ x = x
      · left; refine ⟨x, hx, ?_⟩
        ext y
        simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hy ↦ ?_, fun hsc ↦ ?_⟩
        · subst hy; exact Equiv.Perm.SameCycle.rfl
        · rcases hsc with ⟨k, hk⟩
          rw [← hk, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hx k]
      · right; refine ⟨τ.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
          (Equiv.Perm.mem_support.mpr hx), ?_⟩
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Equiv.Perm.mem_support_cycleOf_iff' hx
    · rintro (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩)
      · refine ⟨x, ?_⟩
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hy ↦ ?_⟩
        · rw [← hk, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hx]
        · subst hy; exact Equiv.Perm.SameCycle.rfl
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp
          (lt_of_lt_of_le (by decide)
            (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support)
        have hcf : τ.cycleOf x = c := by
          have hxτ : x ∈ τ.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc hx
          have hdisj_c := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ
            (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hxτ) hc
          by_contra hne
          exact (Finset.disjoint_left.mp (hdisj_c hne).disjoint_support
            ((Equiv.Perm.mem_support_cycleOf_iff' (Equiv.Perm.mem_support.mp hxτ)).mpr .rfl)
            hx).elim
        refine ⟨x, ?_⟩
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hcf]
        exact (Equiv.Perm.mem_support_cycleOf_iff' (Equiv.Perm.mem_support.mp
          (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hx))).symm
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · exact Finset.card_image_of_injective fixed fun _ _ h ↦ Finset.singleton_injective h
  · refine Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_
    by_contra hne
    have hdisj_s := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ hc₁ hc₂ hne).disjoint_support
    rw [hEq] at hdisj_s
    have h2 : 0 < c₂.support.card := lt_of_lt_of_le (by decide)
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂).1.two_le_card_support
    obtain ⟨u, hu⟩ := Finset.card_pos.mp h2
    exact Finset.disjoint_left.mp hdisj_s hu hu

private theorem neg_one_pow_card_mul_sign_eq {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) :
    (-1 : ℤ) ^ Fintype.card α * (Equiv.Perm.sign τ : ℤ) = (-1 : ℤ) ^ (permOrbits τ).card := by
  let fixed : Finset α := Finset.univ.filter fun x ↦ τ x = x
  have hpart : (Finset.univ : Finset α) = fixed ∪ τ.support := by
    ext x; simp [fixed, Equiv.Perm.mem_support, em]
  have hdisj : Disjoint fixed τ.support := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    exact (Equiv.Perm.mem_support.mp hx2) (Finset.mem_filter.mp hx1).2
  have hsupp : τ.support = τ.cycleFactorsFinset.biUnion Equiv.Perm.support := by
    ext x
    rw [Finset.mem_biUnion]
    exact Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset
  have hcard : Fintype.card α = fixed.card + ∑ c ∈ τ.cycleFactorsFinset, c.support.card := by
    rw [← Finset.card_univ, hpart, Finset.card_union_of_disjoint hdisj, hsupp,
      Finset.card_biUnion fun c₁ hc₁ c₂ hc₂ hne ↦
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ hc₁ hc₂ hne).disjoint_support]
  have hsign : (Equiv.Perm.sign τ : ℤ) =
      ∏ c ∈ τ.cycleFactorsFinset, (-1 : ℤ) ^ (c.support.card - 1) := by
    let φ : Equiv.Perm α →* ℤ := (Units.coeHom ℤ).comp Equiv.Perm.sign
    have h1 := congrArg φ (Equiv.Perm.cycleFactorsFinset_noncommProd τ)
    rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod] at h1
    change φ τ = _
    rw [← h1]
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have h2le := hcyc.two_le_card_support
    have hsc := hcyc.sign
    simp only [φ, MonoidHom.comp_apply, Units.coeHom_apply, id_eq]
    rw [hsc, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    have hpow : (-1 : ℤ) ^ c.support.card = (-1 : ℤ) ^ (c.support.card - 1) * (-1) := by
      conv_lhs => rw [show c.support.card = (c.support.card - 1) + 1 by omega, pow_succ]
    rw [hpow]; ring
  rw [hcard, pow_add, mul_assoc, hsign]
  have hpow_sum : (-1 : ℤ) ^ ∑ c ∈ τ.cycleFactorsFinset, c.support.card =
      ∏ c ∈ τ.cycleFactorsFinset, (-1 : ℤ) ^ c.support.card := by
    induction τ.cycleFactorsFinset using Finset.induction_on with
    | empty => simp
    | insert c s hcs ih => rw [Finset.sum_insert hcs, Finset.prod_insert hcs, pow_add, ih]
  rw [hpow_sum]
  have hprod : (∏ c ∈ τ.cycleFactorsFinset, (-1 : ℤ) ^ c.support.card) *
      (∏ c ∈ τ.cycleFactorsFinset, (-1 : ℤ) ^ (c.support.card - 1)) =
      (-1 : ℤ) ^ τ.cycleFactorsFinset.card := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    have h2le := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
    rw [← pow_add]
    have hodd : Odd (c.support.card + (c.support.card - 1)) := by
      rcases Nat.even_or_odd c.support.card with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨2 * m - 1, by omega⟩
      · exact ⟨2 * m, by omega⟩
    exact hodd.neg_one_pow
  rw [hprod, ← pow_add, card_permOrbits_eq_fixed_add_cycleFactors]

private noncomputable def ofSubsetPerm (s : Finset V) (τ : Equiv.Perm s) : LinearSubdigraph V where
  arcs := (Finset.univ : Finset s).image fun x ↦ (x.1, (τ x).1)

omit [Fintype V] in
private theorem ofSubsetPerm_mem_iff {s : Finset V} {τ : Equiv.Perm s} {u v : V} :
    (u, v) ∈ (ofSubsetPerm s τ).arcs ↔ ∃ hu : u ∈ s, (τ ⟨u, hu⟩).1 = v := by
  simp only [ofSubsetPerm, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
    Subtype.exists]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨ha, rfl⟩
  · rintro ⟨hu, rfl⟩; exact ⟨u, hu, rfl, rfl⟩

omit [Fintype V] in
private theorem ofSubsetPerm_isLinear {s : Finset V} {τ : Equiv.Perm s} :
    LinearSubdigraph.IsLinearArcSet (ofSubsetPerm s τ).arcs := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (hu : u₁ = u₂)
    subst hu
    rcases ofSubsetPerm_mem_iff.mp h1 with ⟨hu1, rfl⟩
    rcases ofSubsetPerm_mem_iff.mp h2 with ⟨hu2, rfl⟩
    rfl
  · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (hv : v₁ = v₂)
    rcases ofSubsetPerm_mem_iff.mp h1 with ⟨hu1, h1'⟩
    rcases ofSubsetPerm_mem_iff.mp h2 with ⟨hu2, h2'⟩
    have hEq : τ ⟨u₁, hu1⟩ = τ ⟨u₂, hu2⟩ := Subtype.ext (h1'.trans (hv.trans h2'.symm))
    have hsub := τ.injective hEq
    have hu : u₁ = u₂ := congrArg Subtype.val hsub
    subst hu; subst hv; rfl
  · ext x
    simp only [Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      rcases ofSubsetPerm_mem_iff.mp huv with ⟨hu, rfl⟩
      exact ⟨(τ⁻¹ ⟨u, hu⟩).1, u, ofSubsetPerm_mem_iff.mpr ⟨(τ⁻¹ ⟨u, hu⟩).2, by simp⟩, rfl⟩
    · rintro ⟨u, v, huv, rfl⟩
      rcases ofSubsetPerm_mem_iff.mp huv with ⟨hu, rfl⟩
      exact ⟨(τ ⟨u, hu⟩).1, (τ (τ ⟨u, hu⟩)).1,
        ofSubsetPerm_mem_iff.mpr ⟨(τ ⟨u, hu⟩).2, rfl⟩, rfl⟩

private theorem ofSubsetPerm_toPerm {s : Finset V} (τ : Equiv.Perm s) :
    (ofSubsetPerm s τ).toPerm = τ.ofSubtype := by
  classical
  ext u
  simp only [LinearSubdigraph.toPerm, ofSubsetPerm_isLinear, ↓reduceDIte, Equiv.ofBijective_apply]
  by_cases hu : u ∈ s
  · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hu]
    exact LinearSubdigraph.nextOfArcs_eq_of_mem ofSubsetPerm_isLinear.1
      (ofSubsetPerm_mem_iff.mpr ⟨hu, rfl⟩)
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ hu]
    exact LinearSubdigraph.nextOfArcs_eq_self_of_notMem fun v hv ↦
      hu (ofSubsetPerm_mem_iff.mp hv).1

omit [Fintype V] in
private theorem sameCycle_ofSubtype_iff {s : Finset V} {τ : Equiv.Perm s} {x y : s} :
    τ.ofSubtype.SameCycle x.1 y.1 ↔ τ.SameCycle x y := by
  have hpow : ∀ n : ℤ, (τ.ofSubtype ^ n) x.1 = ((τ ^ n) x).1 := fun n ↦ by
    have hm := (Equiv.Perm.ofSubtype (p := (· ∈ s))).map_zpow τ n
    rw [← hm, Equiv.Perm.ofSubtype_apply_of_mem _ x.2]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext (by rw [← hpow k, hk])⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hpow k, hk]⟩

private theorem ofSubsetPerm_componentCount {s : Finset V} (τ : Equiv.Perm s) :
    (ofSubsetPerm s τ).componentCount = (permOrbits τ).card := by
  classical
  rw [LinearSubdigraph.componentCount_def, LinearSubdigraph.cycles]
  let f : Finset s → Finset (V × V) := fun O ↦ O.image fun x ↦ (x.1, (τ x).1)
  have hto : ∀ u v : V,
      (ofSubsetPerm s τ).toPerm.SameCycle u v ↔ τ.ofSubtype.SameCycle u v := by
    rw [ofSubsetPerm_toPerm]; exact fun _ _ ↦ .rfl
  have hmap : (ofSubsetPerm s τ).arcs.image (ofSubsetPerm s τ).cycleOfArc =
      (permOrbits τ).image f := by
    ext Z
    simp only [Finset.mem_image, ofSubsetPerm, permOrbits, f]
    constructor
    · rintro ⟨e, ⟨x, _, rfl⟩, rfl⟩
      refine ⟨Finset.univ.filter fun y ↦ τ.SameCycle x y, ⟨x, Finset.mem_univ x, rfl⟩, ?_⟩
      ext ⟨u, v⟩
      simp only [LinearSubdigraph.cycleOfArc, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨y, hy, h1, h2⟩
        refine ⟨⟨y, h1, h2⟩, ?_⟩
        exact (hto x.1 u).mpr (h1 ▸ sameCycle_ofSubtype_iff.mpr hy)
      · rintro ⟨⟨y, h1, h2⟩, hsc⟩
        exact ⟨y, sameCycle_ofSubtype_iff.mp (h1 ▸ (hto x.1 u).mp hsc), h1, h2⟩
    · rintro ⟨O, ⟨x, _, rfl⟩, rfl⟩
      refine ⟨(x.1, (τ x).1), ⟨x, Finset.mem_univ x, rfl⟩, ?_⟩
      ext ⟨u, v⟩
      simp only [LinearSubdigraph.cycleOfArc, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨y, h1, h2⟩, hsc⟩
        exact ⟨y, sameCycle_ofSubtype_iff.mp (h1 ▸ (hto x.1 u).mp hsc), h1, h2⟩
      · rintro ⟨y, hy, h1, h2⟩
        refine ⟨⟨y, h1, h2⟩, ?_⟩
        exact (hto x.1 u).mpr (h1 ▸ sameCycle_ofSubtype_iff.mpr hy)
  rw [hmap]
  refine Finset.card_image_of_injOn fun O₁ hO1 O₂ hO2 hEq ↦ ?_
  ext x
  have hiff : ∀ (O : Finset s) (x : s), x ∈ O ↔ (x.1, (τ x).1) ∈ f O := fun O x ↦ by
    simp only [f, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun hx ↦ ⟨x, hx, rfl, rfl⟩, fun ⟨y, hy, h1, _⟩ ↦ Subtype.ext h1 ▸ hy⟩
  rw [hiff O₁ x, hEq, ← hiff O₂ x]

omit [Fintype V] in
private theorem ofSubsetPerm_card_arcs {s : Finset V} (τ : Equiv.Perm s) :
    (ofSubsetPerm s τ).arcs.card = s.card := by
  rw [ofSubsetPerm,
    Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Prod.fst h)),
    Finset.card_univ, Fintype.card_coe]

omit [Fintype V] in
private theorem ofSubsetPerm_image_fst {s : Finset V} (τ : Equiv.Perm s) :
    (ofSubsetPerm s τ).arcs.image Prod.fst = s := by
  ext u
  simp [Finset.mem_image, ofSubsetPerm_mem_iff]

omit [Fintype V] in
private theorem exists_ofSubsetPerm_eq_of_isLinear {k : ℕ} {L : LinearSubdigraph V}
    (hL : LinearSubdigraph.IsLinearArcSet L.arcs) (hk : L.arcs.card = k) :
    ∃ (s : Finset V) (τ : Equiv.Perm s), s.card = k ∧ ofSubsetPerm s τ = L := by
  classical
  let s : Finset V := L.arcs.image Prod.fst
  have hscard : s.card = k := by
    rw [← hk]; exact Finset.card_image_of_injOn hL.1
  let f : s → s := fun x ↦
    let h := Finset.mem_image.mp x.2
    ⟨h.choose.2, show h.choose.2 ∈ s by
      change h.choose.2 ∈ L.arcs.image Prod.fst
      rw [hL.2.2]
      exact Finset.mem_image.mpr ⟨h.choose, h.choose_spec.1, rfl⟩⟩
  have hf_mem : ∀ x : s, (x.1, (f x).1) ∈ L.arcs := fun x ↦ by
    have hs := (Finset.mem_image.mp x.2).choose_spec
    have hp : (Finset.mem_image.mp x.2).choose = (x.1, (f x).1) := Prod.ext hs.2 rfl
    exact hp ▸ hs.1
  have hfinj : Function.Injective f := fun x y hxy ↦ by
    have hx := hf_mem x; have hy := hf_mem y
    have hsnd : (f x).1 = (f y).1 := congrArg Subtype.val hxy
    exact Subtype.ext (congrArg Prod.fst (hL.2.1 hx hy hsnd))
  let τ : Equiv.Perm s := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, rfl⟩)
  refine ⟨s, τ, hscard, LinearSubdigraph.ext ?_⟩
  ext ⟨u, v⟩
  rw [ofSubsetPerm_mem_iff]
  constructor
  · rintro ⟨hu, rfl⟩; exact hf_mem ⟨u, hu⟩
  · intro huv
    have hu : u ∈ s := Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩
    refine ⟨hu, ?_⟩
    exact congrArg Prod.snd (hL.1 (hf_mem ⟨u, hu⟩) huv rfl)

end SachsProofHelpers

/-- Directed Sachs coefficient formula: for any finite signed digraph `S` and `k : ℕ`, the
`k`-th coefficient `c_k` of `φ_S(x) = x^n + c_1 x^{n-1} + ⋯ + c_n` equals
`∑_{L ∈ \pounds_k(S)} (-1)^{p(L)} ∏_{Z ∈ c(L)} s(Z)`. -/
theorem skewCharpolyCoeff_eq_sum_linearSubdigraphs (S : SignedDigraph V) (k : ℕ) :
    (S.adjMatrix ℝ).skewCharpolyCoeff k =
      ∑ L ∈ S.linearSubdigraphs k,
        (-1 : ℝ) ^ L.componentCount * ∏ Z ∈ L.cycles, (S.cycleSign Z : ℝ) := by
  classical
  by_cases hle : k ≤ Fintype.card V
  · rw [Matrix.skewCharpolyCoeff_eq_sum_minors (S.adjMatrix ℝ) hle]
    have hmin : ∀ (s : Finset V), s ∈ Finset.univ.powersetCard k →
        (-1 : ℝ) ^ k * ((S.adjMatrix ℝ).submatrix (Subtype.val : s → V) Subtype.val).det =
          ∑ τ ∈ (Finset.univ.filter fun τ : Equiv.Perm s ↦ ∀ x : s, S.digraph.Adj x.1 (τ x).1),
            (-1 : ℝ) ^ (ofSubsetPerm s τ).componentCount *
              ((S.linearSign (ofSubsetPerm s τ) : ℤ) : ℝ) := by
      intro s hs
      have hscard : s.card = k := (Finset.mem_powersetCard.mp hs).2
      rw [← Matrix.det_transpose, Matrix.det_apply]
      have hsub : ∑ τ : Equiv.Perm s, Equiv.Perm.sign τ •
          ∏ x : s, ((S.adjMatrix ℝ).submatrix (Subtype.val : s → V) Subtype.val)ᵀ (τ x) x =
          ∑ τ ∈ (Finset.univ.filter fun τ : Equiv.Perm s ↦ ∀ x : s, S.digraph.Adj x.1 (τ x).1),
            (Equiv.Perm.sign τ : ℝ) * ∏ x : s, (S.sign x.1 (τ x).1 : ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun τ _ ↦ ?_
          simp [Units.smul_def, zsmul_eq_mul, adjMatrix_apply]
        · intro τ _ hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
          rcases hnot with ⟨x, hx⟩
          let M : Matrix s s ℝ := ((S.adjMatrix ℝ).submatrix Subtype.val Subtype.val)ᵀ
          have h0 : M (τ x) x = 0 := by simp [M, adjMatrix_apply, sign_eq_zero_iff.mpr hx]
          rw [Finset.prod_eq_zero (f := fun y : s ↦ M (τ y) y) (Finset.mem_univ x) h0, smul_zero]
      rw [hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hsign_int : (-1 : ℝ) ^ k * (Equiv.Perm.sign τ : ℝ) =
          (-1 : ℝ) ^ (ofSubsetPerm s τ).componentCount := by
        have hz := congrArg (Int.cast (R := ℝ)) (neg_one_pow_card_mul_sign_eq τ)
        simpa [hscard, Fintype.card_coe, ofSubsetPerm_componentCount] using hz
      have hprod_arcs : (∏ x : s, (S.sign x.1 (τ x).1 : ℝ)) =
          ((S.linearSign (ofSubsetPerm s τ) : ℤ) : ℝ) := by
        rw [linearSign_eq_prod_arcs, ofSubsetPerm]
        push_cast
        rw [Finset.prod_image (fun x _ y _ h ↦ Subtype.ext (congrArg Prod.fst h))]
      rw [← mul_assoc, hsign_int, hprod_arcs]
    rw [Finset.mul_sum, Finset.sum_congr rfl hmin]
    have hsigma : ∑ x ∈ Finset.univ.powersetCard k,
        ∑ τ ∈ (Finset.univ.filter fun τ : Equiv.Perm x ↦ ∀ y : x, S.digraph.Adj y.1 (τ y).1),
          (-1 : ℝ) ^ (ofSubsetPerm x τ).componentCount *
            ((S.linearSign (ofSubsetPerm x τ) : ℤ) : ℝ) =
        ∑ p ∈ (Finset.univ.powersetCard k).sigma (fun s ↦
          Finset.univ.filter fun τ : Equiv.Perm s ↦ ∀ y : s, S.digraph.Adj y.1 (τ y).1),
          (-1 : ℝ) ^ (ofSubsetPerm p.1 p.2).componentCount *
            ((S.linearSign (ofSubsetPerm p.1 p.2) : ℤ) : ℝ) :=
      Finset.sum_sigma' _ _ _
    rw [hsigma]
    refine Finset.sum_nbij (fun p : Σ s : Finset V, Equiv.Perm s ↦ ofSubsetPerm p.1 p.2)
      ?_ ?_ ?_ ?_
    · intro ⟨s, τ⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hs, hτ⟩
      refine mem_linearSubdigraphs_iff.mpr ⟨fun e he ↦ ?_, ofSubsetPerm_isLinear,
        (ofSubsetPerm_card_arcs τ).trans (Finset.mem_powersetCard.mp hs).2⟩
      rcases ofSubsetPerm_mem_iff.mp he with ⟨hx, hval⟩
      exact hval ▸ (Finset.mem_filter.mp hτ).2 ⟨e.1, hx⟩
    · intro ⟨s₁, τ₁⟩ _ ⟨s₂, τ₂⟩ _ hEq
      dsimp only at hEq
      have hs : s₁ = s₂ := by rw [← ofSubsetPerm_image_fst τ₁, ← ofSubsetPerm_image_fst τ₂, hEq]
      subst hs
      congr 1; ext x
      have hmem : (x.1, (τ₁ x).1) ∈ (ofSubsetPerm s₁ τ₂).arcs := by
        rw [← hEq]; exact ofSubsetPerm_mem_iff.mpr ⟨x.2, rfl⟩
      exact (ofSubsetPerm_mem_iff.mp hmem).2.symm
    · intro L hL
      have hL' := mem_linearSubdigraphs_iff.mp (Finset.mem_coe.mp hL)
      obtain ⟨s, τ, hscard, hEq⟩ := exists_ofSubsetPerm_eq_of_isLinear hL'.2.1 hL'.2.2
      refine ⟨⟨s, τ⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hscard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ τ, fun x ↦ ?_⟩⟩), hEq⟩
      exact hL'.1 (x.1, (τ x).1) (hEq ▸ ofSubsetPerm_mem_iff.mpr ⟨x.2, rfl⟩)
    · intro ⟨s, τ⟩ _
      simp [linearSign]
  · rw [Matrix.skewCharpolyCoeff_of_gt (S.adjMatrix ℝ) (Nat.lt_of_not_le hle)]
    symm
    refine Finset.sum_eq_zero fun L hL ↦ ?_
    have hL' := mem_linearSubdigraphs_iff.mp hL
    have hle_v : L.arcs.card ≤ Fintype.card V :=
      (Finset.card_image_of_injOn hL'.2.1.1).symm.trans_le (Finset.card_le_univ _)
    have := hL'.2.2; omega

end SignedDigraph

end SachsAndBalance

end Papers.arxiv_1309_6266
