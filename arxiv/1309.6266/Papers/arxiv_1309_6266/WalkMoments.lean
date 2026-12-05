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

public import Papers.arxiv_1309_6266.SchurKronecker
public import Papers.arxiv_1309_6266.ZeroEnergyExamples

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Signed Walk Moments and McClelland-Type Energy Inequality

This module formalizes the first half of Section 5 of S. Pirzada and Mushtaq A. Bhat,
*Energy of signed digraphs* (`arXiv:1309.6266v1`), under standard Lean axioms.

## Main declarations

- **Arc counts, signed walks, and trace formulas**: `SignedDigraph.arcCount`,
  `SignedDigraph.posArcCount`, `SignedDigraph.negArcCount`,
  `SignedDigraph.arcCount_eq_posArcCount_add_negArcCount`, `SignedDigraph.IsWalkOfLength`,
  `SignedDigraph.walkSign`, `SignedDigraph.posWalkCount`, `SignedDigraph.negWalkCount`,
  `SignedDigraph.posClosedWalkCount`, `SignedDigraph.negClosedWalkCount`,
  `SignedDigraph.adjMatrix_pow_apply_eq_posWalkCount_sub_negWalkCount`,
  `SignedDigraph.exists_schur_adjMatrix_equiv`,
  `SignedDigraph.sum_eigenvalues_pow_eq_closedWalkCount_sub`.
- **Eigenvalue moment bounds and McClelland-type inequality**:
  `SignedDigraph.sum_eigenvalues_re_sq_sub_im_sq`,
  `SignedDigraph.sum_eigenvalues_re_sq_add_im_sq_le_arcCount`,
  `SignedDigraph.arcCount_add_closedWalkDiff_nonneg`,
  `SignedDigraph.energy_le_mcclelland`, `posMatching`, `negMatching`,
  `posMatching_eigenvalues`, `negMatching_eigenvalues`,
  `posMatching_energy_eq_mcclelland`, `negMatching_energy_eq_mcclelland`,
  `SignedDigraph.IsSkewSymmetric.energy_eq_mcclelland`,
  `SignedDigraph.skewStar_energy_eq_mcclelland`,
  `SignedSimpleGraph.energy_le_mcclelland`.

## Source correspondence

- Section 5 (`arXiv:1309.6266v1`, lines 368–398):
  - Theorem 5.1: `SignedDigraph.adjMatrix_pow_apply_eq_posWalkCount_sub_negWalkCount`.
  - Corollary 5.2: `SignedDigraph.sum_eigenvalues_pow_eq_closedWalkCount_sub`.
  - Lemma 5.3 `(I)` & `(II)`: `SignedDigraph.sum_eigenvalues_re_sq_sub_im_sq` and
    `SignedDigraph.sum_eigenvalues_re_sq_add_im_sq_le_arcCount`.
  - Theorem 5.4: `SignedDigraph.energy_le_mcclelland`.
  - Remark 5.5 `(I)` & `(II)`: `posMatching_eigenvalues`, `negMatching_eigenvalues`,
    `posMatching_energy_eq_mcclelland`, `negMatching_energy_eq_mcclelland`,
    `SignedDigraph.IsSkewSymmetric.energy_eq_mcclelland`,
    `SignedDigraph.skewStar_energy_eq_mcclelland`, and `SignedSimpleGraph.energy_le_mcclelland`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_1309_6266

/-! ### 1. Arc Counts, Signed Walks, Theorem 5.1, and Corollary 5.2 -/

namespace SignedDigraph

section WalksAndTraces

variable {V : Type*}

/-- Total number of directed arcs `a` of a finite signed digraph `S`. -/
noncomputable def arcCount [Fintype V] (S : SignedDigraph V) : ℕ := S.digraph.arcCount

theorem arcCount_def [Fintype V] (S : SignedDigraph V) : S.arcCount = S.digraph.arcCount := by rfl

/-- Number of positive arcs `a⁺` of a finite signed digraph `S`. -/
noncomputable def posArcCount [Fintype V] (S : SignedDigraph V) : ℕ := S.posDigraph.arcCount

theorem posArcCount_def [Fintype V] (S : SignedDigraph V) :
    S.posArcCount = S.posDigraph.arcCount := by rfl

/-- Number of negative arcs `a⁻` of a finite signed digraph `S`. -/
noncomputable def negArcCount [Fintype V] (S : SignedDigraph V) : ℕ := S.negDigraph.arcCount

theorem negArcCount_def [Fintype V] (S : SignedDigraph V) :
    S.negArcCount = S.negDigraph.arcCount := by rfl

theorem arcCount_eq_card_filter [Fintype V] (S : SignedDigraph V) :
    S.arcCount = (Finset.univ.filter fun e : V × V ↦ (S.arcSign e.1 e.2).isSome).card := by
  classical
  rw [arcCount_def, Digraph.arcCount_eq_card_filter]
  congr 1; ext e; simp

theorem posArcCount_eq_card_filter [Fintype V] (S : SignedDigraph V) :
    S.posArcCount = (Finset.univ.filter fun e : V × V ↦ S.arcSign e.1 e.2 = some .pos).card := by
  classical
  rw [posArcCount_def, Digraph.arcCount_eq_card_filter]
  congr 1; ext e; simp

theorem negArcCount_eq_card_filter [Fintype V] (S : SignedDigraph V) :
    S.negArcCount = (Finset.univ.filter fun e : V × V ↦ S.arcSign e.1 e.2 = some .neg).card := by
  classical
  rw [negArcCount_def, Digraph.arcCount_eq_card_filter]
  congr 1; ext e; simp

/-- Total arc count decomposes into positive plus negative arcs (`a = a⁺ + a⁻`). -/
theorem arcCount_eq_posArcCount_add_negArcCount [Fintype V] (S : SignedDigraph V) :
    S.arcCount = S.posArcCount + S.negArcCount := by
  have hsup : S.digraph = S.posDigraph ⊔ S.negDigraph := by
    ext u v
    change (S.arcSign u v).isSome ↔ S.posDigraph.Adj u v ∨ S.negDigraph.Adj u v
    rw [posDigraph_adj, negDigraph_adj]
    rcases S.arcSign u v with _ | (_ | _) <;> simp
  have hdisj : Disjoint S.posDigraph S.negDigraph := by
    rw [disjoint_iff]; ext u v
    change (S.posDigraph.Adj u v ∧ S.negDigraph.Adj u v) ↔ False
    rw [posDigraph_adj, negDigraph_adj]
    rcases S.arcSign u v with _ | (_ | _) <;> simp
  rw [arcCount_def, posArcCount_def, negArcCount_def, hsup,
    Digraph.arcCount_sup_of_disjoint hdisj]

/-- Summing the squared adjacency signs over all ordered vertex pairs equals `S.arcCount`. -/
theorem sum_sign_sq_eq_arcCount [Fintype V] (S : SignedDigraph V) :
    (∑ u : V, ∑ v : V, (S.sign u v : ℝ) ^ 2) = (S.arcCount : ℝ) := by
  rw [arcCount_eq_card_filter, ← Fintype.sum_prod_type']
  have hterm : ∀ e : V × V, (S.sign e.1 e.2 : ℝ) ^ 2 =
      if (S.arcSign e.1 e.2).isSome then 1 else 0 := by
    intro e
    by_cases h : (S.arcSign e.1 e.2).isSome
    · have hsq := sign_sq_of_adj ((S.digraph_adj e.1 e.2).mpr h)
      have hsqR : (S.sign e.1 e.2 : ℝ) ^ 2 = 1 := by exact_mod_cast (by simpa [sq] using hsq)
      simp [h, hsqR]
    · simp [h, sign_eq_zero_iff.mpr (by rwa [digraph_adj])]
  simp_rw [hterm]
  simp [Finset.sum_boole]

/-- Predicate that a vertex sequence `w : Fin (l + 1) → V` is a directed walk of length `l` from
`u` to `v` in `S`. -/
def IsWalkOfLength (S : SignedDigraph V) (l : ℕ) (u v : V) (w : Fin (l + 1) → V) : Prop :=
  w 0 = u ∧ w (Fin.last l) = v ∧ ∀ i : Fin l, S.digraph.Adj (w i.castSucc) (w i.succ)

theorem isWalkOfLength_def (S : SignedDigraph V) (l : ℕ) (u v : V) (w : Fin (l + 1) → V) :
    S.IsWalkOfLength l u v w =
      (w 0 = u ∧ w (Fin.last l) = v ∧ ∀ i : Fin l, S.digraph.Adj (w i.castSucc) (w i.succ)) := by
  rfl

@[simp, grind =] theorem isWalkOfLength_iff {S : SignedDigraph V} {l : ℕ} {u v : V}
    {w : Fin (l + 1) → V} :
    S.IsWalkOfLength l u v w ↔
      w 0 = u ∧ w (Fin.last l) = v ∧ ∀ i : Fin l, S.digraph.Adj (w i.castSucc) (w i.succ) := by
  rfl

/-- Product of arc signs along a vertex sequence `w : Fin (l + 1) → V`. -/
def walkSign (S : SignedDigraph V) {l : ℕ} (w : Fin (l + 1) → V) : ℤ :=
  ∏ i : Fin l, S.sign (w i.castSucc) (w i.succ)

theorem walkSign_def (S : SignedDigraph V) {l : ℕ} (w : Fin (l + 1) → V) :
    S.walkSign w = ∏ i : Fin l, S.sign (w i.castSucc) (w i.succ) := by rfl

@[simp, grind =] theorem walkSign_apply (S : SignedDigraph V) {l : ℕ} (w : Fin (l + 1) → V) :
    S.walkSign w = ∏ i : Fin l, S.sign (w i.castSucc) (w i.succ) := by rfl

theorem walkSign_eq_one_or_neg_one {S : SignedDigraph V} {l : ℕ} {u v : V}
    {w : Fin (l + 1) → V} (hw : S.IsWalkOfLength l u v w) :
    S.walkSign w = 1 ∨ S.walkSign w = -1 := by
  rw [isWalkOfLength_iff] at hw
  refine sq_eq_one_iff.mp ?_
  rw [walkSign_apply, sq, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ sign_sq_of_adj (hw.2.2 i)

/-- Number of positive walks `w⁺_{u,v}(l)` of length `l` from `u` to `v` in `S`. -/
noncomputable def posWalkCount (S : SignedDigraph V) (l : ℕ) (u v : V) : ℕ :=
  {w : Fin (l + 1) → V | S.IsWalkOfLength l u v w ∧ S.walkSign w = 1}.ncard

theorem posWalkCount_def (S : SignedDigraph V) (l : ℕ) (u v : V) :
    S.posWalkCount l u v =
      {w : Fin (l + 1) → V | S.IsWalkOfLength l u v w ∧ S.walkSign w = 1}.ncard := by
  rfl

theorem posWalkCount_eq_card_filter [Fintype V] (S : SignedDigraph V) (l : ℕ) (u v : V)
    [DecidablePred fun w : Fin (l + 1) → V ↦ S.IsWalkOfLength l u v w ∧ S.walkSign w = 1] :
    S.posWalkCount l u v =
      (Finset.univ.filter fun w : Fin (l + 1) → V ↦
        S.IsWalkOfLength l u v w ∧ S.walkSign w = 1).card := by
  rw [posWalkCount_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp

/-- Number of negative walks `w⁻_{u,v}(l)` of length `l` from `u` to `v` in `S`. -/
noncomputable def negWalkCount (S : SignedDigraph V) (l : ℕ) (u v : V) : ℕ :=
  {w : Fin (l + 1) → V | S.IsWalkOfLength l u v w ∧ S.walkSign w = -1}.ncard

theorem negWalkCount_def (S : SignedDigraph V) (l : ℕ) (u v : V) :
    S.negWalkCount l u v =
      {w : Fin (l + 1) → V | S.IsWalkOfLength l u v w ∧ S.walkSign w = -1}.ncard := by
  rfl

theorem negWalkCount_eq_card_filter [Fintype V] (S : SignedDigraph V) (l : ℕ) (u v : V)
    [DecidablePred fun w : Fin (l + 1) → V ↦ S.IsWalkOfLength l u v w ∧ S.walkSign w = -1] :
    S.negWalkCount l u v =
      (Finset.univ.filter fun w : Fin (l + 1) → V ↦
        S.IsWalkOfLength l u v w ∧ S.walkSign w = -1).card := by
  rw [negWalkCount_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp

/-- Number of positive closed walks `c⁺_m` of length `m` in `S`. -/
noncomputable def posClosedWalkCount [Fintype V] (S : SignedDigraph V) (m : ℕ) : ℕ :=
  ∑ u : V, S.posWalkCount m u u

theorem posClosedWalkCount_def [Fintype V] (S : SignedDigraph V) (m : ℕ) :
    S.posClosedWalkCount m = ∑ u : V, S.posWalkCount m u u := by rfl

/-- Number of negative closed walks `c⁻_m` of length `m` in `S`. -/
noncomputable def negClosedWalkCount [Fintype V] (S : SignedDigraph V) (m : ℕ) : ℕ :=
  ∑ u : V, S.negWalkCount m u u

theorem negClosedWalkCount_def [Fintype V] (S : SignedDigraph V) (m : ℕ) :
    S.negClosedWalkCount m = ∑ u : V, S.negWalkCount m u u := by rfl

private theorem sum_walkSign_endpoints_eq_pos_sub_neg [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (l : ℕ) (u v : V) :
    (∑ w ∈ (Finset.univ : Finset (Fin (l + 1) → V)).filter
        (fun w ↦ w 0 = u ∧ w (Fin.last l) = v), S.walkSign w) =
      (S.posWalkCount l u v : ℤ) - (S.negWalkCount l u v : ℤ) := by
  classical
  let E := (Finset.univ : Finset (Fin (l + 1) → V)).filter (fun w ↦ w 0 = u ∧ w (Fin.last l) = v)
  let W := (Finset.univ : Finset (Fin (l + 1) → V)).filter (fun w ↦ S.IsWalkOfLength l u v w)
  have hEW : ∑ w ∈ E, S.walkSign w = ∑ w ∈ W, S.walkSign w := by
    rw [← Finset.sum_filter_add_sum_filter_not E (fun w ↦ S.IsWalkOfLength l u v w)]
    have hfilter : E.filter (fun w ↦ S.IsWalkOfLength l u v w) = W := by
      ext w; simp only [E, W, Finset.mem_filter, Finset.mem_univ, true_and, isWalkOfLength_iff]
      tauto
    have hzero : ∑ w ∈ E.filter (fun w ↦ ¬ S.IsWalkOfLength l u v w), S.walkSign w = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, isWalkOfLength_iff] at hw
      have hnot : ¬ ∀ i : Fin l, S.digraph.Adj (w i.castSucc) (w i.succ) := fun ha ↦
        hw.2 ⟨hw.1.1, hw.1.2, ha⟩
      push Not at hnot; rcases hnot with ⟨i, hi⟩
      exact walkSign_apply S w ▸ Finset.prod_eq_zero (Finset.mem_univ i) (sign_eq_zero_iff.mpr hi)
    rw [hfilter, hzero, add_zero]
  change ∑ w ∈ E, S.walkSign w = _
  rw [hEW, ← Finset.sum_filter_add_sum_filter_not W (fun w ↦ S.walkSign w = 1)]
  have hpos_set : W.filter (fun w ↦ S.walkSign w = 1) =
      Finset.univ.filter (fun w ↦ S.IsWalkOfLength l u v w ∧ S.walkSign w = 1) := by ext w; simp [W]
  have hneg_set : W.filter (fun w ↦ ¬ S.walkSign w = 1) =
      Finset.univ.filter (fun w ↦ S.IsWalkOfLength l u v w ∧ S.walkSign w = -1) := by
    ext w; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hw, hne⟩ ↦ ⟨hw, (walkSign_eq_one_or_neg_one hw).resolve_left hne⟩,
      fun ⟨hw, hneg⟩ ↦ ⟨hw, by omega⟩⟩
  have hsum1 : ∑ w ∈ W.filter (fun w ↦ S.walkSign w = 1), S.walkSign w =
      (S.posWalkCount l u v : ℤ) := by
    rw [Finset.sum_congr rfl (fun w hw ↦ (Finset.mem_filter.mp hw).2), Finset.sum_const,
      hpos_set, ← posWalkCount_eq_card_filter]; simp
  have hsum2 : ∑ w ∈ W.filter (fun w ↦ ¬ S.walkSign w = 1), S.walkSign w =
      -(S.negWalkCount l u v : ℤ) := by
    rw [hneg_set, Finset.sum_congr rfl (fun w hw ↦ (Finset.mem_filter.mp hw).2.2),
      Finset.sum_const, ← negWalkCount_eq_card_filter]; simp
  rw [hsum1, hsum2, sub_eq_add_neg]

private theorem adjMatrix_int_pow_apply_eq_sum_walkSign [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (l : ℕ) (u v : V) :
    ((S.adjMatrix ℤ) ^ l) u v =
      ∑ w ∈ (Finset.univ : Finset (Fin (l + 1) → V)).filter
        (fun w ↦ w 0 = u ∧ w (Fin.last l) = v), S.walkSign w := by
  induction l generalizing v with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Fin.last_zero, walkSign_apply, Finset.univ_eq_empty,
      Finset.prod_empty, Finset.sum_const]
    by_cases huv : u = v
    · subst huv
      have hsing : (Finset.univ : Finset (Fin 1 → V)).filter (fun w ↦ w 0 = u) = {fun _ ↦ u} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hw ↦ funext fun i ↦ (Fin.eq_zero i) ▸ hw, fun hw ↦ congrFun hw 0⟩
      simp [and_self, hsing]
    · have hemp : (Finset.univ : Finset (Fin 1 → V)).filter (fun w ↦ w 0 = u ∧ w 0 = v) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
        exact ⟨fun ⟨h1, h2⟩ ↦ huv (h1.symm.trans h2), False.elim⟩
      simp [huv, hemp]
  | succ l ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, adjMatrix_apply, Int.cast_id, Finset.sum_mul]
    have hcongr : ∑ x : V, ∑ i ∈ (Finset.univ : Finset (Fin (l + 1) → V)).filter
          (fun i ↦ i 0 = u ∧ i (Fin.last l) = x), S.walkSign i * S.sign x v =
        ∑ x : V, ∑ i ∈ (Finset.univ : Finset (Fin (l + 1) → V)).filter
          (fun i ↦ i 0 = u ∧ i (Fin.last l) = x),
            S.walkSign i * S.sign (i (Fin.last l)) v :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2.2]
    rw [hcongr, ← Finset.sum_biUnion]
    · symm
      refine Finset.sum_bij (fun (w : Fin (l + 2) → V) _ ↦ Fin.init w) ?_ ?_ ?_ ?_
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Finset.mem_biUnion.mpr ⟨w (Fin.castSucc (Fin.last l)), Finset.mem_univ _,
          by simp [Fin.init_def, hw.1]⟩
      · intro w₁ hw₁ w₂ hw₂ hinit
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
        ext i; exact Fin.lastCases (hw₁.2.trans hw₂.2.symm) (congrFun hinit) i
      · intro w₀ hw₀
        rcases Finset.mem_biUnion.mp hw₀ with ⟨k, _, hk⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨Fin.snoc (α := fun _ ↦ V) w₀ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hk.1],
          Fin.snoc_last (α := fun _ ↦ V) v w₀⟩, by simp⟩
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rw [walkSign_apply, Fin.prod_univ_castSucc, walkSign_apply]
        congr 1; simp [Fin.init_def, Fin.succ_last, hw.2]
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun w₀ h1 h2 ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.2.symm.trans h2.2)

/-- Integral powers of the adjacency matrix count signed walks:
`[A(S)^l]_{u,v} = w⁺_{u,v}(l) - w⁻_{u,v}(l)`. -/
theorem adjMatrix_pow_apply_eq_posWalkCount_sub_negWalkCount [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (R : Type*) [Ring R] (l : ℕ) (u v : V) :
    ((S.adjMatrix R) ^ l) u v = (S.posWalkCount l u v : R) - (S.negWalkCount l u v : R) := by
  have hZ : ((S.adjMatrix ℤ) ^ l) u v =
      (S.posWalkCount l u v : ℤ) - (S.negWalkCount l u v : ℤ) := by
    rw [adjMatrix_int_pow_apply_eq_sum_walkSign, sum_walkSign_endpoints_eq_pos_sub_neg]
  have hmap : S.adjMatrix R = (Int.castRingHom R).mapMatrix (S.adjMatrix ℤ) := by
    ext x y; change S.adjMatrix R x y = (Int.castRingHom R) (S.adjMatrix ℤ x y)
    simp [adjMatrix_apply]
  have happly : ((S.adjMatrix R) ^ l) u v = (((S.adjMatrix ℤ) ^ l) u v : R) := by
    rw [hmap, ← map_pow]; rfl
  rw [happly, hZ]; push_cast; rfl

/-- Complex Schur unitary triangularization of `S.adjMatrix ℂ` along `e : V ≃ Fin n`, bundled with
the eigenvalue multiset formula. -/
theorem exists_schur_adjMatrix_equiv [Fintype V] [DecidableEq V] (S : SignedDigraph V)
    {n : ℕ} (e : V ≃ Fin n) :
    ∃ (U T : Matrix (Fin n) (Fin n) ℂ),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      T.IsUpperTriangular ∧
      Matrix.reindex e e (S.adjMatrix ℂ) = U * T * star U ∧
      S.eigenvalues = (Finset.univ : Finset (Fin n)).val.map (fun i ↦ T i i) := by
  let A' : Matrix (Fin n) (Fin n) ℂ := Matrix.reindex e e (S.adjMatrix ℂ)
  obtain ⟨U, T, hU, hT, hEq⟩ := exists_unitary_isUpperTriangular_fin n A'
  refine ⟨U, T, hU, hT, hEq, ?_⟩
  rw [eigenvalues_def, charpoly_def, ← Matrix.charpoly_map (S.adjMatrix ℝ) (algebraMap ℝ ℂ),
    S.adjMatrix_map (algebraMap ℝ ℂ), ← Matrix.charpoly_reindex e (S.adjMatrix ℂ),
    matrix_unitary_conj_charpoly A' U T hU hEq, Matrix.charpoly_of_isUpperTriangular T hT,
    Polynomial.roots_prod _ Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp [Polynomial.roots_X_sub_C]

private theorem isUpperTriangular_pow_fin {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) (m : ℕ) : (T ^ m).IsUpperTriangular := by
  induction m with
  | zero => intro i j hij; exact Matrix.one_apply_ne (ne_of_gt (show j < i from hij))
  | succ m ih =>
    rw [pow_succ]; intro i j hij; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_ge k i with hki | hik
    · rw [ih hki, zero_mul]
    · rw [hT (lt_of_lt_of_le hij hik), mul_zero]

private theorem isUpperTriangular_pow_diag_fin {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) (m : ℕ) (i : Fin n) :
    (T ^ m) i i = T i i ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [ih, pow_succ]
    · intro k _ hki
      rcases lt_or_ge k i with hlt | hge
      · rw [isUpperTriangular_pow_fin hT m hlt, zero_mul]
      · rw [hT (lt_of_le_of_ne hge hki.symm), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot

private theorem unitary_conj_pow_fin {n : ℕ} {U T : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (m : ℕ) :
    (U * T * star U) ^ m = U * T ^ m * star U := by
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  induction m with
  | zero => simp [hU1]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc (U * T ^ m * star U) * (U * T * star U)
      _ = U * T ^ m * (star U * U) * T * star U := by simp only [Matrix.mul_assoc]
      _ = U * (T ^ m * T) * star U := by rw [hU2]; simp only [Matrix.mul_assoc, Matrix.mul_one]

private theorem reindex_pow_eq {W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (M : Matrix V V ℂ) (m : ℕ) :
    (Matrix.reindex e e M) ^ m = Matrix.reindex e e (M ^ m) := by
  induction m with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]; ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp (fun k ↦ (M ^ m) (e.symm i) k * M k (e.symm j))

/-- The `m`-th power sum of the complex eigenvalues of `S` equals `c⁺_m - c⁻_m`. -/
theorem sum_eigenvalues_pow_eq_closedWalkCount_sub [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (m : ℕ) :
    (S.eigenvalues.map (fun z : ℂ ↦ z ^ m)).sum =
      (S.posClosedWalkCount m : ℂ) - (S.negClosedWalkCount m : ℂ) := by
  obtain ⟨U, T, hU, hT, hEq, heig⟩ := S.exists_schur_adjMatrix_equiv (Fintype.equivFin V)
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hlhs : (S.eigenvalues.map (fun z : ℂ ↦ z ^ m)).sum =
      ∑ i : Fin (Fintype.card V), T i i ^ m := by rw [heig, Multiset.map_map]; rfl
  have htrT : (T ^ m).trace = ∑ i : Fin (Fintype.card V), T i i ^ m := by
    rw [Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ isUpperTriangular_pow_diag_fin hT m i
  have htrConj : ((U * T * star U) ^ m).trace = (T ^ m).trace := by
    rw [unitary_conj_pow_fin hU m, Matrix.trace_mul_comm (U * T ^ m) (star U),
      ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  have htrA : ((Matrix.reindex (Fintype.equivFin V) (Fintype.equivFin V)
        (S.adjMatrix ℂ)) ^ m).trace =
      (S.posClosedWalkCount m : ℂ) - (S.negClosedWalkCount m : ℂ) := by
    rw [reindex_pow_eq (Fintype.equivFin V) (S.adjMatrix ℂ) m, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [(Fintype.equivFin V).symm.sum_comp (fun u ↦ ((S.adjMatrix ℂ) ^ m) u u)]
    simp_rw [S.adjMatrix_pow_apply_eq_posWalkCount_sub_negWalkCount ℂ m]
    rw [Finset.sum_sub_distrib, posClosedWalkCount_def, negClosedWalkCount_def]
    push_cast; rfl
  rw [hlhs, ← htrT, ← htrConj, ← hEq, htrA]

end WalksAndTraces

/-! ### 2. Lemma 5.3, Theorem 5.4 (McClelland Bound), and Remark 5.5 -/

section McClellandBound

variable {V : Type*}

private theorem star_mul_self_re (w : ℂ) : (star w * w).re = w.re ^ 2 + w.im ^ 2 := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, sq]
  ring

private theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Difference of squared real and imaginary eigenvalue parts:
`∑ (Re z_j)^2 - ∑ (Im z_j)^2 = c⁺_2 - c⁻_2`. -/
theorem sum_eigenvalues_re_sq_sub_im_sq [Fintype V] [DecidableEq V] (S : SignedDigraph V) :
    (S.eigenvalues.map (fun z : ℂ ↦ z.re ^ 2)).sum -
      (S.eigenvalues.map (fun z : ℂ ↦ z.im ^ 2)).sum =
      (S.posClosedWalkCount 2 : ℝ) - (S.negClosedWalkCount 2 : ℝ) := by
  have h := congrArg Complex.re (S.sum_eigenvalues_pow_eq_closedWalkCount_sub 2)
  have hrhs : (((S.posClosedWalkCount 2 : ℂ) - (S.negClosedWalkCount 2 : ℂ))).re =
      (S.posClosedWalkCount 2 : ℝ) - (S.negClosedWalkCount 2 : ℝ) := by simp
  have hlhs : ((S.eigenvalues.map (fun z : ℂ ↦ z ^ 2)).sum).re =
      (S.eigenvalues.map (fun z : ℂ ↦ z.re ^ 2)).sum -
        (S.eigenvalues.map (fun z : ℂ ↦ z.im ^ 2)).sum := by
    change Complex.reAddGroupHom ((S.eigenvalues.map (fun z : ℂ ↦ z ^ 2)).sum) = _
    rw [AddMonoidHom.map_multiset_sum, Multiset.map_map]
    have hfn : (Complex.reAddGroupHom ∘ fun z : ℂ ↦ z ^ 2) = fun z : ℂ ↦ z.re ^ 2 - z.im ^ 2 := by
      ext z; change (z ^ 2).re = z.re ^ 2 - z.im ^ 2; simp [sq, Complex.mul_re]
    rw [hfn]
    have hsplit : (S.eigenvalues.map (fun z : ℂ ↦ z.re ^ 2)).sum =
        (S.eigenvalues.map (fun z : ℂ ↦ z.re ^ 2 - z.im ^ 2)).sum +
          (S.eigenvalues.map (fun z : ℂ ↦ z.im ^ 2)).sum := by
      rw [← Multiset.sum_map_add]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun _ _ ↦ by ring)
    linarith
  linarith

/-- Sum of squared real and imaginary eigenvalue parts is bounded by the arc count:
`∑ (Re z_j)^2 + ∑ (Im z_j)^2 ≤ a`. -/
theorem sum_eigenvalues_re_sq_add_im_sq_le_arcCount [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) :
    (S.eigenvalues.map (fun z : ℂ ↦ z.re ^ 2)).sum +
      (S.eigenvalues.map (fun z : ℂ ↦ z.im ^ 2)).sum ≤ (S.arcCount : ℝ) := by
  have haux : ∀ {n : ℕ} (e : V ≃ Fin n),
      (S.eigenvalues.map (fun z : ℂ ↦ z.re ^ 2)).sum +
        (S.eigenvalues.map (fun z : ℂ ↦ z.im ^ 2)).sum ≤ (S.arcCount : ℝ) := by
    intro n e
    obtain ⟨U, T, hU, _hT, hEq, heig⟩ := S.exists_schur_adjMatrix_equiv e
    let A' : Matrix (Fin n) (Fin n) ℂ := Matrix.reindex e e (S.adjMatrix ℂ)
    have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hstarA : star A' = U * star T * star U := by
      change star (Matrix.reindex e e (S.adjMatrix ℂ)) = _
      rw [hEq, star_mul, star_mul, star_star, Matrix.mul_assoc]
    have htr : (star A' * A').trace = (star T * T).trace := by
      have hprod : star A' * A' = U * (star T * T) * star U := by
        change star A' * Matrix.reindex e e (S.adjMatrix ℂ) = _
        rw [hstarA, hEq]
        calc (U * star T * star U) * (U * T * star U)
          _ = U * star T * (star U * U) * T * star U := by simp only [Matrix.mul_assoc]
          _ = U * (star T * T) * star U := by rw [hU2]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      rw [hprod, Matrix.trace_mul_comm (U * (star T * T)) (star U),
        ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    have htr_re : ∀ M : Matrix (Fin n) (Fin n) ℂ,
        ((star M * M).trace).re = ∑ j : Fin n, ∑ i : Fin n, ((M i j).re ^ 2 + (M i j).im ^ 2) := by
      intro M; rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ star_mul_self_re (M i j)
    have hA_frob : ∑ j : Fin n, ∑ i : Fin n, ((A' i j).re ^ 2 + (A' i j).im ^ 2) =
        (S.arcCount : ℝ) := by
      rw [← S.sum_sign_sq_eq_arcCount, Finset.sum_comm (f := fun u v : V ↦ (S.sign u v : ℝ) ^ 2)]
      rw [← e.symm.sum_comp (fun v : V ↦ ∑ u : V, (S.sign u v : ℝ) ^ 2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← e.symm.sum_comp (fun u : V ↦ (S.sign u (e.symm j) : ℝ) ^ 2)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [A', adjMatrix_apply]
    have hT_frob : ∑ j : Fin n, ∑ i : Fin n, ((T i j).re ^ 2 + (T i j).im ^ 2) =
        (S.arcCount : ℝ) := by
      have hre := congrArg Complex.re htr
      rw [htr_re A', htr_re T, hA_frob] at hre
      exact hre.symm
    have hdiag_le : ∑ j : Fin n, ((T j j).re ^ 2 + (T j j).im ^ 2) ≤
        ∑ j : Fin n, ∑ i : Fin n, ((T i j).re ^ 2 + (T i j).im ^ 2) :=
      Finset.sum_le_sum fun j _ ↦
        Finset.single_le_sum (f := fun i : Fin n ↦ (T i j).re ^ 2 + (T i j).im ^ 2)
          (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
    have hsum1 : (S.eigenvalues.map (fun z : ℂ ↦ z.re ^ 2)).sum = ∑ j : Fin n, (T j j).re ^ 2 := by
      rw [heig, Multiset.map_map]; rfl
    have hsum2 : (S.eigenvalues.map (fun z : ℂ ↦ z.im ^ 2)).sum = ∑ j : Fin n, (T j j).im ^ 2 := by
      rw [heig, Multiset.map_map]; rfl
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    linarith
  exact haux (Fintype.equivFin V)

/-- Upper bound on the sum of squared imaginary parts of eigenvalues:
`∑ (Im z_j)^2 ≤ (1/2) * (a - (c⁺_2 - c⁻_2))`. -/
theorem sum_eigenvalues_im_sq_le [Fintype V] [DecidableEq V] (S : SignedDigraph V) :
    (S.eigenvalues.map (fun z : ℂ ↦ z.im ^ 2)).sum ≤
      (1 / 2 : ℝ) * ((S.arcCount : ℝ) -
        ((S.posClosedWalkCount 2 : ℝ) - (S.negClosedWalkCount 2 : ℝ))) := by
  linarith [S.sum_eigenvalues_re_sq_sub_im_sq, S.sum_eigenvalues_re_sq_add_im_sq_le_arcCount]

/-- Upper bound on twice the sum of squared real parts of eigenvalues:
`2 * ∑ (Re z_j)^2 ≤ a + c⁺_2 - c⁻_2`. -/
theorem two_mul_sum_eigenvalues_re_sq_le [Fintype V] [DecidableEq V] (S : SignedDigraph V) :
    2 * (S.eigenvalues.map (fun z : ℂ ↦ z.re ^ 2)).sum ≤
      (S.arcCount : ℝ) + (S.posClosedWalkCount 2 : ℝ) - (S.negClosedWalkCount 2 : ℝ) := by
  linarith [S.sum_eigenvalues_re_sq_sub_im_sq, S.sum_eigenvalues_re_sq_add_im_sq_le_arcCount]

/-- The radicand factor `a + c⁺_2 - c⁻_2` in the McClelland bound is always nonnegative. -/
theorem arcCount_add_closedWalkDiff_nonneg [Fintype V] (S : SignedDigraph V) :
    0 ≤ (S.arcCount : ℝ) + (S.posClosedWalkCount 2 : ℝ) - (S.negClosedWalkCount 2 : ℝ) := by
  classical
  have hnn : 0 ≤ (S.eigenvalues.map (fun z : ℂ ↦ z.re ^ 2)).sum := by
    refine Multiset.sum_nonneg fun r hr ↦ ?_
    rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩
    exact sq_nonneg z.re
  linarith [S.two_mul_sum_eigenvalues_re_sq_le]

/-- McClelland-type upper bound for the energy of a finite signed digraph:
`E(S) ≤ √((1/2) n (a + c⁺_2 - c⁻_2))`. -/
theorem energy_le_mcclelland [Fintype V] [DecidableEq V] (S : SignedDigraph V) :
    S.energy ≤ Real.sqrt ((1 / 2 : ℝ) * (Fintype.card V : ℝ) *
      ((S.arcCount : ℝ) + (S.posClosedWalkCount 2 : ℝ) - (S.negClosedWalkCount 2 : ℝ))) := by
  have haux : ∀ {n : ℕ} (e : V ≃ Fin n),
      S.energy ^ 2 ≤ (1 / 2 : ℝ) * (n : ℝ) *
        ((S.arcCount : ℝ) + (S.posClosedWalkCount 2 : ℝ) - (S.negClosedWalkCount 2 : ℝ)) := by
    intro n e
    obtain ⟨_U, T, _hU, _hT, _hEq, heig⟩ := S.exists_schur_adjMatrix_equiv e
    have henergy : S.energy = ∑ i : Fin n, |(T i i).re| := by
      rw [energy_eq_sum_abs_re, heig, Multiset.map_map]; rfl
    have hre_sq : (S.eigenvalues.map (fun z : ℂ ↦ z.re ^ 2)).sum = ∑ i : Fin n, (T i i).re ^ 2 := by
      rw [heig, Multiset.map_map]; rfl
    have hcs : S.energy ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (T i i).re ^ 2 := by
      rw [henergy]
      simpa [sq_abs] using
        sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin n)) (fun i ↦ |(T i i).re|)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 := S.two_mul_sum_eigenvalues_re_sq_le
    rw [hre_sq] at h2
    nlinarith
  exact Real.le_sqrt_of_sq_le (haux (Fintype.equivFin V))

private theorem closedWalkTwo_of_sign_prod [Fintype V] (S : SignedDigraph V)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (u : V)
    [DecidablePred fun w : Fin 3 → V ↦ S.IsWalkOfLength 2 u u w ∧ S.walkSign w = s]
    [DecidablePred fun v : V ↦ S.sign u v * S.sign v u = s] :
    ((Finset.univ : Finset (Fin 3 → V)).filter
        (fun w ↦ S.IsWalkOfLength 2 u u w ∧ S.walkSign w = s)).card =
      (Finset.univ.filter fun v : V ↦ S.sign u v * S.sign v u = s).card := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
  symm
  refine Finset.card_bij (fun (v : V) _ ↦ (![u, v, u] : Fin 3 → V)) ?_ ?_ ?_
  · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have h1 : S.sign u v ≠ 0 := fun h0 ↦ hs0 (by rw [← hv, h0, zero_mul])
    have h2 : S.sign v u ≠ 0 := fun h0 ↦ hs0 (by rw [← hv, h0, mul_zero])
    refine ⟨?_, ?_⟩
    · rw [isWalkOfLength_iff]; refine ⟨rfl, rfl, fun i ↦ ?_⟩
      fin_cases i
      · exact sign_ne_zero_iff.mp h1
      · exact sign_ne_zero_iff.mp h2
    · rw [walkSign_apply, Fin.prod_univ_two]; exact hv
  · intro v₁ _ v₂ _ heq; exact congrFun heq 1
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨hw, hws⟩; rw [isWalkOfLength_iff] at hw
    refine ⟨w 1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [walkSign_apply, Fin.prod_univ_two] at hws
      change S.sign (w 0) (w 1) * S.sign (w 1) (w (Fin.last 2)) = s at hws
      rwa [hw.1, hw.2.1] at hws
    · ext i; fin_cases i
      · exact hw.1.symm
      · rfl
      · exact hw.2.1.symm

theorem posClosedWalkCount_two_eq_card_filter [Fintype V] (S : SignedDigraph V) :
    S.posClosedWalkCount 2 =
      (Finset.univ.filter fun e : V × V ↦ S.sign e.1 e.2 * S.sign e.2 e.1 = 1).card := by
  classical
  rw [posClosedWalkCount_def]
  have hu : ∀ u : V, S.posWalkCount 2 u u =
      (Finset.univ.filter fun v : V ↦ S.sign u v * S.sign v u = 1).card := fun u ↦ by
    rw [posWalkCount_eq_card_filter]; exact S.closedWalkTwo_of_sign_prod (Or.inl rfl) u
  simp_rw [hu, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Fintype.sum_prod_type']

theorem negClosedWalkCount_two_eq_card_filter [Fintype V] (S : SignedDigraph V) :
    S.negClosedWalkCount 2 =
      (Finset.univ.filter fun e : V × V ↦ S.sign e.1 e.2 * S.sign e.2 e.1 = -1).card := by
  classical
  rw [negClosedWalkCount_def]
  have hu : ∀ u : V, S.negWalkCount 2 u u =
      (Finset.univ.filter fun v : V ↦ S.sign u v * S.sign v u = -1).card := fun u ↦ by
    rw [negWalkCount_eq_card_filter]; exact S.closedWalkTwo_of_sign_prod (Or.inr rfl) u
  simp_rw [hu, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Fintype.sum_prod_type']

/-- Total number of closed walks of length `2` (`c⁺_2 + c⁻_2`) is bounded above by `S.arcCount`. -/
theorem closedWalkCount_two_add_le_arcCount [Fintype V] (S : SignedDigraph V) :
    S.posClosedWalkCount 2 + S.negClosedWalkCount 2 ≤ S.arcCount := by
  classical
  rw [posClosedWalkCount_two_eq_card_filter, negClosedWalkCount_two_eq_card_filter,
    arcCount_eq_card_filter, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun e he ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    have hne : S.sign e.1 e.2 ≠ 0 := fun h0 ↦ by
      rcases he with h1 | h2 <;> [rw [h0, zero_mul] at h1; rw [h0, zero_mul] at h2] <;> omega
    exact (S.digraph_adj e.1 e.2).mp (sign_ne_zero_iff.mp hne)
  · refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega

/-- In a symmetric sidigraph, every closed walk of length `2` is positive and `c⁺_2 = a`. -/
theorem IsSymmetric.posClosedWalkCount_two [Fintype V] {S : SignedDigraph V} (h : S.IsSymmetric) :
    S.posClosedWalkCount 2 = S.arcCount := by
  rw [posClosedWalkCount_two_eq_card_filter, arcCount_eq_card_filter]
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hs : S.sign e.2 e.1 = S.sign e.1 e.2 := by rw [sign_def, sign_def, h e.2 e.1]
  rw [hs]
  refine ⟨fun h1 ↦ (S.digraph_adj e.1 e.2).mp
      (sign_ne_zero_iff.mp fun h0 ↦ by rw [h0] at h1; omega),
    fun his ↦ sign_sq_of_adj ((S.digraph_adj e.1 e.2).mpr his)⟩

/-- In a symmetric sidigraph, there are no negative closed walks of length `2` (`c⁻_2 = 0`). -/
theorem IsSymmetric.negClosedWalkCount_two [Fintype V] {S : SignedDigraph V} (h : S.IsSymmetric) :
    S.negClosedWalkCount 2 = 0 := by
  have hle := S.closedWalkCount_two_add_le_arcCount
  rw [h.posClosedWalkCount_two] at hle; omega

/-- In a skew-symmetric sidigraph, there are no positive closed walks of length `2` (`c⁺_2 = 0`).
-/
theorem IsSkewSymmetric.posClosedWalkCount_two [Fintype V] {S : SignedDigraph V}
    (h : S.IsSkewSymmetric) : S.posClosedWalkCount 2 = 0 := by
  rw [posClosedWalkCount_two_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ he
  rw [h e.1 e.2] at he
  nlinarith [sq_nonneg (S.sign e.1 e.2)]

/-- In a skew-symmetric sidigraph, every arc yields a negative closed walk of length `2`
(`c⁻_2 = a`). -/
theorem IsSkewSymmetric.negClosedWalkCount_two [Fintype V] {S : SignedDigraph V}
    (h : S.IsSkewSymmetric) : S.negClosedWalkCount 2 = S.arcCount := by
  rw [negClosedWalkCount_two_eq_card_filter, arcCount_eq_card_filter]
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h e.1 e.2, mul_neg, neg_inj]
  refine ⟨fun h1 ↦ (S.digraph_adj e.1 e.2).mp
      (sign_ne_zero_iff.mp fun h0 ↦ by rw [h0] at h1; omega),
    fun his ↦ sign_sq_of_adj ((S.digraph_adj e.1 e.2).mpr his)⟩

/-- Every skew-symmetric finite sidigraph attains equality in the McClelland upper bound
(`E(S) = 0 = √((1/2) n (a + c⁺_2 - c⁻_2))`). -/
theorem IsSkewSymmetric.energy_eq_mcclelland [Fintype V] [DecidableEq V] {S : SignedDigraph V}
    (h : S.IsSkewSymmetric) :
    S.energy = Real.sqrt ((1 / 2 : ℝ) * (Fintype.card V : ℝ) *
      ((S.arcCount : ℝ) + (S.posClosedWalkCount 2 : ℝ) - (S.negClosedWalkCount 2 : ℝ))) := by
  rw [h.energy_eq_zero, h.posClosedWalkCount_two, h.negClosedWalkCount_two]; simp

/-- The skew-symmetric star `skewStar n` attains equality in the McClelland upper bound. -/
theorem skewStar_energy_eq_mcclelland (n : ℕ) :
    (skewStar n).energy = Real.sqrt ((1 / 2 : ℝ) * (Fintype.card (Fin n) : ℝ) *
      (((skewStar n).arcCount : ℝ) + ((skewStar n).posClosedWalkCount 2 : ℝ) -
        ((skewStar n).negClosedWalkCount 2 : ℝ))) :=
  (isSkewSymmetric_skewStar n).energy_eq_mcclelland

end McClellandBound

end SignedDigraph

/-- Disjoint union `(k \overleftrightarrow{K_2}, +)` of `k` positive symmetric `K_2` components on
`Fin k × Fin 2`. -/
def posMatching (k : ℕ) : SignedDigraph (Fin k × Fin 2) where
  arcSign u v := if u.1 = v.1 ∧ u.2 ≠ v.2 then some .pos else none

theorem posMatching_def (k : ℕ) :
    posMatching k = ⟨fun u v ↦ if u.1 = v.1 ∧ u.2 ≠ v.2 then some .pos else none⟩ := by rfl

@[simp, grind =] theorem posMatching_arcSign (k : ℕ) (u v : Fin k × Fin 2) :
    (posMatching k).arcSign u v = if u.1 = v.1 ∧ u.2 ≠ v.2 then some .pos else none := by rfl

/-- Disjoint union `(k \overleftrightarrow{K_2}, -)` of `k` negative symmetric `K_2` components on
`Fin k × Fin 2`. -/
def negMatching (k : ℕ) : SignedDigraph (Fin k × Fin 2) where
  arcSign u v := if u.1 = v.1 ∧ u.2 ≠ v.2 then some .neg else none

theorem negMatching_def (k : ℕ) :
    negMatching k = ⟨fun u v ↦ if u.1 = v.1 ∧ u.2 ≠ v.2 then some .neg else none⟩ := by rfl

@[simp, grind =] theorem negMatching_arcSign (k : ℕ) (u v : Fin k × Fin 2) :
    (negMatching k).arcSign u v = if u.1 = v.1 ∧ u.2 ≠ v.2 then some .neg else none := by rfl

theorem posMatching_isLoopless (k : ℕ) : (posMatching k).IsLoopless := by
  rw [SignedDigraph.isLoopless_iff]; intro u
  rw [SignedDigraph.digraph_adj, posMatching_arcSign]; simp

theorem negMatching_isLoopless (k : ℕ) : (negMatching k).IsLoopless := by
  rw [SignedDigraph.isLoopless_iff]; intro u
  rw [SignedDigraph.digraph_adj, negMatching_arcSign]; simp

theorem posMatching_isSymmetric (k : ℕ) : (posMatching k).IsSymmetric := by
  intro u v; rw [posMatching_arcSign, posMatching_arcSign]
  by_cases h1 : u.1 = v.1 <;> by_cases h2 : u.2 = v.2 <;> simp [h1, h2, eq_comm]

theorem negMatching_isSymmetric (k : ℕ) : (negMatching k).IsSymmetric := by
  intro u v; rw [negMatching_arcSign, negMatching_arcSign]
  by_cases h1 : u.1 = v.1 <;> by_cases h2 : u.2 = v.2 <;> simp [h1, h2, eq_comm]

theorem posMatching_isAllPos (k : ℕ) : (posMatching k).IsAllPos := by
  intro u v; rw [posMatching_arcSign]; split_ifs <;> simp

theorem negMatching_isAllNeg (k : ℕ) : (negMatching k).IsAllNeg := by
  intro u v; rw [negMatching_arcSign]; split_ifs <;> simp

theorem posMatching_arcCount (k : ℕ) : (posMatching k).arcCount = 2 * k := by
  rw [SignedDigraph.arcCount_eq_card_filter]
  have hbij : ((Finset.univ : Finset ((Fin k × Fin 2) × (Fin k × Fin 2))).filter
        (fun e ↦ ((posMatching k).arcSign e.1 e.2).isSome)).card =
      (Finset.univ : Finset (Fin k × Fin 2)).card := by
    symm
    refine Finset.card_bij (fun u _ ↦ (u, (u.1, 1 - u.2))) ?_ ?_ ?_
    · intro ⟨i, a⟩ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, posMatching_arcSign]
      fin_cases a <;> simp
    · intro _ _ _ _ h; exact congrArg Prod.fst h
    · intro ⟨⟨i, a⟩, ⟨j, b⟩⟩ he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, posMatching_arcSign] at he
      split_ifs at he with h
      · rcases h with ⟨rfl, hab⟩
        refine ⟨(i, a), Finset.mem_univ _, ?_⟩
        fin_cases a <;> fin_cases b <;> simp_all
      · simp at he
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

theorem negMatching_arcCount (k : ℕ) : (negMatching k).arcCount = 2 * k := by
  have hd : (negMatching k).digraph = (posMatching k).digraph := by
    ext u v
    rw [SignedDigraph.digraph_adj, SignedDigraph.digraph_adj, negMatching_arcSign,
      posMatching_arcSign]
    split_ifs <;> simp
  rw [SignedDigraph.arcCount_def, hd, ← SignedDigraph.arcCount_def, posMatching_arcCount]

private theorem det_charmatrix_toSquareBlock_matching {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] (M : Matrix V V ℝ) (b : V → α) (a : α) :
    ((Matrix.charmatrix M).toSquareBlock b a).det = (M.toSquareBlock b a).charpoly := by
  congr 1; refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    change (Matrix.charmatrix M) i.1 i.1 = (M.toSquareBlock b a).charmatrix i i
    simp [Matrix.charmatrix_apply_eq]; rfl
  · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    change (Matrix.charmatrix M) i.1 j.1 = (M.toSquareBlock b a).charmatrix i j
    rw [Matrix.charmatrix_apply_ne _ _ _ hij', Matrix.charmatrix_apply_ne _ _ _ hij]; rfl

private theorem matching_charpoly_of_sign (k : ℕ) (S : SignedDigraph (Fin k × Fin 2))
    (hs : ℝ) (hsq : hs ^ 2 = 1)
    (hmat : ∀ u v : Fin k × Fin 2, S.adjMatrix ℝ u v =
      if u.1 = v.1 ∧ u.2 ≠ v.2 then hs else 0) :
    S.charpoly = (Polynomial.X ^ 2 - 1) ^ k := by
  by_cases hk : k = 0
  · subst hk; rw [SignedDigraph.charpoly_def, Matrix.charpoly, Matrix.det_isEmpty, pow_zero]
  · set M : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ := S.adjMatrix ℝ with hM_def
    have hbt : (Matrix.charmatrix M).BlockTriangular Prod.fst := fun u v huv ↦ by
      have hne : u ≠ v := fun h ↦ absurd (h ▸ huv) (lt_irrefl _)
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, hmat u v,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (ne_of_gt huv)), map_zero, neg_zero]
    rw [SignedDigraph.charpoly_def, ← hM_def, Matrix.charpoly, hbt.det]
    have himg : (Finset.univ : Finset (Fin k × Fin 2)).image Prod.fst = Finset.univ := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact ⟨(i, 0), rfl⟩
    rw [himg]
    have hblock : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        ((Matrix.charmatrix M).toSquareBlock Prod.fst i).det = Polynomial.X ^ 2 - 1 := by
      intro i _; rw [det_charmatrix_toSquareBlock_matching]
      let e : {u : Fin k × Fin 2 // u.1 = i} ≃ Fin 2 :=
        ⟨fun u ↦ u.1.2, fun a ↦ ⟨(i, a), rfl⟩,
          fun ⟨⟨_, _⟩, h⟩ ↦ by dsimp at h; subst h; rfl, fun _ ↦ rfl⟩
      rw [← Matrix.charpoly_reindex e, Matrix.charpoly, Matrix.det_fin_two]
      set B := Matrix.reindex e e (M.toSquareBlock Prod.fst i) with hB_def
      have hB00 : B 0 0 = 0 := by rw [hB_def]; exact (hmat (i, 0) (i, 0)).trans (by simp)
      have hB01 : B 0 1 = hs := by rw [hB_def]; exact (hmat (i, 0) (i, 1)).trans (by simp)
      have hB10 : B 1 0 = hs := by rw [hB_def]; exact (hmat (i, 1) (i, 0)).trans (by simp)
      have hB11 : B 1 1 = 0 := by rw [hB_def]; exact (hmat (i, 1) (i, 1)).trans (by simp)
      change B.charmatrix 0 0 * B.charmatrix 1 1 - B.charmatrix 0 1 * B.charmatrix 1 0 = _
      rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
        Matrix.charmatrix_apply_ne B (0 : Fin 2) (1 : Fin 2) (by decide),
        Matrix.charmatrix_apply_ne B (1 : Fin 2) (0 : Fin 2) (by decide),
        hB00, hB01, hB10, hB11]
      have hCsq : Polynomial.C hs * Polynomial.C hs = (1 : ℝ[X]) := by
        rw [← map_mul, ← sq, hsq, map_one]
      simp only [map_zero, sub_zero, neg_mul_neg, hCsq]; ring
    rw [Finset.prod_congr rfl hblock, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem posMatching_charpoly (k : ℕ) : (posMatching k).charpoly = (Polynomial.X ^ 2 - 1) ^ k :=
  matching_charpoly_of_sign k (posMatching k) 1 (by norm_num) fun u v ↦ by
    rw [SignedDigraph.adjMatrix_apply, SignedDigraph.sign_def, posMatching_arcSign]
    split_ifs <;> simp

theorem negMatching_charpoly (k : ℕ) : (negMatching k).charpoly = (Polynomial.X ^ 2 - 1) ^ k :=
  matching_charpoly_of_sign k (negMatching k) (-1) (by norm_num) fun u v ↦ by
    rw [SignedDigraph.adjMatrix_apply, SignedDigraph.sign_def, negMatching_arcSign]
    split_ifs <;> simp

private theorem roots_X_sq_sub_one_pow (k : ℕ) :
    (((Polynomial.X ^ 2 - 1 : ℂ[X]) ^ k)).roots =
      Multiset.replicate k (1 : ℂ) + Multiset.replicate k (-1 : ℂ) := by
  have hfac : (Polynomial.X ^ 2 - 1 : ℂ[X]) =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
    simp only [map_one, map_neg]; ring
  have hr2 : (Polynomial.X ^ 2 - 1 : ℂ[X]).roots = (1 : ℂ) ::ₘ {-1} := by
    rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  rw [Polynomial.roots_pow, hr2, ← Multiset.singleton_add, smul_add,
    Multiset.nsmul_singleton, Multiset.nsmul_singleton]

/-- Eigenvalues of `posMatching k` are `+1` and `-1`, each repeated `k` times. -/
theorem posMatching_eigenvalues (k : ℕ) :
    (posMatching k).eigenvalues =
      Multiset.replicate k (1 : ℂ) + Multiset.replicate k (-1 : ℂ) := by
  rw [SignedDigraph.eigenvalues_def, posMatching_charpoly]
  simpa using roots_X_sq_sub_one_pow k

/-- Eigenvalues of `negMatching k` are `+1` and `-1`, each repeated `k` times. -/
theorem negMatching_eigenvalues (k : ℕ) :
    (negMatching k).eigenvalues =
      Multiset.replicate k (1 : ℂ) + Multiset.replicate k (-1 : ℂ) := by
  rw [SignedDigraph.eigenvalues_def, negMatching_charpoly]
  simpa using roots_X_sq_sub_one_pow k

theorem posMatching_energy (k : ℕ) : (posMatching k).energy = 2 * (k : ℝ) := by
  rw [SignedDigraph.energy_eq_sum_abs_re, posMatching_eigenvalues, Multiset.map_add,
    Multiset.map_replicate, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, Multiset.sum_replicate]
  simp only [Complex.one_re, abs_one, Complex.neg_re, abs_neg, nsmul_eq_mul, mul_one]; ring

theorem negMatching_energy (k : ℕ) : (negMatching k).energy = 2 * (k : ℝ) := by
  rw [SignedDigraph.energy_eq_sum_abs_re, negMatching_eigenvalues, Multiset.map_add,
    Multiset.map_replicate, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, Multiset.sum_replicate]
  simp only [Complex.one_re, abs_one, Complex.neg_re, abs_neg, nsmul_eq_mul, mul_one]; ring

/-- `posMatching k` (`(k \overleftrightarrow{K_2}, +)`) attains equality in the McClelland bound. -/
theorem posMatching_energy_eq_mcclelland (k : ℕ) :
    (posMatching k).energy =
      Real.sqrt ((1 / 2 : ℝ) * (Fintype.card (Fin k × Fin 2) : ℝ) *
        (((posMatching k).arcCount : ℝ) + ((posMatching k).posClosedWalkCount 2 : ℝ) -
          ((posMatching k).negClosedWalkCount 2 : ℝ))) := by
  rw [posMatching_energy, (posMatching_isSymmetric k).posClosedWalkCount_two,
    (posMatching_isSymmetric k).negClosedWalkCount_two, posMatching_arcCount,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hsq : (1 / 2 : ℝ) * ((k * 2 : ℕ) : ℝ) * ((2 * k : ℕ) + (2 * k : ℕ) - (0 : ℕ)) =
      (2 * (k : ℝ)) ^ 2 := by push_cast; ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- `negMatching k` (`(k \overleftrightarrow{K_2}, -)`) attains equality in the McClelland bound. -/
theorem negMatching_energy_eq_mcclelland (k : ℕ) :
    (negMatching k).energy =
      Real.sqrt ((1 / 2 : ℝ) * (Fintype.card (Fin k × Fin 2) : ℝ) *
        (((negMatching k).arcCount : ℝ) + ((negMatching k).posClosedWalkCount 2 : ℝ) -
          ((negMatching k).negClosedWalkCount 2 : ℝ))) := by
  rw [negMatching_energy, (negMatching_isSymmetric k).posClosedWalkCount_two,
    (negMatching_isSymmetric k).negClosedWalkCount_two, negMatching_arcCount,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hsq : (1 / 2 : ℝ) * ((k * 2 : ℕ) : ℝ) * ((2 * k : ℕ) + (2 * k : ℕ) - (0 : ℕ)) =
      (2 * (k : ℝ)) ^ 2 := by push_cast; ring
  rw [hsq, Real.sqrt_sq (by positivity)]

namespace SignedSimpleGraph

section UndirectedMcClelland

variable {V : Type*}

/-- The symmetric sidigraph `\overleftrightarrow{Sg}` of an undirected signed graph with `q` edges
has `a = 2q` directed arcs. -/
theorem toSymmSignedDigraph_arcCount [Fintype V] (Sg : SignedSimpleGraph V)
    [DecidableRel Sg.graph.Adj] :
    Sg.toSymmSignedDigraph.arcCount = 2 * Sg.graph.edgeFinset.card := by
  classical
  rw [SignedDigraph.arcCount_def, ← Digraph.sum_outDegree_eq_arcCount,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges Sg.graph]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Digraph.outDegree_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext v
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, toSymmSignedDigraph_digraph_adj]
  simp

theorem toSymmSignedDigraph_posClosedWalkCount_two [Fintype V] (Sg : SignedSimpleGraph V)
    [DecidableRel Sg.graph.Adj] :
    Sg.toSymmSignedDigraph.posClosedWalkCount 2 = 2 * Sg.graph.edgeFinset.card := by
  rw [Sg.isSymmetric_toSymmSignedDigraph.posClosedWalkCount_two, Sg.toSymmSignedDigraph_arcCount]

theorem toSymmSignedDigraph_negClosedWalkCount_two [Fintype V] (Sg : SignedSimpleGraph V) :
    Sg.toSymmSignedDigraph.negClosedWalkCount 2 = 0 :=
  Sg.isSymmetric_toSymmSignedDigraph.negClosedWalkCount_two

/-- McClelland inequality for undirected signed simple graphs: `E(Sg) ≤ √(2 p q)`. -/
theorem energy_le_mcclelland [Fintype V] [DecidableEq V] (Sg : SignedSimpleGraph V)
    [DecidableRel Sg.graph.Adj] :
    Sg.energy ≤ Real.sqrt (2 * (Fintype.card V : ℝ) * (Sg.graph.edgeFinset.card : ℝ)) := by
  have he : Sg.energy = Sg.toSymmSignedDigraph.energy := rfl
  rw [he]
  refine (Sg.toSymmSignedDigraph.energy_le_mcclelland).trans (le_of_eq ?_)
  rw [Sg.toSymmSignedDigraph_arcCount, Sg.toSymmSignedDigraph_posClosedWalkCount_two,
    Sg.toSymmSignedDigraph_negClosedWalkCount_two]
  congr 1; push_cast; ring

end UndirectedMcClelland

end SignedSimpleGraph

end Papers.arxiv_1309_6266
