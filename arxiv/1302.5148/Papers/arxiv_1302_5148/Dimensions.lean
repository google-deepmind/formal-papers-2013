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

public import Papers.arxiv_1302_5148.GraphPlanarAlgebra

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Principal Graph Hypothesis, Vertex Dimensions (Lemmas 1.1 and 1.2), and Path Enumerations

This module formalizes the combinatorial hypothesis on the principal graph `Γ` up to depth 5
(with no vertex at depth 6 connected to both `P'` and `Q'`), proves that any positive
Perron-Frobenius eigenvector has eigenvalue `δ > 2` (so `δ = q + q⁻¹` for a unique `q > 1`),
proves Lemmas 1.1 and 1.2 of arXiv:1302.5148v2, enumerates the length-4 paths in the matrix
blocks `ℳ_{0,P}`, `ℳ_{0,Q}`, `ℳ_{2,2}`, `ℳ_{2,P}`, `ℳ_{2,Q}`, and `ℳ_{P,Q}`, and provides
an unconditional `ω = +1` non-vacuity witness on a 10-vertex tree at index `3 + √2`.

## Main definitions

* `BeginsLikeGamma G`: hypothesis that `G` begins as `0 - 1 - 2 - 3 - {P - P', Q - Q'}` with no
  vertex adjacent to both `P'` and `Q'`.
* `qFive q`: the 5th quantum integer `[5] = q^4 + q^2 + 1 + q^(-2) + q^(-4)`.
* Named `Path4` elements and exact `univ` enumerations for `ℳ_{0,P}`, `ℳ_{0,Q}`, `ℳ_{2,2}`,
  `ℳ_{2,P}`, `ℳ_{2,Q}`, and `ℳ_{P,Q}`.

## Main results

* `BeginsLikeGamma.two_lt_delta`, `existsUnique_q_gt_one`: automatic bound `δ > 2` and unique
  parameterization `δ = q + q⁻¹` with `q > 1`.
* `lemma1_dimensions`: Lemma 1.1 of arXiv:1302.5148v2.
* `lemma2_omega_neg_one`, `lemma2_omega_pos_one`: Lemma 1.2 of arXiv:1302.5148v2.
* `omegaPosOneGraph`, `omegaPosOneEigen`, `omegaPosOneS`, `omega_pos_one_nonvacuous`:
  non-vacuity witness for the `ω = +1` dimension ratio of Lemma 1.2 and the linear `ω = +1`
  lowest-weight hypotheses.
-/

public section

namespace Papers.arxiv_1302_5148

open scoped BigOperators

/-- Combinatorial hypothesis from the main theorem of arXiv:1302.5148v2:
a graph `G` begins with the 8 distinct vertices `0, 1, 2, 3, P, Q, P', Q'` forming
`0 - 1 - 2 - 3`, `3 - P - P'`, `3 - Q - Q'` (exact neighborhoods of `0, 1, 2, 3, P, Q`),
and no vertex is adjacent to both `P'` and `Q'`. -/
structure BeginsLikeGamma {V : Type*} (G : SimpleGraph V) where
  /-- Depth-0 root vertex `0`. -/
  v0 : V
  /-- Depth-1 vertex `1`. -/
  v1 : V
  /-- Depth-2 vertex `2`. -/
  v2 : V
  /-- Depth-3 triple-point vertex `3`. -/
  v3 : V
  /-- First depth-4 vertex `P`. -/
  vP : V
  /-- Second depth-4 vertex `Q`. -/
  vQ : V
  /-- Depth-5 vertex `P'` adjacent to `P`. -/
  vP' : V
  /-- Depth-5 vertex `Q'` adjacent to `Q`. -/
  vQ' : V
  /-- The 8 initial vertices are pairwise distinct. -/
  distinct : List.Nodup [v0, v1, v2, v3, vP, vQ, vP', vQ']
  /-- Exact neighborhood of `0`: `{1}`. -/
  adj_v0 : ∀ u, G.Adj v0 u ↔ u = v1
  /-- Exact neighborhood of `1`: `{0, 2}`. -/
  adj_v1 : ∀ u, G.Adj v1 u ↔ u = v0 ∨ u = v2
  /-- Exact neighborhood of `2`: `{1, 3}`. -/
  adj_v2 : ∀ u, G.Adj v2 u ↔ u = v1 ∨ u = v3
  /-- Exact neighborhood of `3`: `{2, P, Q}`. -/
  adj_v3 : ∀ u, G.Adj v3 u ↔ u = v2 ∨ u = vP ∨ u = vQ
  /-- Exact neighborhood of `P`: `{3, P'}`. -/
  adj_vP : ∀ u, G.Adj vP u ↔ u = v3 ∨ u = vP'
  /-- Exact neighborhood of `Q`: `{3, Q'}`. -/
  adj_vQ : ∀ u, G.Adj vQ u ↔ u = v3 ∨ u = vQ'
  /-- No vertex (at depth 6) is adjacent to both `P'` and `Q'`. -/
  no_common_depth6 : ∀ w, G.Adj vP' w → G.Adj vQ' w → False

namespace BeginsLikeGamma

variable {V : Type*} {G : SimpleGraph V} (B : BeginsLikeGamma G)

lemma adj_01 : G.Adj B.v0 B.v1 := (B.adj_v0 _).mpr rfl
lemma adj_10 : G.Adj B.v1 B.v0 := B.adj_01.symm
lemma adj_12 : G.Adj B.v1 B.v2 := (B.adj_v1 _).mpr (Or.inr rfl)
lemma adj_21 : G.Adj B.v2 B.v1 := B.adj_12.symm
lemma adj_23 : G.Adj B.v2 B.v3 := (B.adj_v2 _).mpr (Or.inr rfl)
lemma adj_32 : G.Adj B.v3 B.v2 := B.adj_23.symm
lemma adj_3P : G.Adj B.v3 B.vP := (B.adj_v3 _).mpr (Or.inr (Or.inl rfl))
lemma adj_P3 : G.Adj B.vP B.v3 := B.adj_3P.symm
lemma adj_3Q : G.Adj B.v3 B.vQ := (B.adj_v3 _).mpr (Or.inr (Or.inr rfl))
lemma adj_Q3 : G.Adj B.vQ B.v3 := B.adj_3Q.symm
lemma adj_PP' : G.Adj B.vP B.vP' := (B.adj_vP _).mpr (Or.inr rfl)
lemma adj_P'P : G.Adj B.vP' B.vP := B.adj_PP'.symm
lemma adj_QQ' : G.Adj B.vQ B.vQ' := (B.adj_vQ _).mpr (Or.inr rfl)
lemma adj_Q'Q : G.Adj B.vQ' B.vQ := B.adj_QQ'.symm

lemma v0_ne_v2 : B.v0 ≠ B.v2 := by
  have h := B.distinct; simp only [List.nodup_cons, List.mem_cons] at h; tauto
lemma v1_ne_v3 : B.v1 ≠ B.v3 := by
  have h := B.distinct; simp only [List.nodup_cons, List.mem_cons] at h; tauto
lemma v2_ne_vP : B.v2 ≠ B.vP := by
  have h := B.distinct; simp only [List.nodup_cons, List.mem_cons] at h; tauto
lemma v2_ne_vQ : B.v2 ≠ B.vQ := by
  have h := B.distinct; simp only [List.nodup_cons, List.mem_cons] at h; tauto
lemma vP_ne_vQ : B.vP ≠ B.vQ := by
  have h := B.distinct; simp only [List.nodup_cons, List.mem_cons] at h; tauto
lemma v3_ne_vP' : B.v3 ≠ B.vP' := by
  have h := B.distinct; simp only [List.nodup_cons, List.mem_cons] at h; tauto
lemma v3_ne_vQ' : B.v3 ≠ B.vQ' := by
  have h := B.distinct; simp only [List.nodup_cons, List.mem_cons] at h; tauto
lemma v0_ne_vP : B.v0 ≠ B.vP := by
  have h := B.distinct; simp only [List.nodup_cons, List.mem_cons] at h; tauto
lemma v0_ne_vQ : B.v0 ≠ B.vQ := by
  have h := B.distinct; simp only [List.nodup_cons, List.mem_cons] at h; tauto
lemma vP'_ne_vQ' : B.vP' ≠ B.vQ' := by
  have h := B.distinct; simp only [List.nodup_cons, List.mem_cons] at h; tauto
lemma v1_ne_vP' : B.v1 ≠ B.vP' := by
  have h := B.distinct; simp only [List.nodup_cons, List.mem_cons] at h; tauto
lemma v1_ne_vQ' : B.v1 ≠ B.vQ' := by
  have h := B.distinct; simp only [List.nodup_cons, List.mem_cons] at h; tauto

section NeighborSums

variable [∀ v, Fintype (G.neighborSet v)]

/-- Sum over `N(v0)` evaluates at the unique neighbor `v1`. -/
lemma sum_neighborSet_v0 {M : Type*} [AddCommMonoid M] (f : G.neighborSet B.v0 → M) :
    ∑ u : G.neighborSet B.v0, f u = f ⟨B.v1, (G.mem_neighborSet _ _).mpr B.adj_01⟩ := by
  rw [Finset.sum_eq_single ⟨B.v1, (G.mem_neighborSet _ _).mpr B.adj_01⟩]
  · intro u _ hu
    exfalso; apply hu; apply Subtype.ext
    exact (B.adj_v0 u.val).mp ((G.mem_neighborSet _ _).mp u.property)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Sum over `N(v1)` splits into `v0` and `v2`. -/
lemma sum_neighborSet_v1 {M : Type*} [AddCommMonoid M] (f : G.neighborSet B.v1 → M) :
    ∑ u : G.neighborSet B.v1, f u =
      f ⟨B.v0, (G.mem_neighborSet _ _).mpr B.adj_10⟩ +
      f ⟨B.v2, (G.mem_neighborSet _ _).mpr B.adj_12⟩ := by
  classical
  let u0 : G.neighborSet B.v1 := ⟨B.v0, (G.mem_neighborSet _ _).mpr B.adj_10⟩
  let u2 : G.neighborSet B.v1 := ⟨B.v2, (G.mem_neighborSet _ _).mpr B.adj_12⟩
  have huniv : (Finset.univ : Finset (G.neighborSet B.v1)) = {u0, u2} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff, u0, u2]
    exact (B.adj_v1 u.val).mp ((G.mem_neighborSet _ _).mp u.property)
  have hne : u0 ≠ u2 := fun h ↦ B.v0_ne_v2 (congrArg Subtype.val h)
  rw [huniv, Finset.sum_pair hne]

/-- Sum over `N(v2)` splits into `v1` and `v3`. -/
lemma sum_neighborSet_v2 {M : Type*} [AddCommMonoid M] (f : G.neighborSet B.v2 → M) :
    ∑ u : G.neighborSet B.v2, f u =
      f ⟨B.v1, (G.mem_neighborSet _ _).mpr B.adj_21⟩ +
      f ⟨B.v3, (G.mem_neighborSet _ _).mpr B.adj_23⟩ := by
  classical
  let u1 : G.neighborSet B.v2 := ⟨B.v1, (G.mem_neighborSet _ _).mpr B.adj_21⟩
  let u3 : G.neighborSet B.v2 := ⟨B.v3, (G.mem_neighborSet _ _).mpr B.adj_23⟩
  have huniv : (Finset.univ : Finset (G.neighborSet B.v2)) = {u1, u3} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff, u1, u3]
    exact (B.adj_v2 u.val).mp ((G.mem_neighborSet _ _).mp u.property)
  have hne : u1 ≠ u3 := fun h ↦ B.v1_ne_v3 (congrArg Subtype.val h)
  rw [huniv, Finset.sum_pair hne]

/-- Sum over `N(v3)` splits into `v2`, `vP`, and `vQ`. -/
lemma sum_neighborSet_v3 {M : Type*} [AddCommMonoid M] (f : G.neighborSet B.v3 → M) :
    ∑ u : G.neighborSet B.v3, f u =
      f ⟨B.v2, (G.mem_neighborSet _ _).mpr B.adj_32⟩ +
      f ⟨B.vP, (G.mem_neighborSet _ _).mpr B.adj_3P⟩ +
      f ⟨B.vQ, (G.mem_neighborSet _ _).mpr B.adj_3Q⟩ := by
  classical
  let u2 : G.neighborSet B.v3 := ⟨B.v2, (G.mem_neighborSet _ _).mpr B.adj_32⟩
  let uP : G.neighborSet B.v3 := ⟨B.vP, (G.mem_neighborSet _ _).mpr B.adj_3P⟩
  let uQ : G.neighborSet B.v3 := ⟨B.vQ, (G.mem_neighborSet _ _).mpr B.adj_3Q⟩
  have huniv : (Finset.univ : Finset (G.neighborSet B.v3)) = {u2, uP, uQ} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff, u2, uP, uQ]
    exact (B.adj_v3 u.val).mp ((G.mem_neighborSet _ _).mp u.property)
  have h2P : u2 ≠ uP := fun h ↦ B.v2_ne_vP (congrArg Subtype.val h)
  have h2Q : u2 ≠ uQ := fun h ↦ B.v2_ne_vQ (congrArg Subtype.val h)
  have hPQ : uP ≠ uQ := fun h ↦ B.vP_ne_vQ (congrArg Subtype.val h)
  rw [huniv, Finset.sum_insert (by simp [h2P, h2Q]), Finset.sum_pair hPQ, add_assoc]

/-- Sum over `N(vP)` splits into `v3` and `vP'`. -/
lemma sum_neighborSet_vP {M : Type*} [AddCommMonoid M] (f : G.neighborSet B.vP → M) :
    ∑ u : G.neighborSet B.vP, f u =
      f ⟨B.v3, (G.mem_neighborSet _ _).mpr B.adj_P3⟩ +
      f ⟨B.vP', (G.mem_neighborSet _ _).mpr B.adj_PP'⟩ := by
  classical
  let u3 : G.neighborSet B.vP := ⟨B.v3, (G.mem_neighborSet _ _).mpr B.adj_P3⟩
  let uP' : G.neighborSet B.vP := ⟨B.vP', (G.mem_neighborSet _ _).mpr B.adj_PP'⟩
  have huniv : (Finset.univ : Finset (G.neighborSet B.vP)) = {u3, uP'} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff, u3, uP']
    exact (B.adj_vP u.val).mp ((G.mem_neighborSet _ _).mp u.property)
  have hne : u3 ≠ uP' := fun h ↦ B.v3_ne_vP' (congrArg Subtype.val h)
  rw [huniv, Finset.sum_pair hne]

/-- Sum over `N(vQ)` splits into `v3` and `vQ'`. -/
lemma sum_neighborSet_vQ {M : Type*} [AddCommMonoid M] (f : G.neighborSet B.vQ → M) :
    ∑ u : G.neighborSet B.vQ, f u =
      f ⟨B.v3, (G.mem_neighborSet _ _).mpr B.adj_Q3⟩ +
      f ⟨B.vQ', (G.mem_neighborSet _ _).mpr B.adj_QQ'⟩ := by
  classical
  let u3 : G.neighborSet B.vQ := ⟨B.v3, (G.mem_neighborSet _ _).mpr B.adj_Q3⟩
  let uQ' : G.neighborSet B.vQ := ⟨B.vQ', (G.mem_neighborSet _ _).mpr B.adj_QQ'⟩
  have huniv : (Finset.univ : Finset (G.neighborSet B.vQ)) = {u3, uQ'} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff, u3, uQ']
    exact (B.adj_vQ u.val).mp ((G.mem_neighborSet _ _).mp u.property)
  have hne : u3 ≠ uQ' := fun h ↦ B.v3_ne_vQ' (congrArg Subtype.val h)
  rw [huniv, Finset.sum_pair hne]

/-- Since `G` strictly contains the affine `E_6^{(1)}` subtree `{1, 2, 3, P, P', Q, Q'}`
(attached to `0`), every positive `δ`-eigenvector automatically has `δ > 2`. -/
theorem two_lt_delta (B : BeginsLikeGamma G) {δ : ℝ} (E : PositiveEigenvector G δ) : 2 < δ := by
  have h1 : E.dim B.v0 + E.dim B.v2 = δ * E.dim B.v1 := by
    simpa [B.sum_neighborSet_v1] using E.eigen B.v1
  have h2 : E.dim B.v1 + E.dim B.v3 = δ * E.dim B.v2 := by
    simpa [B.sum_neighborSet_v2] using E.eigen B.v2
  have h3 : E.dim B.v2 + E.dim B.vP + E.dim B.vQ = δ * E.dim B.v3 := by
    simpa [B.sum_neighborSet_v3] using E.eigen B.v3
  have hP : E.dim B.v3 + E.dim B.vP' = δ * E.dim B.vP := by
    simpa [B.sum_neighborSet_vP] using E.eigen B.vP
  have hQ : E.dim B.v3 + E.dim B.vQ' = δ * E.dim B.vQ := by
    simpa [B.sum_neighborSet_vQ] using E.eigen B.vQ
  have hP' : E.dim B.vP ≤ δ * E.dim B.vP' := by
    rw [← E.eigen B.vP']
    have hmem : (⟨B.vP, (G.mem_neighborSet _ _).mpr B.adj_P'P⟩ : G.neighborSet B.vP') ∈
        Finset.univ := Finset.mem_univ _
    exact Finset.single_le_sum (fun u _ ↦ le_of_lt (E.pos u.val)) hmem
  have hQ' : E.dim B.vQ ≤ δ * E.dim B.vQ' := by
    rw [← E.eigen B.vQ']
    have hmem : (⟨B.vQ, (G.mem_neighborSet _ _).mpr B.adj_Q'Q⟩ : G.neighborSet B.vQ') ∈
        Finset.univ := Finset.mem_univ _
    exact Finset.single_le_sum (fun u _ ↦ le_of_lt (E.pos u.val)) hmem
  set S : ℝ := E.dim B.v1 + 2 * E.dim B.v2 + 3 * E.dim B.v3 +
    2 * E.dim B.vP + E.dim B.vP' + 2 * E.dim B.vQ + E.dim B.vQ'
  have hS_pos : 0 < S := by
    have := E.pos B.v1; have := E.pos B.v2; have := E.pos B.v3
    have := E.pos B.vP; have := E.pos B.vP'; have := E.pos B.vQ; have := E.pos B.vQ'
    linarith
  have h0_pos : 0 < E.dim B.v0 := E.pos B.v0
  have hineq : 2 * S + E.dim B.v0 ≤ δ * S := by
    dsimp only [S]
    linarith
  nlinarith

end NeighborSums

end BeginsLikeGamma

/-- Every `δ > 2` admits a unique real parameter `q > 1` with `q + q⁻¹ = δ`. -/
theorem existsUnique_q_gt_one {δ : ℝ} (hδ : 2 < δ) :
    ∃! q : ℝ, 1 < q ∧ q + q⁻¹ = δ := by
  have hdisc : 0 < δ ^ 2 - 4 := by nlinarith
  refine ⟨(δ + Real.sqrt (δ ^ 2 - 4)) / 2, ⟨?_, ?_⟩, ?_⟩
  · have hsq : 0 < Real.sqrt (δ ^ 2 - 4) := Real.sqrt_pos.mpr hdisc
    linarith
  · have hq_pos : 0 < (δ + Real.sqrt (δ ^ 2 - 4)) / 2 := by
      have hsq : 0 < Real.sqrt (δ ^ 2 - 4) := Real.sqrt_pos.mpr hdisc
      linarith
    have hq_ne : (δ + Real.sqrt (δ ^ 2 - 4)) / 2 ≠ 0 := ne_of_gt hq_pos
    field_simp [hq_ne]
    have hsq2 : Real.sqrt (δ ^ 2 - 4) ^ 2 = δ ^ 2 - 4 := Real.sq_sqrt (le_of_lt hdisc)
    nlinarith
  · intro q ⟨hq1, hqδ⟩
    have hq_ne : q ≠ 0 := by linarith
    have hquad : (2 * q - δ) ^ 2 = δ ^ 2 - 4 := by
      have hmul : q ^ 2 + 1 = δ * q := by
        field_simp [hq_ne] at hqδ
        linarith
      nlinarith
    have h2q : 0 < 2 * q - δ := by
      have hlt : q⁻¹ < q := by
        rw [inv_lt_comm₀ (by linarith) (by linarith)]
        exact (inv_lt_one_of_one_lt₀ hq1).trans hq1
      linarith
    have hsqrt : 2 * q - δ = Real.sqrt (δ ^ 2 - 4) := by
      rw [← hquad, Real.sqrt_sq (le_of_lt h2q)]
    linarith

/-- The 5th quantum integer `[5] = q^4 + q^2 + 1 + q^(-2) + q^(-4)`, as a Laurent polynomial in
`q`. It agrees with `TauCeti.qInt ℝ (q + q⁻¹) 5`; see `qInt_five_eq_qFive`. -/
noncomputable def qFive (q : ℝ) : ℝ := q ^ 4 + q ^ 2 + 1 + q ^ (-2 : ℤ) + q ^ (-4 : ℤ)

/-- The quantum integer `[5]` at loop parameter `δ = q + q⁻¹` is `qFive q`. -/
theorem qInt_five_eq_qFive {q : ℝ} (hq : q ≠ 0) : TauCeti.qInt ℝ (q + q⁻¹) 5 = qFive q := by
  rw [TauCeti.qInt_add_two _ 3, TauCeti.qInt_add_two _ 2, TauCeti.qInt_add_two _ 1,
    TauCeti.qInt_two, TauCeti.qInt_one, qFive, zpow_neg, zpow_neg]
  norm_cast
  field_simp
  ring

/-- **Lemma 1.1** of arXiv:1302.5148v2: vertex dimensions of `0, 1, 2, 3, P, Q, P', Q'` as
functions of `q` (with `δ = q + q⁻¹`) and `r = dim(P) / dim(Q)`. -/
theorem lemma1_dimensions {V : Type*} {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    (B : BeginsLikeGamma G) {q r : ℝ} (hq : q ≠ 0)
    (E : PositiveEigenvector G (q + q⁻¹))
    (hdim0 : E.dim B.v0 = 1) (hr : E.dim B.vP = r * E.dim B.vQ) :
    E.dim B.v0 = 1 ∧
    E.dim B.v1 = q + q⁻¹ ∧
    E.dim B.v2 = q ^ 2 + 1 + q ^ (-2 : ℤ) ∧
    E.dim B.v3 = q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ) ∧
    E.dim B.vP = r / (r + 1) * (q ^ 4 + q ^ 2 + 1 + q ^ (-2 : ℤ) + q ^ (-4 : ℤ)) ∧
    E.dim B.vQ = 1 / (r + 1) * (q ^ 4 + q ^ 2 + 1 + q ^ (-2 : ℤ) + q ^ (-4 : ℤ)) ∧
    E.dim B.vP' = r / (r + 1) * (q ^ 5 + q ^ (-5 : ℤ)) +
      (r - 1) / (r + 1) * (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) ∧
    E.dim B.vQ' = 1 / (r + 1) * (q ^ 5 + q ^ (-5 : ℤ)) -
      (r - 1) / (r + 1) * (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) := by
  have hQ_pos : 0 < E.dim B.vQ := E.pos B.vQ
  have hP_pos : 0 < E.dim B.vP := E.pos B.vP
  have hr_pos : 0 < r := by
    have : 0 < r * E.dim B.vQ := hr ▸ hP_pos
    exact pos_of_mul_pos_left this (le_of_lt hQ_pos)
  have hr1 : r + 1 ≠ 0 := by linarith
  have hd1 : E.dim B.v1 = q + q⁻¹ := by
    have h0 := E.eigen B.v0
    rw [B.sum_neighborSet_v0, hdim0, mul_one] at h0
    exact h0
  have hd2 : E.dim B.v2 = q ^ 2 + 1 + q ^ (-2 : ℤ) := by
    have h1 := E.eigen B.v1
    rw [B.sum_neighborSet_v1, hdim0, hd1] at h1
    rw [zpow_neg, zpow_two]
    field_simp [hq] at h1 ⊢
    linarith
  have hd3 : E.dim B.v3 = q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ) := by
    have h2 := E.eigen B.v2
    rw [B.sum_neighborSet_v2, hd1, hd2] at h2
    rw [zpow_neg, zpow_two] at h2
    rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
    field_simp [hq] at h2 ⊢
    linarith
  have hdPQ : E.dim B.vP + E.dim B.vQ = q ^ 4 + q ^ 2 + 1 + q ^ (-2 : ℤ) + q ^ (-4 : ℤ) := by
    have h3 := E.eigen B.v3
    rw [B.sum_neighborSet_v3, hd2, hd3] at h3
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (3 : ℤ) = (3 : ℕ) from rfl,
      show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast] at h3 ⊢
    field_simp [hq] at h3 ⊢
    linarith
  have hdQ : E.dim B.vQ = 1 / (r + 1) * (q ^ 4 + q ^ 2 + 1 + q ^ (-2 : ℤ) + q ^ (-4 : ℤ)) := by
    rw [← hdPQ, hr]
    field_simp [hr1]
  have hdP : E.dim B.vP = r / (r + 1) * (q ^ 4 + q ^ 2 + 1 + q ^ (-2 : ℤ) + q ^ (-4 : ℤ)) := by
    rw [hr, hdQ]
    ring
  have hdP' : E.dim B.vP' = r / (r + 1) * (q ^ 5 + q ^ (-5 : ℤ)) +
      (r - 1) / (r + 1) * (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) := by
    have hP := E.eigen B.vP
    rw [B.sum_neighborSet_vP, hd3, hdP] at hP
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (3 : ℤ) = (3 : ℕ) from rfl,
      show (4 : ℤ) = (4 : ℕ) from rfl, show (5 : ℤ) = (5 : ℕ) from rfl, zpow_natCast] at hP ⊢
    field_simp [hq, hr1] at hP ⊢
    linarith
  have hdQ' : E.dim B.vQ' = 1 / (r + 1) * (q ^ 5 + q ^ (-5 : ℤ)) -
      (r - 1) / (r + 1) * (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) := by
    have hQ := E.eigen B.vQ
    rw [B.sum_neighborSet_vQ, hd3, hdQ] at hQ
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (3 : ℤ) = (3 : ℕ) from rfl,
      show (4 : ℤ) = (4 : ℕ) from rfl, show (5 : ℤ) = (5 : ℕ) from rfl, zpow_natCast] at hQ ⊢
    field_simp [hq, hr1] at hQ ⊢
    linarith
  exact ⟨hdim0, hd1, hd2, hd3, hdP, hdQ, hdP', hdQ'⟩

/-- **Lemma 1.2** (first part, `ω = -1, r = 1`) of arXiv:1302.5148v2. -/
theorem lemma2_omega_neg_one {V : Type*} {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    (B : BeginsLikeGamma G) {q : ℝ} (hq : q ≠ 0)
    (E : PositiveEigenvector G (q + q⁻¹))
    (hdim0 : E.dim B.v0 = 1) (hr : E.dim B.vP = E.dim B.vQ) :
    E.dim B.vP = (1 / 2) * (q ^ 4 + q ^ 2 + 1 + q ^ (-2 : ℤ) + q ^ (-4 : ℤ)) ∧
    E.dim B.vQ = (1 / 2) * (q ^ 4 + q ^ 2 + 1 + q ^ (-2 : ℤ) + q ^ (-4 : ℤ)) ∧
    E.dim B.vP' = (1 / 2) * (q ^ 5 + q ^ (-5 : ℤ)) ∧
    E.dim B.vQ' = (1 / 2) * (q ^ 5 + q ^ (-5 : ℤ)) := by
  have h1 := lemma1_dimensions B hq E hdim0 (r := 1) (by simpa using hr)
  rcases h1 with ⟨_, _, _, _, hP, hQ, hP', hQ'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hP]; ring
  · rw [hQ]; ring
  · rw [hP']; ring
  · rw [hQ']; ring

/-- **Lemma 1.2** (second part, `ω = +1`, `r = ([5] + 1) / ([5] - 1)`) of arXiv:1302.5148v2. -/
theorem lemma2_omega_pos_one {V : Type*} {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹))
    (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = ((qFive q + 1) / (qFive q - 1)) * E.dim B.vQ) :
    (qFive q + 1) / (qFive q - 1) =
      (q ^ 8 + q ^ 6 + 2 * q ^ 4 + q ^ 2 + 1) / (q ^ 8 + q ^ 6 + q ^ 2 + 1) ∧
    E.dim B.vP = (1 / 2) * (q ^ 4 + q ^ 2 + 2 + q ^ (-2 : ℤ) + q ^ (-4 : ℤ)) ∧
    E.dim B.vQ = (1 / 2) * (q ^ 4 + q ^ 2 + q ^ (-2 : ℤ) + q ^ (-4 : ℤ)) ∧
    E.dim B.vP' = (1 / 2) * (q ^ 5 + q + q⁻¹ + q ^ (-5 : ℤ)) ∧
    E.dim B.vQ' = (1 / 2) * (q ^ 5 - q - q⁻¹ + q ^ (-5 : ℤ)) := by
  have hq0 : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  have hden1 : q ^ 8 + q ^ 6 + q ^ 2 + 1 ≠ 0 := by positivity
  have hq5_gt : 1 < qFive q := by
    unfold qFive
    have h1 : 0 < q ^ 4 := by positivity
    have h2 : 0 < q ^ 2 := by positivity
    have h3 : 0 < q ^ (-2 : ℤ) := zpow_pos hqpos _
    have h4 : 0 < q ^ (-4 : ℤ) := zpow_pos hqpos _
    linarith
  have hq5_sub : qFive q - 1 ≠ 0 := by linarith
  have hr_eq : (qFive q + 1) / (qFive q - 1) =
      (q ^ 8 + q ^ 6 + 2 * q ^ 4 + q ^ 2 + 1) / (q ^ 8 + q ^ 6 + q ^ 2 + 1) := by
    have hq5_eq : qFive q - 1 = (q ^ 8 + q ^ 6 + q ^ 2 + 1) / q ^ 4 := by
      unfold qFive
      simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (4 : ℤ) = (4 : ℕ) from rfl,
        zpow_natCast]
      field_simp [hq0]
      ring
    have hq5_add : qFive q + 1 = (q ^ 8 + q ^ 6 + 2 * q ^ 4 + q ^ 2 + 1) / q ^ 4 := by
      unfold qFive
      simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (4 : ℤ) = (4 : ℕ) from rfl,
        zpow_natCast]
      field_simp [hq0]
      ring
    rw [hq5_eq, hq5_add]
    field_simp [hq0, hden1]
  have h1 := lemma1_dimensions B hq0 E hdim0 hr
  rcases h1 with ⟨_, _, _, _, hP, hQ, hP', hQ'⟩
  have hden2 : q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
  have hr_sum : (qFive q + 1) / (qFive q - 1) + 1 =
      2 * (q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) / (q ^ 8 + q ^ 6 + q ^ 2 + 1) := by
    rw [hr_eq]; field_simp [hden1]; ring
  have hr_diff : (qFive q + 1) / (qFive q - 1) - 1 =
      2 * q ^ 4 / (q ^ 8 + q ^ 6 + q ^ 2 + 1) := by
    rw [hr_eq]; field_simp [hden1]; ring
  refine ⟨hr_eq, ?_, ?_, ?_, ?_⟩
  · rw [hP, hr_sum, hr_eq]
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (4 : ℤ) = (4 : ℕ) from rfl,
      zpow_natCast]
    field_simp [hq0, hden1, hden2]
  · rw [hQ, hr_sum]
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (4 : ℤ) = (4 : ℕ) from rfl,
      zpow_natCast]
    field_simp [hq0, hden1, hden2]
  · rw [hP', hr_sum, hr_diff, hr_eq]
    simp only [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, show (5 : ℤ) = (5 : ℕ) from rfl,
      zpow_natCast]
    field_simp [hq0, hden1, hden2]; ring
  · rw [hQ', hr_sum, hr_diff]
    simp only [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, show (5 : ℤ) = (5 : ℕ) from rfl,
      zpow_natCast]
    field_simp [hq0, hden1, hden2]; ring

/-! ### Explicit path enumerations for the six matrix blocks in `𝒜` -/

namespace BeginsLikeGamma

variable {V : Type*} {G : SimpleGraph V} (B : BeginsLikeGamma G)

/-- The eight named vertices of `Γ` indexed by `Fin 8` (`0, 1, 2, 3, P, Q, P', Q'`). -/
private def gammaVert (i : Fin 8) : V :=
  [B.v0, B.v1, B.v2, B.v3, B.vP, B.vQ, B.vP', B.vQ'].get (i.cast rfl)

private lemma gammaVert_injective : Function.Injective B.gammaVert := by
  intro i j hij
  exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp B.distinct) hij))

/-- Adjacency relation on the eight named vertices of `Γ`. -/
private def gammaAdj : Fin 8 → Fin 8 → Bool
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2
  | 3, 4 | 4, 3 | 3, 5 | 5, 3 | 4, 6 | 6, 4 | 5, 7 | 7, 5 => true
  | _, _ => false

private lemma adj_gammaVert {i : Fin 8} (hi : i.val < 6) {w : V} (hadj : G.Adj (B.gammaVert i) w) :
    ∃ j : Fin 8, gammaAdj i j = true ∧ w = B.gammaVert j := by
  fin_cases i
  · rcases (B.adj_v0 w).mp hadj with rfl; exact ⟨1, rfl, rfl⟩
  · rcases (B.adj_v1 w).mp hadj with rfl | rfl
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
  · rcases (B.adj_v2 w).mp hadj with rfl | rfl
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨3, rfl, rfl⟩
  · rcases (B.adj_v3 w).mp hadj with rfl | rfl | rfl
    · exact ⟨2, rfl, rfl⟩
    · exact ⟨4, rfl, rfl⟩
    · exact ⟨5, rfl, rfl⟩
  · rcases (B.adj_vP w).mp hadj with rfl | rfl
    · exact ⟨3, rfl, rfl⟩
    · exact ⟨6, rfl, rfl⟩
  · rcases (B.adj_vQ w).mp hadj with rfl | rfl
    · exact ⟨3, rfl, rfl⟩
    · exact ⟨7, rfl, rfl⟩
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)

/-- Every length-4 path between endpoints `(i0, i4)` in one of the six blocks `0P, 0Q, 22, 2P, 2Q,
PQ` stays inside the eight named vertices of `Γ` (using `no_common_depth6` for the `P, Q` block). -/
private lemma path4_mem_gammaTriples {i0 i4 : Fin 8}
    (hblock : ((i0 = 0 ∨ i0 = 2) ∧ i4.val < 6) ∨ (i0 = 4 ∧ i4 = 5))
    (p : Path4 G (B.gammaVert i0) (B.gammaVert i4)) :
    ∃ i1 i2 i3 : Fin 8,
      gammaAdj i0 i1 = true ∧ gammaAdj i1 i2 = true ∧
      gammaAdj i2 i3 = true ∧ gammaAdj i3 i4 = true ∧
      p.v₁ = B.gammaVert i1 ∧ p.v₂ = B.gammaVert i2 ∧ p.v₃ = B.gammaVert i3 := by
  have hi0 : i0.val < 6 := by rcases hblock with ⟨rfl | rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hi4 : i4.val < 6 := by
    rcases hblock with ⟨_, h⟩ | ⟨_, rfl⟩
    · exact h
    · decide
  rcases B.adj_gammaVert hi0 p.adj₀₁ with ⟨i1, h01, hv1⟩
  rcases B.adj_gammaVert hi4 p.adj₃₄.symm with ⟨i3, h43, hv3⟩
  have hsymm : ∀ a b : Fin 8, gammaAdj a b = true → gammaAdj b a = true := by decide
  have h34 : gammaAdj i3 i4 = true := hsymm i4 i3 h43
  have hstep_from_left : i1.val < 4 →
      ∃ i2 : Fin 8, gammaAdj i1 i2 = true ∧ gammaAdj i2 i3 = true ∧ p.v₂ = B.gammaVert i2 := by
    intro hi1
    rcases B.adj_gammaVert (by omega) (hv1 ▸ p.adj₁₂) with ⟨i2, h12, hv2⟩
    have hi2 : i2.val < 6 :=
      (by decide : ∀ a b : Fin 8, a.val < 4 → gammaAdj a b = true → b.val < 6) i1 i2 hi1 h12
    rcases B.adj_gammaVert hi2 (hv2 ▸ p.adj₂₃) with ⟨i3', h23', hv3'⟩
    have hi3eq : i3' = i3 := B.gammaVert_injective (hv3'.symm.trans hv3)
    exact ⟨i2, h12, hi3eq ▸ h23', hv2⟩
  rcases hblock with ⟨rfl | rfl, _⟩ | ⟨rfl, rfl⟩
  · have hi1 : i1.val < 4 :=
      (by decide : ∀ a : Fin 8, gammaAdj 0 a = true → a.val < 4) i1 h01
    rcases hstep_from_left hi1 with ⟨i2, h12, h23, hv2⟩
    exact ⟨i1, i2, i3, h01, h12, h23, h34, hv1, hv2, hv3⟩
  · have hi1 : i1.val < 4 :=
      (by decide : ∀ a : Fin 8, gammaAdj 2 a = true → a.val < 4) i1 h01
    rcases hstep_from_left hi1 with ⟨i2, h12, h23, hv2⟩
    exact ⟨i1, i2, i3, h01, h12, h23, h34, hv1, hv2, hv3⟩
  · have hi1_cases : i1 = 3 ∨ i1 = 6 :=
      (by decide : ∀ a : Fin 8, gammaAdj 4 a = true → a = 3 ∨ a = 6) i1 h01
    have hi3_cases : i3 = 3 ∨ i3 = 7 :=
      (by decide : ∀ a : Fin 8, gammaAdj 5 a = true → a = 3 ∨ a = 7) i3 h43
    rcases hi1_cases with rfl | rfl
    · rcases hstep_from_left (by decide) with ⟨i2, h12, h23, hv2⟩
      exact ⟨3, i2, i3, h01, h12, h23, h34, hv1, hv2, hv3⟩
    · rcases hi3_cases with rfl | rfl
      · rcases B.adj_gammaVert (by decide) (hv3 ▸ p.adj₂₃.symm) with ⟨i2, h32, hv2⟩
        have hi2 : i2.val < 6 :=
          (by decide : ∀ a : Fin 8, gammaAdj 3 a = true → a.val < 6) i2 h32
        rcases B.adj_gammaVert hi2 (hv2 ▸ p.adj₁₂.symm) with ⟨i1', h21', hv1'⟩
        have hi1eq : i1' = 6 := B.gammaVert_injective (hv1'.symm.trans hv1)
        exact ⟨6, i2, 3, h01, hsymm i2 6 (hi1eq ▸ h21'), hsymm 3 i2 h32, h34, hv1, hv2, hv3⟩
      · exfalso
        have hP' : p.v₁ = B.vP' := hv1
        have hQ' : p.v₃ = B.vQ' := hv3
        exact B.no_common_depth6 p.v₂ (hP' ▸ p.adj₁₂) (hQ' ▸ p.adj₂₃.symm)

private lemma nodup_path4_of_triples {a b : V} (l : List (Path4 G a b))
    (t : List (Fin 8 × Fin 8 × Fin 8)) (ht : t.Nodup)
    (heq : l.map (fun p ↦ (p.v₁, p.v₂, p.v₃)) =
      t.map (fun x ↦ (B.gammaVert x.fst, B.gammaVert x.snd.fst, B.gammaVert x.snd.snd))) :
    l.Nodup := by
  refine List.Nodup.of_map (fun p ↦ (p.v₁, p.v₂, p.v₃)) ?_
  rw [heq]
  refine ht.map ?_
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (B.gammaVert_injective h.left)
    (Prod.ext (B.gammaVert_injective h.right.left) (B.gammaVert_injective h.right.right))

-- Block M_{0, P} (1 path)
/-- The unique length-4 path `0 - 1 - 2 - 3 - P`. -/
@[expose] def p0123P : Path4 G B.v0 B.vP :=
  ⟨B.v1, B.v2, B.v3, B.adj_01, B.adj_12, B.adj_23, B.adj_3P⟩

lemma path4_0P_eq (p : Path4 G B.v0 B.vP) : p = B.p0123P := by
  rcases B.path4_mem_gammaTriples (i0 := 0) (i4 := 4) (by decide) p with
    ⟨i1, i2, i3, h01, h12, h23, h34, hv1, hv2, hv3⟩
  have h : (i1, i2, i3) = (1, 2, 3) :=
    (by decide : ∀ a b c : Fin 8, gammaAdj 0 a = true → gammaAdj a b = true →
      gammaAdj b c = true → gammaAdj c 4 = true → (a, b, c) = (1, 2, 3)) i1 i2 i3 h01 h12 h23 h34
  cases h
  exact Path4.ext hv1 hv2 hv3

-- Block M_{0, Q} (1 path)
/-- The unique length-4 path `0 - 1 - 2 - 3 - Q`. -/
@[expose] def p0123Q : Path4 G B.v0 B.vQ :=
  ⟨B.v1, B.v2, B.v3, B.adj_01, B.adj_12, B.adj_23, B.adj_3Q⟩

lemma path4_0Q_eq (p : Path4 G B.v0 B.vQ) : p = B.p0123Q := by
  rcases B.path4_mem_gammaTriples (i0 := 0) (i4 := 5) (by decide) p with
    ⟨i1, i2, i3, h01, h12, h23, h34, hv1, hv2, hv3⟩
  have h : (i1, i2, i3) = (1, 2, 3) :=
    (by decide : ∀ a b c : Fin 8, gammaAdj 0 a = true → gammaAdj a b = true →
      gammaAdj b c = true → gammaAdj c 5 = true → (a, b, c) = (1, 2, 3)) i1 i2 i3 h01 h12 h23 h34
  cases h
  exact Path4.ext hv1 hv2 hv3

-- Block M_{2, 2} (7 paths)
/-- Length-4 path `2 - 1 - 0 - 1 - 2`. -/
@[expose]
def p21012 : Path4 G B.v2 B.v2 := ⟨B.v1, B.v0, B.v1, B.adj_21, B.adj_10, B.adj_01, B.adj_12⟩
/-- Length-4 path `2 - 1 - 2 - 1 - 2`. -/
@[expose]
def p21212 : Path4 G B.v2 B.v2 := ⟨B.v1, B.v2, B.v1, B.adj_21, B.adj_12, B.adj_21, B.adj_12⟩
/-- Length-4 path `2 - 1 - 2 - 3 - 2`. -/
@[expose]
def p21232 : Path4 G B.v2 B.v2 := ⟨B.v1, B.v2, B.v3, B.adj_21, B.adj_12, B.adj_23, B.adj_32⟩
/-- Length-4 path `2 - 3 - 2 - 1 - 2`. -/
@[expose]
def p23212 : Path4 G B.v2 B.v2 := ⟨B.v3, B.v2, B.v1, B.adj_23, B.adj_32, B.adj_21, B.adj_12⟩
/-- Length-4 path `2 - 3 - 2 - 3 - 2`. -/
@[expose]
def p23232 : Path4 G B.v2 B.v2 := ⟨B.v3, B.v2, B.v3, B.adj_23, B.adj_32, B.adj_23, B.adj_32⟩
/-- Length-4 path `2 - 3 - P - 3 - 2`. -/
@[expose]
def p23P32 : Path4 G B.v2 B.v2 := ⟨B.v3, B.vP, B.v3, B.adj_23, B.adj_3P, B.adj_P3, B.adj_32⟩
/-- Length-4 path `2 - 3 - Q - 3 - 2`. -/
@[expose]
def p23Q32 : Path4 G B.v2 B.v2 := ⟨B.v3, B.vQ, B.v3, B.adj_23, B.adj_3Q, B.adj_Q3, B.adj_32⟩

lemma path4_22_cases (p : Path4 G B.v2 B.v2) :
    p = B.p21012 ∨ p = B.p21212 ∨ p = B.p21232 ∨ p = B.p23212 ∨
    p = B.p23232 ∨ p = B.p23P32 ∨ p = B.p23Q32 := by
  rcases B.path4_mem_gammaTriples (i0 := 2) (i4 := 2) (by decide) p with
    ⟨i1, i2, i3, h01, h12, h23, h34, hv1, hv2, hv3⟩
  have h : (i1, i2, i3) = (1, 0, 1) ∨ (i1, i2, i3) = (1, 2, 1) ∨ (i1, i2, i3) = (1, 2, 3) ∨
      (i1, i2, i3) = (3, 2, 1) ∨ (i1, i2, i3) = (3, 2, 3) ∨ (i1, i2, i3) = (3, 4, 3) ∨
      (i1, i2, i3) = (3, 5, 3) :=
    (by decide : ∀ a b c : Fin 8, gammaAdj 2 a = true → gammaAdj a b = true →
      gammaAdj b c = true → gammaAdj c 2 = true →
      (a, b, c) = (1, 0, 1) ∨ (a, b, c) = (1, 2, 1) ∨ (a, b, c) = (1, 2, 3) ∨
      (a, b, c) = (3, 2, 1) ∨ (a, b, c) = (3, 2, 3) ∨ (a, b, c) = (3, 4, 3) ∨
      (a, b, c) = (3, 5, 3)) i1 i2 i3 h01 h12 h23 h34
  rcases h with h | h | h | h | h | h | h <;> cases h <;>
    simp [Path4.ext_iff, gammaVert, p21012, p21212, p21232, p23212, p23232, p23P32, p23Q32,
      hv1, hv2, hv3]

-- Block M_{2, P} (5 paths)
/-- Length-4 path `2 - 1 - 2 - 3 - P`. -/
@[expose]
def p2123P : Path4 G B.v2 B.vP := ⟨B.v1, B.v2, B.v3, B.adj_21, B.adj_12, B.adj_23, B.adj_3P⟩
/-- Length-4 path `2 - 3 - 2 - 3 - P`. -/
@[expose]
def p2323P : Path4 G B.v2 B.vP := ⟨B.v3, B.v2, B.v3, B.adj_23, B.adj_32, B.adj_23, B.adj_3P⟩
/-- Length-4 path `2 - 3 - P - 3 - P`. -/
@[expose]
def p23P3P : Path4 G B.v2 B.vP := ⟨B.v3, B.vP, B.v3, B.adj_23, B.adj_3P, B.adj_P3, B.adj_3P⟩
/-- Length-4 path `2 - 3 - Q - 3 - P`. -/
@[expose]
def p23Q3P : Path4 G B.v2 B.vP := ⟨B.v3, B.vQ, B.v3, B.adj_23, B.adj_3Q, B.adj_Q3, B.adj_3P⟩
/-- Length-4 path `2 - 3 - P - P' - P`. -/
@[expose]
def p23PP'P : Path4 G B.v2 B.vP := ⟨B.v3, B.vP, B.vP', B.adj_23, B.adj_3P, B.adj_PP', B.adj_P'P⟩

lemma path4_2P_cases (p : Path4 G B.v2 B.vP) :
    p = B.p2123P ∨ p = B.p2323P ∨ p = B.p23P3P ∨ p = B.p23Q3P ∨ p = B.p23PP'P := by
  rcases B.path4_mem_gammaTriples (i0 := 2) (i4 := 4) (by decide) p with
    ⟨i1, i2, i3, h01, h12, h23, h34, hv1, hv2, hv3⟩
  have h : (i1, i2, i3) = (1, 2, 3) ∨ (i1, i2, i3) = (3, 2, 3) ∨ (i1, i2, i3) = (3, 4, 3) ∨
      (i1, i2, i3) = (3, 5, 3) ∨ (i1, i2, i3) = (3, 4, 6) :=
    (by decide : ∀ a b c : Fin 8, gammaAdj 2 a = true → gammaAdj a b = true →
      gammaAdj b c = true → gammaAdj c 4 = true →
      (a, b, c) = (1, 2, 3) ∨ (a, b, c) = (3, 2, 3) ∨ (a, b, c) = (3, 4, 3) ∨
      (a, b, c) = (3, 5, 3) ∨ (a, b, c) = (3, 4, 6)) i1 i2 i3 h01 h12 h23 h34
  rcases h with h | h | h | h | h <;> cases h <;>
    simp [Path4.ext_iff, gammaVert, p2123P, p2323P, p23P3P, p23Q3P, p23PP'P, hv1, hv2, hv3]

-- Block M_{2, Q} (5 paths)
/-- Length-4 path `2 - 1 - 2 - 3 - Q`. -/
@[expose]
def p2123Q : Path4 G B.v2 B.vQ := ⟨B.v1, B.v2, B.v3, B.adj_21, B.adj_12, B.adj_23, B.adj_3Q⟩
/-- Length-4 path `2 - 3 - 2 - 3 - Q`. -/
@[expose]
def p2323Q : Path4 G B.v2 B.vQ := ⟨B.v3, B.v2, B.v3, B.adj_23, B.adj_32, B.adj_23, B.adj_3Q⟩
/-- Length-4 path `2 - 3 - P - 3 - Q`. -/
@[expose]
def p23P3Q : Path4 G B.v2 B.vQ := ⟨B.v3, B.vP, B.v3, B.adj_23, B.adj_3P, B.adj_P3, B.adj_3Q⟩
/-- Length-4 path `2 - 3 - Q - 3 - Q`. -/
@[expose]
def p23Q3Q : Path4 G B.v2 B.vQ := ⟨B.v3, B.vQ, B.v3, B.adj_23, B.adj_3Q, B.adj_Q3, B.adj_3Q⟩
/-- Length-4 path `2 - 3 - Q - Q' - Q`. -/
@[expose]
def p23QQ'Q : Path4 G B.v2 B.vQ := ⟨B.v3, B.vQ, B.vQ', B.adj_23, B.adj_3Q, B.adj_QQ', B.adj_Q'Q⟩

lemma path4_2Q_cases (p : Path4 G B.v2 B.vQ) :
    p = B.p2123Q ∨ p = B.p2323Q ∨ p = B.p23P3Q ∨ p = B.p23Q3Q ∨ p = B.p23QQ'Q := by
  rcases B.path4_mem_gammaTriples (i0 := 2) (i4 := 5) (by decide) p with
    ⟨i1, i2, i3, h01, h12, h23, h34, hv1, hv2, hv3⟩
  have h : (i1, i2, i3) = (1, 2, 3) ∨ (i1, i2, i3) = (3, 2, 3) ∨ (i1, i2, i3) = (3, 4, 3) ∨
      (i1, i2, i3) = (3, 5, 3) ∨ (i1, i2, i3) = (3, 5, 7) :=
    (by decide : ∀ a b c : Fin 8, gammaAdj 2 a = true → gammaAdj a b = true →
      gammaAdj b c = true → gammaAdj c 5 = true →
      (a, b, c) = (1, 2, 3) ∨ (a, b, c) = (3, 2, 3) ∨ (a, b, c) = (3, 4, 3) ∨
      (a, b, c) = (3, 5, 3) ∨ (a, b, c) = (3, 5, 7)) i1 i2 i3 h01 h12 h23 h34
  rcases h with h | h | h | h | h <;> cases h <;>
    simp [Path4.ext_iff, gammaVert, p2123Q, p2323Q, p23P3Q, p23Q3Q, p23QQ'Q, hv1, hv2, hv3]

-- Block M_{P, Q} (5 paths, using `no_common_depth6`!)
/-- Length-4 path `P - 3 - 2 - 3 - Q`. -/
@[expose]
def pP323Q : Path4 G B.vP B.vQ := ⟨B.v3, B.v2, B.v3, B.adj_P3, B.adj_32, B.adj_23, B.adj_3Q⟩
/-- Length-4 path `P - 3 - P - 3 - Q`. -/
@[expose]
def pP3P3Q : Path4 G B.vP B.vQ := ⟨B.v3, B.vP, B.v3, B.adj_P3, B.adj_3P, B.adj_P3, B.adj_3Q⟩
/-- Length-4 path `P - 3 - Q - 3 - Q`. -/
@[expose]
def pP3Q3Q : Path4 G B.vP B.vQ := ⟨B.v3, B.vQ, B.v3, B.adj_P3, B.adj_3Q, B.adj_Q3, B.adj_3Q⟩
/-- Length-4 path `P - P' - P - 3 - Q`. -/
@[expose]
def pPP'P3Q : Path4 G B.vP B.vQ := ⟨B.vP', B.vP, B.v3, B.adj_PP', B.adj_P'P, B.adj_P3, B.adj_3Q⟩
/-- Length-4 path `P - 3 - Q - Q' - Q`. -/
@[expose]
def pP3QQ'Q : Path4 G B.vP B.vQ := ⟨B.v3, B.vQ, B.vQ', B.adj_P3, B.adj_3Q, B.adj_QQ', B.adj_Q'Q⟩

/-- Every length-4 path from `P` to `Q` stays within depths `≤ 5` (crucially using the
hypothesis `no_common_depth6` that no vertex is adjacent to both `P'` and `Q'`). -/
lemma path4_PQ_cases (p : Path4 G B.vP B.vQ) :
    p = B.pP323Q ∨ p = B.pP3P3Q ∨ p = B.pP3Q3Q ∨ p = B.pPP'P3Q ∨ p = B.pP3QQ'Q := by
  rcases B.path4_mem_gammaTriples (i0 := 4) (i4 := 5) (by decide) p with
    ⟨i1, i2, i3, h01, h12, h23, h34, hv1, hv2, hv3⟩
  have h : (i1, i2, i3) = (3, 2, 3) ∨ (i1, i2, i3) = (3, 4, 3) ∨ (i1, i2, i3) = (3, 5, 3) ∨
      (i1, i2, i3) = (6, 4, 3) ∨ (i1, i2, i3) = (3, 5, 7) :=
    (by decide : ∀ a b c : Fin 8, gammaAdj 4 a = true → gammaAdj a b = true →
      gammaAdj b c = true → gammaAdj c 5 = true →
      (a, b, c) = (3, 2, 3) ∨ (a, b, c) = (3, 4, 3) ∨ (a, b, c) = (3, 5, 3) ∨
      (a, b, c) = (6, 4, 3) ∨ (a, b, c) = (3, 5, 7)) i1 i2 i3 h01 h12 h23 h34
  rcases h with h | h | h | h | h <;> cases h <;>
    simp [Path4.ext_iff, gammaVert, pP323Q, pP3P3Q, pP3Q3Q, pPP'P3Q, pP3QQ'Q, hv1, hv2, hv3]

section BlockSums

variable [∀ v, Fintype (G.neighborSet v)]

private lemma sum_univ_of_nodup_list {α M : Type*} [Fintype α] [AddCommMonoid M]
    (l : List α) (hnd : l.Nodup) (hmem : ∀ x : α, x ∈ l) (f : α → M) :
    ∑ x : α, f x = (l.map f).sum := by
  classical
  have huniv : (Finset.univ : Finset α) = l.toFinset := by
    ext x
    simp [hmem x]
  rw [huniv, List.sum_toFinset _ hnd]

/-- Sum over `Path4 G v0 vP` has 1 term. -/
lemma sum_path4_0P {M : Type*} [AddCommMonoid M] (f : Path4 G B.v0 B.vP → M) :
    ∑ p : Path4 G B.v0 B.vP, f p = f B.p0123P := by
  rw [Finset.sum_eq_single B.p0123P]
  · intro p _ hp; exact absurd (B.path4_0P_eq p) hp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Sum over `Path4 G v0 vQ` has 1 term. -/
lemma sum_path4_0Q {M : Type*} [AddCommMonoid M] (f : Path4 G B.v0 B.vQ → M) :
    ∑ p : Path4 G B.v0 B.vQ, f p = f B.p0123Q := by
  rw [Finset.sum_eq_single B.p0123Q]
  · intro p _ hp; exact absurd (B.path4_0Q_eq p) hp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Sum over `Path4 G v2 v2` has 7 terms. -/
lemma sum_path4_22 {M : Type*} [AddCommMonoid M] (f : Path4 G B.v2 B.v2 → M) :
    ∑ p : Path4 G B.v2 B.v2, f p =
      f B.p21012 + f B.p21212 + f B.p21232 + f B.p23212 +
      f B.p23232 + f B.p23P32 + f B.p23Q32 := by
  rw [sum_univ_of_nodup_list
    [B.p21012, B.p21212, B.p21232, B.p23212, B.p23232, B.p23P32, B.p23Q32]
    (B.nodup_path4_of_triples _
      [(1, 0, 1), (1, 2, 1), (1, 2, 3), (3, 2, 1), (3, 2, 3), (3, 4, 3), (3, 5, 3)]
      (by decide) rfl)
    (fun p ↦ by simpa [List.mem_cons] using B.path4_22_cases p)]
  simp [add_assoc]

/-- Sum over `Path4 G v2 vP` has 5 terms. -/
lemma sum_path4_2P {M : Type*} [AddCommMonoid M] (f : Path4 G B.v2 B.vP → M) :
    ∑ p : Path4 G B.v2 B.vP, f p =
      f B.p2123P + f B.p2323P + f B.p23P3P + f B.p23Q3P + f B.p23PP'P := by
  rw [sum_univ_of_nodup_list
    [B.p2123P, B.p2323P, B.p23P3P, B.p23Q3P, B.p23PP'P]
    (B.nodup_path4_of_triples _
      [(1, 2, 3), (3, 2, 3), (3, 4, 3), (3, 5, 3), (3, 4, 6)]
      (by decide) rfl)
    (fun p ↦ by simpa [List.mem_cons] using B.path4_2P_cases p)]
  simp [add_assoc]

/-- Sum over `Path4 G v2 vQ` has 5 terms. -/
lemma sum_path4_2Q {M : Type*} [AddCommMonoid M] (f : Path4 G B.v2 B.vQ → M) :
    ∑ p : Path4 G B.v2 B.vQ, f p =
      f B.p2123Q + f B.p2323Q + f B.p23P3Q + f B.p23Q3Q + f B.p23QQ'Q := by
  rw [sum_univ_of_nodup_list
    [B.p2123Q, B.p2323Q, B.p23P3Q, B.p23Q3Q, B.p23QQ'Q]
    (B.nodup_path4_of_triples _
      [(1, 2, 3), (3, 2, 3), (3, 4, 3), (3, 5, 3), (3, 5, 7)]
      (by decide) rfl)
    (fun p ↦ by simpa [List.mem_cons] using B.path4_2Q_cases p)]
  simp [add_assoc]

/-- Sum over `Path4 G vP vQ` has 5 terms (using `no_common_depth6`). -/
lemma sum_path4_PQ {M : Type*} [AddCommMonoid M] (f : Path4 G B.vP B.vQ → M) :
    ∑ p : Path4 G B.vP B.vQ, f p =
      f B.pP323Q + f B.pP3P3Q + f B.pP3Q3Q + f B.pPP'P3Q + f B.pP3QQ'Q := by
  rw [sum_univ_of_nodup_list
    [B.pP323Q, B.pP3P3Q, B.pP3Q3Q, B.pPP'P3Q, B.pP3QQ'Q]
    (B.nodup_path4_of_triples _
      [(3, 2, 3), (3, 4, 3), (3, 5, 3), (6, 4, 3), (3, 5, 7)]
      (by decide) rfl)
    (fun p ↦ by simpa [List.mem_cons] using B.path4_PQ_cases p)]
  simp [add_assoc]

end BlockSums

end BeginsLikeGamma

section OmegaPosOneWitness

/-- Adjacency predicate for the 10-vertex tree `0-1-2-3`, `3-P-P'-{L₁, L₂}`, `3-Q-Q'`
(vertices `0=0, 1=1, 2=2, 3=3, 4=P, 5=P', 6=L₁, 7=Q, 8=Q', 9=L₂`), witnessing the
`ω = +1` dimension ratio `r = ([5] + 1) / ([5] - 1)` at index `δ^2 = 3 + √2`. -/
@[expose] def omegaPosOneAdj (u v : Fin 10) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
  (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
  (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
  (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5) ∨
  (u = 5 ∧ v = 9) ∨ (u = 9 ∧ v = 5) ∨
  (u = 3 ∧ v = 7) ∨ (u = 7 ∧ v = 3) ∨
  (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7)

instance : DecidableRel omegaPosOneAdj := fun u v ↦ by
  unfold omegaPosOneAdj; infer_instance

/-- The 10-vertex tree `0-1-2-3`, `3-P-P'-{L₁, L₂}`, `3-Q-Q'` witnessing the `ω = +1`
dimension-ratio and lowest-weight hypotheses. -/
@[expose] def omegaPosOneGraph : SimpleGraph (Fin 10) where
  Adj := omegaPosOneAdj
  symm := by
    have h : ∀ u v : Fin 10, omegaPosOneAdj u v → omegaPosOneAdj v u := by decide
    exact ⟨h⟩
  loopless := by
    have h : ∀ u : Fin 10, ¬omegaPosOneAdj u u := by decide
    exact ⟨h⟩

instance : DecidableRel omegaPosOneGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (omegaPosOneAdj u v))

/-- `omegaPosOneGraph` satisfies `BeginsLikeGamma`. -/
@[expose] def omegaPosOneBeginsLikeGamma : BeginsLikeGamma omegaPosOneGraph where
  v0 := 0
  v1 := 1
  v2 := 2
  v3 := 3
  vP := 4
  vQ := 7
  vP' := 5
  vQ' := 8
  distinct := by decide
  adj_v0 := fun u ↦ by revert u; decide
  adj_v1 := fun u ↦ by revert u; decide
  adj_v2 := fun u ↦ by revert u; decide
  adj_v3 := fun u ↦ by revert u; decide
  adj_vP := fun u ↦ by revert u; decide
  adj_vQ := fun u ↦ by revert u; decide
  no_common_depth6 := fun u hP' hQ' ↦ by revert u hP' hQ'; decide

/-- Vertex dimensions of `omegaPosOneGraph` at `δ^2 = 3 + √2`. -/
@[expose] noncomputable def omegaPosOneDim (δ : ℝ) : Fin 10 → ℝ
  | 0 => 1
  | 1 => δ
  | 2 => δ ^ 2 - 1
  | 3 => δ * (δ ^ 2 - 2)
  | 4 => (3 * (δ ^ 2 - 2) + 1) / 2
  | 5 => δ * (δ ^ 2 - 1) / 2
  | 6 => (δ ^ 2 - 1) / 2
  | 7 => (3 * (δ ^ 2 - 2) - 1) / 2
  | 8 => δ * (δ ^ 2 - 3) / 2
  | 9 => (δ ^ 2 - 1) / 2

private lemma sum_omegaPosOne_neighbors {M : Type*} [AddCommMonoid M] (v : Fin 10)
    (f : Fin 10 → M) :
    ∑ u : omegaPosOneGraph.neighborSet v, f u.val =
      ∑ w : Fin 10, if omegaPosOneAdj v w then f w else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun u _ ↦ u.val)
    (fun u _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (omegaPosOneGraph.mem_neighborSet v u.val).mp u.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (omegaPosOneGraph.mem_neighborSet v w).mpr (Finset.mem_filter.mp hw).right⟩,
      Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma omegaPosOne_sum_fin10 {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ w : Fin 10, f w =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

private lemma omegaPosOneDim_ge_one {δ : ℝ} (hδpos : 0 < δ)
    (ht : δ ^ 2 = 3 + Real.sqrt 2) (v : Fin 10) :
    1 ≤ omegaPosOneDim δ v := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt2 : (1.4 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hδgt2 : 2 < δ := by nlinarith
  fin_cases v <;> simp only [omegaPosOneDim] <;> nlinarith

/-- Positive `δ`-eigenvector on `omegaPosOneGraph` at `δ^2 = 3 + √2`. -/
noncomputable def omegaPosOneEigen {δ : ℝ} (hδpos : 0 < δ)
    (ht : δ ^ 2 = 3 + Real.sqrt 2) :
    PositiveEigenvector omegaPosOneGraph δ where
  dim := omegaPosOneDim δ
  pos v := lt_of_lt_of_le one_pos (omegaPosOneDim_ge_one hδpos ht v)
  eigen v := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hδ4 : δ ^ 4 = 6 * δ ^ 2 - 7 := by nlinarith [ht, hsq2]
    rw [sum_omegaPosOne_neighbors, omegaPosOne_sum_fin10]
    fin_cases v
    · simp +decide only [↓reduceIte, add_zero]; simp only [omegaPosOneDim]; ring
    · simp +decide only [↓reduceIte, add_zero]; simp only [omegaPosOneDim]; ring
    · simp +decide only [↓reduceIte, add_zero]; simp only [omegaPosOneDim]; ring
    · simp +decide only [↓reduceIte, add_zero, zero_add]; simp only [omegaPosOneDim]
      linear_combination -hδ4
    · simp +decide only [↓reduceIte, add_zero, zero_add]; simp only [omegaPosOneDim]; ring
    · simp +decide only [↓reduceIte, add_zero, zero_add]; simp only [omegaPosOneDim]
      linear_combination -(1 / 2 : ℝ) * hδ4
    · simp +decide only [↓reduceIte, add_zero, zero_add]; simp only [omegaPosOneDim]; ring
    · simp +decide only [↓reduceIte, add_zero, zero_add]; simp only [omegaPosOneDim]; ring
    · simp +decide only [↓reduceIte, add_zero, zero_add]; simp only [omegaPosOneDim]
      linear_combination -(1 / 2 : ℝ) * hδ4
    · simp +decide only [↓reduceIte, add_zero, zero_add]; simp only [omegaPosOneDim]; ring

private def omegaPosOneSignA : Fin 10 → ℤ
  | 2 => 1
  | 7 => -1
  | _ => 0

private def omegaPosOneSignB : Fin 10 → ℤ
  | 6 => 1
  | 9 => -1
  | _ => 0

private def omegaPosOneUCore (v0 v1 v2 v3 v4 v5 v6 v7 : Fin 10) : ℤ :=
  if v1 = 3 ∧ v2 = 4 ∧ v3 = 5 ∧ v5 = 5 ∧ v6 = 4 ∧ v7 = 3 then
    omegaPosOneSignA v0 * omegaPosOneSignB v4
  else 0

private def omegaPosOneU8 (v0 v1 v2 v3 v4 v5 v6 v7 : Fin 10) : ℤ :=
  omegaPosOneUCore v0 v1 v2 v3 v4 v5 v6 v7 +
  omegaPosOneUCore v2 v3 v4 v5 v6 v7 v0 v1 +
  omegaPosOneUCore v4 v5 v6 v7 v0 v1 v2 v3 +
  omegaPosOneUCore v6 v7 v0 v1 v2 v3 v4 v5

private lemma omegaPosOneU8_rot (v0 v1 v2 v3 v4 v5 v6 v7 : Fin 10) :
    omegaPosOneU8 v2 v3 v4 v5 v6 v7 v0 v1 = omegaPosOneU8 v0 v1 v2 v3 v4 v5 v6 v7 := by
  unfold omegaPosOneU8; ring

private lemma omegaPosOneU8_cap0 (a v2 v3 v4 v5 v6 : Fin 10) :
    (∑ w : Fin 10, if omegaPosOneAdj a w then omegaPosOneU8 w a v2 v3 v4 v5 v6 a else 0) = 0 := by
  rw [omegaPosOne_sum_fin10]
  fin_cases a <;>
    simp +decide only [↓reduceIte, add_zero, zero_add, omegaPosOneU8, omegaPosOneUCore,
      omegaPosOneSignA, omegaPosOneSignB, false_and, and_false, zero_mul, mul_zero, ite_self]
  all_goals split_ifs <;> ring

private lemma omegaPosOneU8_cap1 (a v3 v4 v5 v6 v7 : Fin 10) :
    (∑ w : Fin 10, if omegaPosOneAdj a w then omegaPosOneU8 a w a v3 v4 v5 v6 v7 else 0) = 0 := by
  suffices h0 : ∀ w : Fin 10, omegaPosOneU8 a w a v3 v4 v5 v6 v7 = 0 by
    simp [h0]
  intro w
  fin_cases a <;>
    simp +decide only [omegaPosOneU8, omegaPosOneUCore, omegaPosOneSignA, omegaPosOneSignB,
      false_and, and_false, ↓reduceIte, zero_mul, mul_zero, add_zero, ite_self]

/-- Explicit nonzero lowest-weight rotational eigenvector with `ω = +1` on `omegaPosOneGraph`,
defined in the lopsided basis by `omegaPosOneU8` (supported on the 16 rotations of the four
simple loops `(a, 3, 4, 5, b, 5, 4, 3)` with `a ∈ {2, 7}` and `b ∈ {6, 9}`). -/
noncomputable def omegaPosOneS {δ : ℝ} (E : PositiveEigenvector omegaPosOneGraph δ) :
    GPA4 omegaPosOneGraph := fun L ↦
  (omegaPosOneU8 (L.v 0) (L.v 1) (L.v 2) (L.v 3) (L.v 4) (L.v 5) (L.v 6) (L.v 7) : ℂ) /
    (((∏ i : Fin 8, Real.sqrt (E.dim (L.v i))) *
      Real.sqrt (E.dim (L.v 0) * E.dim (L.v 4)) : ℝ) : ℂ)

private lemma omegaPosOneS_toLopsided {δ : ℝ} (E : PositiveEigenvector omegaPosOneGraph δ)
    (L : Loop8 omegaPosOneGraph) :
    (omegaPosOneS E).toLopsided E.dim L =
      (omegaPosOneU8 (L.v 0) (L.v 1) (L.v 2) (L.v 3) (L.v 4) (L.v 5) (L.v 6) (L.v 7) : ℂ) := by
  rw [GPA4.toLopsided_eq]
  have hden_pos :
      0 < (∏ i : Fin 8, Real.sqrt (E.dim (L.v i))) *
        Real.sqrt (E.dim (L.v 0) * E.dim (L.v 4)) := by
    have h1 : 0 < ∏ i : Fin 8, Real.sqrt (E.dim (L.v i)) :=
      Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (E.pos (L.v i))
    have h2 : 0 < Real.sqrt (E.dim (L.v 0) * E.dim (L.v 4)) :=
      Real.sqrt_pos.mpr (mul_pos (E.pos (L.v 0)) (E.pos (L.v 4)))
    exact mul_pos h1 h2
  have hden_ne :
      (((∏ i : Fin 8, Real.sqrt (E.dim (L.v i))) *
        Real.sqrt (E.dim (L.v 0) * E.dim (L.v 4)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos)
  unfold omegaPosOneS
  field_simp [hden_ne]

/-- `omegaPosOneS` is a rotational eigenvector with eigenvalue `ω = +1`. -/
lemma omegaPosOneS_rot {δ : ℝ} (E : PositiveEigenvector omegaPosOneGraph δ) :
    (omegaPosOneS E).IsRotationalEigenvector E.dim 1 := by
  apply GPA4.isRotationalEigenvector_of_toLopsided E.pos
  intro L
  rw [omegaPosOneS_toLopsided, omegaPosOneS_toLopsided, one_mul]
  simp only [Loop8.rot_v]
  exact_mod_cast omegaPosOneU8_rot (L.v 0) (L.v 1) (L.v 2) (L.v 3) (L.v 4) (L.v 5) (L.v 6) (L.v 7)

private lemma omegaPosOneS_cap_add_two {δ : ℝ} (E : PositiveEigenvector omegaPosOneGraph δ)
    {i : Fin 8}
    (hi : ∀ (L : Loop8 omegaPosOneGraph) (h : L.v (i - 1) = L.v (i + 1)),
      (∑ β : omegaPosOneGraph.neighborSet (L.v (i - 1)),
        (omegaPosOneS E).toLopsided E.dim
          (L.replaceAt i β.val ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property)
            (by rw [← h]; exact ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property).symm))) =
        0) :
    ∀ (L : Loop8 omegaPosOneGraph) (h : L.v ((i + 2) - 1) = L.v ((i + 2) + 1)),
      (∑ β : omegaPosOneGraph.neighborSet (L.v ((i + 2) - 1)),
        (omegaPosOneS E).toLopsided E.dim
          (L.replaceAt (i + 2) β.val ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property)
            (by rw [← h]; exact ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property).symm))) =
        0 := by
  intro L h
  have hidx1 : (i - 1) + 2 = (i + 2) - 1 := by fin_cases i <;> decide
  have hidx2 : (i + 1) + 2 = (i + 2) + 1 := by fin_cases i <;> decide
  have hrot_eq : ∀ (β : omegaPosOneGraph.neighborSet (L.v ((i + 2) - 1))),
      (L.replaceAt (i + 2) β.val ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property)
        (by rw [← h]; exact ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property).symm)).rot =
      L.rot.replaceAt i β.val
        (by
          rw [Loop8.rot_v, hidx1]
          exact (omegaPosOneGraph.mem_neighborSet _ _).mp β.property)
        (by
          rw [Loop8.rot_v, hidx2, ← h]
          exact ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property).symm) := by
    intro β
    ext j
    rw [Loop8.rot_v]
    by_cases hj : j = i
    · subst hj
      rw [Loop8.replaceAt_v_self, Loop8.replaceAt_v_self]
    · have hj2 : j + 2 ≠ i + 2 := fun hji ↦ hj (add_right_cancel hji)
      rw [Loop8.replaceAt_v_ne _ _ _ hj2, Loop8.replaceAt_v_ne _ _ _ hj, Loop8.rot_v]
  have hrot_L : L.rot.v (i - 1) = L.rot.v (i + 1) := by
    rw [Loop8.rot_v, Loop8.rot_v, hidx1, hidx2]
    exact h
  have hrot_val : ∀ L' : Loop8 omegaPosOneGraph,
      (omegaPosOneS E).toLopsided E.dim L'.rot = (omegaPosOneS E).toLopsided E.dim L' := by
    intro L'
    rw [omegaPosOneS_toLopsided, omegaPosOneS_toLopsided]
    simp only [Loop8.rot_v]
    exact_mod_cast omegaPosOneU8_rot (L'.v 0) (L'.v 1) (L'.v 2) (L'.v 3) (L'.v 4) (L'.v 5)
      (L'.v 6) (L'.v 7)
  have hsum :
      (∑ β : omegaPosOneGraph.neighborSet (L.v ((i + 2) - 1)),
        (omegaPosOneS E).toLopsided E.dim
          (L.replaceAt (i + 2) β.val ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property)
            (by rw [← h]; exact ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property).symm))) =
      ∑ β : omegaPosOneGraph.neighborSet (L.rot.v (i - 1)),
        (omegaPosOneS E).toLopsided E.dim
          (L.rot.replaceAt i β.val ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property)
            (by rw [← hrot_L]; exact
              ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property).symm)) := by
    have hidx : L.v ((i + 2) - 1) = L.rot.v (i - 1) := by
      rw [Loop8.rot_v, hidx1]
    refine Finset.sum_bij (fun β _ ↦ ⟨β.val, by rw [← hidx]; exact β.property⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
      (fun β _ ↦ ⟨⟨β.val, by rw [hidx]; exact β.property⟩, Finset.mem_univ _, rfl⟩)
      (fun β _ ↦ by rw [← hrot_val, hrot_eq β])
  rw [hsum]
  exact hi L.rot hrot_L

/-- `omegaPosOneS` is a lowest-weight 4-box (all 8 cap maps vanish). -/
lemma omegaPosOneS_lw {δ : ℝ} (E : PositiveEigenvector omegaPosOneGraph δ) :
    (omegaPosOneS E).IsLowestWeight E.dim := by
  have hcap0 : ∀ (L : Loop8 omegaPosOneGraph) (h : L.v ((0 : Fin 8) - 1) = L.v ((0 : Fin 8) + 1)),
      ∑ β : omegaPosOneGraph.neighborSet (L.v ((0 : Fin 8) - 1)),
        (omegaPosOneS E).toLopsided E.dim
          (L.replaceAt 0 β.val ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property)
            (by rw [← h]; exact ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property).symm)) =
        0 := by
    intro L h
    have h71 : L.v 7 = L.v 1 := h
    have hstep : ∀ β : omegaPosOneGraph.neighborSet (L.v ((0 : Fin 8) - 1)),
        (omegaPosOneS E).toLopsided E.dim
          (L.replaceAt 0 β.val ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property)
            (by rw [← h]; exact ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property).symm)) =
        (omegaPosOneU8 β.val (L.v 7) (L.v 2) (L.v 3) (L.v 4) (L.v 5) (L.v 6) (L.v 7) : ℂ) := by
      intro β
      rw [omegaPosOneS_toLopsided]
      simp only [Loop8.replaceAt_v_self,
        Loop8.replaceAt_v_ne _ _ _ (show (1 : Fin 8) ≠ 0 by decide),
        Loop8.replaceAt_v_ne _ _ _ (show (2 : Fin 8) ≠ 0 by decide),
        Loop8.replaceAt_v_ne _ _ _ (show (3 : Fin 8) ≠ 0 by decide),
        Loop8.replaceAt_v_ne _ _ _ (show (4 : Fin 8) ≠ 0 by decide),
        Loop8.replaceAt_v_ne _ _ _ (show (5 : Fin 8) ≠ 0 by decide),
        Loop8.replaceAt_v_ne _ _ _ (show (6 : Fin 8) ≠ 0 by decide),
        Loop8.replaceAt_v_ne _ _ _ (show (7 : Fin 8) ≠ 0 by decide), h71]
    simp_rw [hstep]
    rw [← Int.cast_sum, sum_omegaPosOne_neighbors (L.v ((0 : Fin 8) - 1))
      (fun w ↦ omegaPosOneU8 w (L.v 7) (L.v 2) (L.v 3) (L.v 4) (L.v 5) (L.v 6) (L.v 7))]
    exact_mod_cast omegaPosOneU8_cap0 (L.v 7) (L.v 2) (L.v 3) (L.v 4) (L.v 5) (L.v 6)
  have hcap1 : ∀ (L : Loop8 omegaPosOneGraph) (h : L.v ((1 : Fin 8) - 1) = L.v ((1 : Fin 8) + 1)),
      ∑ β : omegaPosOneGraph.neighborSet (L.v ((1 : Fin 8) - 1)),
        (omegaPosOneS E).toLopsided E.dim
          (L.replaceAt 1 β.val ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property)
            (by rw [← h]; exact ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property).symm)) =
        0 := by
    intro L h
    have h02 : L.v 0 = L.v 2 := h
    have hstep : ∀ β : omegaPosOneGraph.neighborSet (L.v ((1 : Fin 8) - 1)),
        (omegaPosOneS E).toLopsided E.dim
          (L.replaceAt 1 β.val ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property)
            (by rw [← h]; exact ((omegaPosOneGraph.mem_neighborSet _ _).mp β.property).symm)) =
        (omegaPosOneU8 (L.v 0) β.val (L.v 0) (L.v 3) (L.v 4) (L.v 5) (L.v 6) (L.v 7) : ℂ) := by
      intro β
      rw [omegaPosOneS_toLopsided]
      simp only [Loop8.replaceAt_v_self,
        Loop8.replaceAt_v_ne _ _ _ (show (0 : Fin 8) ≠ 1 by decide),
        Loop8.replaceAt_v_ne _ _ _ (show (2 : Fin 8) ≠ 1 by decide),
        Loop8.replaceAt_v_ne _ _ _ (show (3 : Fin 8) ≠ 1 by decide),
        Loop8.replaceAt_v_ne _ _ _ (show (4 : Fin 8) ≠ 1 by decide),
        Loop8.replaceAt_v_ne _ _ _ (show (5 : Fin 8) ≠ 1 by decide),
        Loop8.replaceAt_v_ne _ _ _ (show (6 : Fin 8) ≠ 1 by decide),
        Loop8.replaceAt_v_ne _ _ _ (show (7 : Fin 8) ≠ 1 by decide), h02]
    simp_rw [hstep]
    rw [← Int.cast_sum, sum_omegaPosOne_neighbors (L.v ((1 : Fin 8) - 1))
      (fun w ↦ omegaPosOneU8 (L.v 0) w (L.v 0) (L.v 3) (L.v 4) (L.v 5) (L.v 6) (L.v 7))]
    exact_mod_cast omegaPosOneU8_cap1 (L.v 0) (L.v 3) (L.v 4) (L.v 5) (L.v 6) (L.v 7)
  have hcap2 := omegaPosOneS_cap_add_two E hcap0
  have hcap3 := omegaPosOneS_cap_add_two E hcap1
  have hcap4 := omegaPosOneS_cap_add_two E hcap2
  have hcap5 := omegaPosOneS_cap_add_two E hcap3
  have hcap6 := omegaPosOneS_cap_add_two E hcap4
  have hcap7 := omegaPosOneS_cap_add_two E hcap5
  apply GPA4.isLowestWeight_of_toLopsided E.pos
  intro i
  fin_cases i
  · exact hcap0
  · exact hcap1
  · exact hcap2
  · exact hcap3
  · exact hcap4
  · exact hcap5
  · exact hcap6
  · exact hcap7

private def omegaPosOneSampleV : Fin 8 → Fin 10
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 5
  | 4 => 6
  | 5 => 5
  | 6 => 4
  | 7 => 3

/-- `omegaPosOneS` is nonzero (it evaluates to `1` in the lopsided basis on
`(2, 3, 4, 5, 6, 5, 4, 3)`). -/
lemma omegaPosOneS_ne_zero {δ : ℝ} (E : PositiveEigenvector omegaPosOneGraph δ) :
    omegaPosOneS E ≠ 0 := by
  intro hzero
  let L : Loop8 omegaPosOneGraph := {
    v := omegaPosOneSampleV
    adj := fun i ↦ by revert i; decide
  }
  have h1 : (omegaPosOneS E).toLopsided E.dim L = 1 := by
    rw [omegaPosOneS_toLopsided]
    norm_cast
  have h0 : (omegaPosOneS E).toLopsided E.dim L = 0 := by
    rw [GPA4.toLopsided_eq, hzero]
    simp
  rw [h0] at h1
  exact zero_ne_one h1

/-- **Unconditional non-vacuity witness** for the `ω = +1` dimension ratio
`r = ([5] + 1) / ([5] - 1)` of Lemma 1.2 (`lemma2_omega_pos_one`) and the linear `ω = +1`
lowest-weight rotational-eigenvector hypotheses of Section 3.

On the 10-vertex tree `omegaPosOneGraph` (`0-1-2-3`, `3-P-P'-{L₁, L₂}`, `3-Q-Q'`) at index
`δ^2 = 3 + √2`, this theorem exhibits `q > 1`, a positive `(q + q⁻¹)`-eigenvector `E` with
`dim 0 = 1`, `∀ v, 1 ≤ dim v`, and `dim P = (([5] + 1) / ([5] - 1)) * dim Q`, together with a
nonzero lowest-weight rotational eigenvector `S` with eigenvalue `ω = +1`. -/
theorem omega_pos_one_nonvacuous :
    ∃ (q : ℝ) (E : PositiveEigenvector omegaPosOneGraph (q + q⁻¹))
      (S : GPA4 omegaPosOneGraph),
      1 < q ∧ (q + q⁻¹) ^ 2 = 3 + Real.sqrt 2 ∧
      E.dim omegaPosOneBeginsLikeGamma.v0 = 1 ∧
      (∀ v, 1 ≤ E.dim v) ∧
      E.dim omegaPosOneBeginsLikeGamma.vP =
        ((qFive q + 1) / (qFive q - 1)) * E.dim omegaPosOneBeginsLikeGamma.vQ ∧
      S.IsRotationalEigenvector E.dim 1 ∧
      S.IsLowestWeight E.dim ∧
      S ≠ 0 := by
  let δ : ℝ := Real.sqrt (3 + Real.sqrt 2)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hδ2 : δ ^ 2 = 3 + Real.sqrt 2 := Real.sq_sqrt (by linarith)
  have hδpos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hδgt2 : 2 < δ := by nlinarith
  rcases (existsUnique_q_gt_one hδgt2).exists with ⟨q, hq_gt1, hq_eq⟩
  have hq0 : q ≠ 0 := by linarith
  have ht : (q + q⁻¹) ^ 2 = 3 + Real.sqrt 2 := by rw [hq_eq]; exact hδ2
  let E : PositiveEigenvector omegaPosOneGraph (q + q⁻¹) :=
    omegaPosOneEigen (by rw [hq_eq]; exact hδpos) ht
  have hx : q ^ 2 + q ^ (-2 : ℤ) = (q + q⁻¹) ^ 2 - 2 := by
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
    field_simp [hq0]; ring
  have hx4 : q ^ 4 + q ^ (-4 : ℤ) = ((q + q⁻¹) ^ 2 - 2) ^ 2 - 2 := by
    rw [← hx]
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (4 : ℤ) = (4 : ℕ) from rfl,
      zpow_natCast]
    field_simp [hq0]; ring
  have hxsq : ((q + q⁻¹) ^ 2 - 2) ^ 2 = 2 * ((q + q⁻¹) ^ 2 - 2) + 1 := by
    rw [ht]; nlinarith [hsq2]
  have hq5 : qFive q = 3 * ((q + q⁻¹) ^ 2 - 2) := by
    unfold qFive
    linarith [hx, hx4, hxsq]
  have hq5_ne : qFive q - 1 ≠ 0 := by
    rw [hq5, ht]; linarith
  have hr : E.dim omegaPosOneBeginsLikeGamma.vP =
      ((qFive q + 1) / (qFive q - 1)) * E.dim omegaPosOneBeginsLikeGamma.vQ := by
    simp only [E, omegaPosOneEigen, omegaPosOneBeginsLikeGamma, omegaPosOneDim, hq5]
    have hden : 3 * ((q + q⁻¹) ^ 2 - 2) - 1 ≠ 0 := by rw [← hq5]; exact hq5_ne
    rw [div_mul_div_comm, mul_comm (3 * ((q + q⁻¹) ^ 2 - 2) + 1), mul_div_mul_left _ _ hden]
  exact ⟨q, E, omegaPosOneS E, hq_gt1, ht, rfl,
    omegaPosOneDim_ge_one (by rw [hq_eq]; exact hδpos) ht,
    hr, omegaPosOneS_rot E, omegaPosOneS_lw E, omegaPosOneS_ne_zero E⟩

/-- Direct instantiation confirming that `omega_pos_one_nonvacuous` discharges every hypothesis of
`lemma2_omega_pos_one`. -/
example : True := by
  rcases omega_pos_one_nonvacuous with ⟨q, E, _, hq, _, hdim0, _, hr, _, _, _⟩
  have _ := lemma2_omega_pos_one omegaPosOneBeginsLikeGamma hq E hdim0 hr
  trivial

end OmegaPosOneWitness

end Papers.arxiv_1302_5148
