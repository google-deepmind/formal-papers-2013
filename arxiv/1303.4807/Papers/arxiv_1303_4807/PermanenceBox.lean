/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmadjan Muhammadhaji, Zhidong Teng,
   Mehbuba Rehim, "Global attractivity of almost periodic solutions for competitive
   Lotka-Volterra diffusion system", arXiv:1303.4807v1, https://arxiv.org/abs/1303.4807v1. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1303_4807.System
public import Papers.arxiv_1303_4807.Permanence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Forward Existence and Attracting Invariant Box (Lemma 2.2)

Establishes global forward existence and uniqueness on `[t₀, ∞)` for solutions of the
two-species two-patch competitive Lotka-Volterra diffusion system starting in `ℝ^4_{+0}` or
`(0, ∞)^4`, defines the repaired permanence parameter condition `IsPermanenceParams`, and
proves the existence of a positively invariant, globally attracting compact positive box
`Ω ⊆ (0, ∞)^4` (repaired Lemma 2.2).

## Main declarations

* **Global forward solutions**: `CompetitivePatchParams.eqOn_Ici_of_isSolutionOn`,
  `CompetitivePatchParams.existsUnique_globalForwardSolution`,
  `CompetitivePatchParams.existsUnique_globalForwardSolution_posOrthant`.
* **Permanence & attracting invariant box (Lemma 2.2)**:
  `CompetitivePatchParams.IsPermanenceParams`,
  `CompetitivePatchParams.permanenceBox`,
  `CompetitivePatchParams.permanenceBox_bounds`,
  `CompetitivePatchParams.permanenceBox_isPositivelyInvariantOn`,
  `CompetitivePatchParams.permanenceBox_isAttractingSet`,
  `CompetitivePatchParams.exists_attracting_invariant_positiveBox`.

## Source correspondence

* Source file in `arXiv:1303.4807v1`:
  - Lemma 2.2 (Section 2, lines 152–159): `CompetitivePatchParams.IsPermanenceParams`,
    `CompetitivePatchParams.permanenceBox`,
    `CompetitivePatchParams.permanenceBox_isPositivelyInvariantOn`,
    `CompetitivePatchParams.permanenceBox_isAttractingSet`, and
    `CompetitivePatchParams.exists_attracting_invariant_positiveBox`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_1303_4807

/-! ### 1. Global Forward Existence and Uniqueness -/

section GlobalForward

private abbrev totalPop (z : State) : ℝ := z 0 + z 1 + z 2 + z 3

private theorem abs_le_totalPop {z : State} (hz : z ∈ nonnegOrthant) (i : Fin 4) :
    |z i| ≤ totalPop z := by
  rw [abs_of_nonneg (hz i)]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [hz 0, hz 1, hz 2, hz 3]

private noncomputable def maxGrowthRate (P : CompetitivePatchParams) : ℝ :=
  max (max (supNonneg P.r₁) (supNonneg P.r₂)) (max (supNonneg P.s₁) (supNonneg P.s₂))

private theorem maxGrowthRate_nonneg {P : CompetitivePatchParams} (hH1 : P.H1) :
    0 ≤ maxGrowthRate P :=
  (supNonneg_nonneg_of_isAlmostPeriodic hH1.2.1 (fun s _ ↦ hH1.1 s)).trans
    ((le_max_left _ _).trans (le_max_left _ _))

private theorem totalPop_patchField_le {P : CompetitivePatchParams} (hH1 : P.H1)
    (t : ℝ) {z : State} (hz : z ∈ nonnegOrthant) :
    totalPop (patchField P t z) ≤ maxGrowthRate P * totalPop z := by
  rcases hH1 with ⟨_, hr₁_ap, _, hr₂_ap, _, hs₁_ap, _, hs₂_ap,
    ha₁₁_nn, _, ha₁₂_nn, _, ha₂₁_nn, _, ha₂₂_nn, _,
    hb₁₁_nn, _, hb₁₂_nn, _, hb₂₁_nn, _, hb₂₂_nn, _, _, _, _, _⟩
  let rM := maxGrowthRate P
  have hr₁_le : P.r₁ t ≤ rM :=
    (le_supNonneg_all hr₁_ap t).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hr₂_le : P.r₂ t ≤ rM :=
    (le_supNonneg_all hr₂_ap t).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hs₁_le : P.s₁ t ≤ rM :=
    (le_supNonneg_all hs₁_ap t).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hs₂_le : P.s₂ t ≤ rM :=
    (le_supNonneg_all hs₂_ap t).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hid : totalPop (patchField P t z) =
      z 0 * P.r₁ t + z 1 * P.r₂ t + z 2 * P.s₁ t + z 3 * P.s₂ t
      - P.a₁₁ t * (z 0 * z 0) - P.a₁₂ t * (z 0 * z 1)
      - P.a₂₁ t * (z 1 * z 0) - P.a₂₂ t * (z 1 * z 1)
      - P.b₁₁ t * (z 2 * z 2) - P.b₁₂ t * (z 2 * z 3)
      - P.b₂₁ t * (z 3 * z 2) - P.b₂₂ t * (z 3 * z 3) := by
    simp only [totalPop, patchField_zero, patchField_one, patchField_two, patchField_three]; ring
  rw [hid]
  have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2; have hz3 := hz 3
  have ha11 := ha₁₁_nn t; have ha12 := ha₁₂_nn t; have ha21 := ha₂₁_nn t; have ha22 := ha₂₂_nn t
  have hb11 := hb₁₁_nn t; have hb12 := hb₁₂_nn t; have hb21 := hb₂₁_nn t; have hb22 := hb₂₂_nn t
  have hg0 := mul_le_mul_of_nonneg_left hr₁_le hz0; have hg1 := mul_le_mul_of_nonneg_left hr₂_le hz1
  have hg2 := mul_le_mul_of_nonneg_left hs₁_le hz2; have hg3 := mul_le_mul_of_nonneg_left hs₂_le hz3
  have hq0 := mul_nonneg ha11 (mul_nonneg hz0 hz0); have hq1 := mul_nonneg ha12 (mul_nonneg hz0 hz1)
  have hq2 := mul_nonneg ha21 (mul_nonneg hz1 hz0); have hq3 := mul_nonneg ha22 (mul_nonneg hz1 hz1)
  have hq4 := mul_nonneg hb11 (mul_nonneg hz2 hz2); have hq5 := mul_nonneg hb12 (mul_nonneg hz2 hz3)
  have hq6 := mul_nonneg hb21 (mul_nonneg hz3 hz2); have hq7 := mul_nonneg hb22 (mul_nonneg hz3 hz3)
  dsimp [rM] at hg0 hg1 hg2 hg3 ⊢; linarith

private theorem exists_solution_Icc {P : CompetitivePatchParams} (hH1 : P.H1)
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {z₀ : State} (hz₀ : z₀ ∈ nonnegOrthant) :
    ∃ w : ℝ → State,
      w t₀ = z₀ ∧ IsSolutionOn P (Set.Icc t₀ T) w ∧ ∀ t ∈ Set.Icc t₀ T, w t ∈ nonnegOrthant := by
  let rM := maxGrowthRate P
  have hrM_nn : 0 ≤ rM := maxGrowthRate_nonneg hH1
  let R : ℝ := (totalPop z₀ + 1) * Real.exp (rM * (T - t₀)) + 1
  have hS₀_nn : 0 ≤ totalPop z₀ := (abs_nonneg (z₀ 0)).trans (abs_le_totalPop hz₀ 0)
  have hexp_ge : 1 ≤ Real.exp (rM * (T - t₀)) :=
    Real.one_le_exp (mul_nonneg hrM_nn (sub_nonneg.mpr ht₀T))
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hSR_lt : totalPop z₀ * Real.exp (rM * (T - t₀)) < R := by
    dsimp [R]; nlinarith [Real.exp_pos (rM * (T - t₀))]
  obtain ⟨K, hK⟩ := P.exists_lipschitz_truncatedPatchField hH1 hR_pos.le
  have hcont_F :
      ContinuousOn (Function.uncurry (truncatedPatchField P R)) (Set.Icc t₀ T ×ˢ Set.univ) :=
    (P.continuous_uncurry_truncatedPatchField hH1 R).continuousOn
  have ht₀_mem : t₀ ∈ Set.Icc t₀ T := ⟨le_rfl, ht₀T⟩
  let w : ℝ → State := ODE.nonautFlow (truncatedPatchField P R) t₀ T t₀ z₀
  have hw_init : w t₀ = z₀ := ODE.nonautFlow_init (truncatedPatchField P R) ht₀_mem z₀
  have hw_cont : ContinuousOn w (Set.Icc t₀ T) :=
    ODE.continuousOn_nonautFlow ht₀_mem hcont_F (fun t _ u v ↦ hK t u v) z₀
  have hw_bdd : ∀ t ∈ Set.Icc t₀ T, ∀ j, |w t j| ≤ R := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ht₁, j₀, hj₀⟩ := hnot
    let S : Set ℝ := {t ∈ Set.Icc t₀ T | ∃ j : Fin 4, R ≤ |w t j|}
    have hS_bdd : BddBelow S := ⟨t₀, fun _ ht ↦ ht.1.1⟩
    have hS_closed : IsClosed S := by
      have heq : S = ⋃ j : Fin 4, {t ∈ Set.Icc t₀ T | R ≤ |w t j|} := by
        ext t
        simp only [S, mem_ofPred_eq, mem_iUnion]
        exact ⟨fun ⟨h1, j, h2⟩ ↦ ⟨j, h1, h2⟩, fun ⟨j, h1, h2⟩ ↦ ⟨h1, j, h2⟩⟩
      rw [heq]; refine isClosed_iUnion_of_finite fun j ↦ ?_
      exact ContinuousOn.preimage_isClosed_of_isClosed
        (continuous_abs.comp_continuousOn ((continuous_apply j).comp_continuousOn hw_cont))
        isClosed_Icc isClosed_Ici
    let tStar : ℝ := sInf S
    have htStar_mem : tStar ∈ S := hS_closed.csInf_mem ⟨t₁, ht₁, j₀, hj₀.le⟩ hS_bdd
    obtain ⟨⟨ht₀_le, htStar_le_T⟩, jStar, hjStar_ge⟩ := htStar_mem
    have ht₀_lt : t₀ < tStar := lt_of_le_of_ne ht₀_le (fun h ↦ by
      rw [← h, hw_init] at hjStar_ge
      have := abs_le_totalPop hz₀ jStar
      have := le_mul_of_one_le_right hS₀_nn hexp_ge; linarith)
    have hlt_before : ∀ t ∈ Set.Ico t₀ tStar, ∀ j, |w t j| ≤ R := fun t ht j ↦ by
      by_contra hgt; push Not at hgt
      exact not_lt_of_ge (csInf_le hS_bdd
        ⟨⟨ht.1, ht.2.le.trans htStar_le_T⟩, j, hgt.le⟩) ht.2
    have hle_on : ∀ t ∈ Set.Icc t₀ tStar, ∀ j, |w t j| ≤ R := fun t ht j ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hcont_j :=
          (continuous_abs.comp_continuousOn ((continuous_apply j).comp_continuousOn hw_cont))
            tStar ⟨ht₀_le, htStar_le_T⟩
        refine le_of_tendsto (hcont_j.tendsto.mono_left (nhdsWithin_le_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀_lt) fun s hs ↦
            ⟨hs.1.le, hs.2.le.trans htStar_le_T⟩))) ?_
        filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with s hs using hlt_before s ⟨hs.1.le, hs.2⟩ j
      · exact hlt_before t ⟨ht.1, hlt⟩ j
    have hw_sol_sub : IsSolutionOn P (Set.Icc t₀ tStar) w := fun t ht ↦ by
      have hd := ODE.hasDerivWithinAt_nonautFlow ht₀_mem hcont_F (fun τ _ u v ↦ hK τ u v) z₀
        ⟨ht.1, ht.2.trans htStar_le_T⟩
      rw [truncatedPatchField_eq_patchField (hle_on t ht) t] at hd
      exact hd.mono (Set.Icc_subset_Icc_right htStar_le_T)
    have hw_nonneg : ∀ t ∈ Set.Icc t₀ tStar, w t ∈ nonnegOrthant :=
      P.nonnegOrthant_invariant_Icc hH1 (hw_init ▸ hz₀) hw_sol_sub
    let g : ℝ → ℝ := fun t ↦ Real.exp (-rM * (t - t₀)) * totalPop (w t)
    have hc : ∀ i : Fin 4, ContinuousOn (fun t ↦ w t i) (Set.Icc t₀ tStar) := fun i ↦
      (continuous_apply i).comp_continuousOn (hw_cont.mono (Set.Icc_subset_Icc_right htStar_le_T))
    have hg_cont : ContinuousOn g (Set.Icc t₀ tStar) := by
      dsimp [g, totalPop]
      exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
        ((((hc 0).add (hc 1)).add (hc 2)).add (hc 3))
    have hg_deriv : ∀ t ∈ interior (Set.Icc t₀ tStar),
        HasDerivWithinAt g (Real.exp (-rM * (t - t₀)) * (-rM) * totalPop (w t) +
          Real.exp (-rM * (t - t₀)) * totalPop (patchField P t (w t)))
          (interior (Set.Icc t₀ tStar)) t := by
      intro t ht; rw [interior_Icc] at ht
      have hcd : ∀ i : Fin 4, HasDerivAt (fun s ↦ w s i) (patchField P t (w t) i) t := fun i ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
          t ((hw_sol_sub t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      have hexpd :
          HasDerivAt (fun s ↦ Real.exp (-rM * (s - t₀))) (Real.exp (-rM * (t - t₀)) * (-rM)) t := by
        simpa using ((hasDerivAt_id t).sub_const t₀ |>.const_mul (-rM)).exp
      convert (hexpd.mul ((((hcd 0).add (hcd 1)).add (hcd 2)).add (hcd 3))).hasDerivWithinAt
        using 1
    have hg_anti : AntitoneOn g (Set.Icc t₀ tStar) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ tStar) hg_cont hg_deriv fun t ht ↦ by
        have hbound := totalPop_patchField_le hH1 t (hw_nonneg t (interior_subset ht))
        have hexp_pos : 0 < Real.exp (-rM * (t - t₀)) := Real.exp_pos _; nlinarith
    have hle_g : g tStar ≤ g t₀ := hg_anti ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le
    simp only [g, sub_self, mul_zero, Real.exp_zero, one_mul, hw_init] at hle_g
    have htot_star : totalPop (w tStar) ≤ totalPop z₀ * Real.exp (rM * (tStar - t₀)) := by
      have hmul := mul_le_mul_of_nonneg_left hle_g (Real.exp_pos (rM * (tStar - t₀))).le
      have hexp_cancel : Real.exp (rM * (tStar - t₀)) *
          (Real.exp (-rM * (tStar - t₀)) * totalPop (w tStar)) = totalPop (w tStar) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      linarith
    have hexp_mono : totalPop z₀ * Real.exp (rM * (tStar - t₀)) ≤
        totalPop z₀ * Real.exp (rM * (T - t₀)) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hrM_nn)) hS₀_nn
    have hstar_lt_R : |w tStar jStar| < R :=
      (abs_le_totalPop (hw_nonneg tStar ⟨ht₀_le, le_rfl⟩) jStar).trans_lt
        (htot_star.trans_lt (hexp_mono.trans_lt hSR_lt))
    linarith
  have hw_sol : IsSolutionOn P (Set.Icc t₀ T) w := fun t ht ↦ by
    have hd := ODE.hasDerivWithinAt_nonautFlow ht₀_mem hcont_F (fun τ _ u v ↦ hK τ u v) z₀ ht
    rwa [truncatedPatchField_eq_patchField (hw_bdd t ht) t] at hd
  exact ⟨w, hw_init, hw_sol, P.nonnegOrthant_invariant_Icc hH1 (hw_init ▸ hz₀) hw_sol⟩

private theorem eqOn_Icc_of_isSolutionOn {P : CompetitivePatchParams} (hH1 : P.H1)
    {t₀ T : ℝ} (hT : t₀ ≤ T) {z₁ z₂ : ℝ → State} (hinit : z₁ t₀ = z₂ t₀)
    (hz₁ : IsSolutionOn P (Set.Icc t₀ T) z₁) (hz₂ : IsSolutionOn P (Set.Icc t₀ T) z₂) :
    EqOn z₁ z₂ (Set.Icc t₀ T) := by
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image_of_continuousOn
    fun s hs ↦ (hz₁ s hs).continuousWithinAt).isBounded.subset_closedBall 0
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn
    fun s hs ↦ (hz₂ s hs).continuousWithinAt).isBounded.subset_closedBall 0
  let R : ℝ := max (max M₁ M₂) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb₁ : ∀ s ∈ Set.Icc t₀ T, ∀ i, |z₁ s i| ≤ R := fun s hs i ↦ by
    have hm := hM₁ ⟨s, hs, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact ((norm_le_pi_norm (z₁ s) i).trans hm).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hb₂ : ∀ s ∈ Set.Icc t₀ T, ∀ i, |z₂ s i| ≤ R := fun s hs i ↦ by
    have hm := hM₂ ⟨s, hs, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact ((norm_le_pi_norm (z₂ s) i).trans hm).trans ((le_max_right _ _).trans (le_max_left _ _))
  intro s hs
  rw [P.eq_nonautFlow_of_isSolutionOn hH1 hR_pos.le ⟨le_rfl, hT⟩ hz₁ hb₁ hs,
    P.eq_nonautFlow_of_isSolutionOn hH1 hR_pos.le ⟨le_rfl, hT⟩ hz₂ hb₂ hs, hinit]

/-- **Forward uniqueness on `[t₀, ∞)`**: under `(H_1)`, any two solutions on `[t₀, ∞)` with the
same value at `t₀` agree for all `t ≥ t₀`. -/
theorem CompetitivePatchParams.eqOn_Ici_of_isSolutionOn
    {P : CompetitivePatchParams} (hH1 : P.H1) {t₀ : ℝ} {z₁ z₂ : ℝ → State}
    (hinit : z₁ t₀ = z₂ t₀) (hz₁ : IsSolutionOn P (Set.Ici t₀) z₁)
    (hz₂ : IsSolutionOn P (Set.Ici t₀) z₂) :
    EqOn z₁ z₂ (Set.Ici t₀) := fun _ hT ↦
  eqOn_Icc_of_isSolutionOn hH1 hT hinit
    (fun s hs ↦ (hz₁ s hs.1).mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ (hz₂ s hs.1).mono Set.Icc_subset_Ici_self) ⟨hT, le_rfl⟩

/-- **Global forward existence and uniqueness on `[t₀, ∞)`**: under `(H_1)`, for every initial
time `t₀ : ℝ` and initial state `z₀ ∈ nonnegOrthant`, there exists a forward solution
`z : ℝ → State` on `[t₀, ∞)` with `z t₀ = z₀` remaining in `nonnegOrthant`, and any forward
solution on `[t₀, ∞)` starting at `z₀` coincides with `z` on `[t₀, ∞)`. -/
theorem CompetitivePatchParams.existsUnique_globalForwardSolution
    {P : CompetitivePatchParams} (hH1 : P.H1) (t₀ : ℝ) {z₀ : State}
    (hz₀ : z₀ ∈ nonnegOrthant) :
    ∃ z : ℝ → State,
      (z t₀ = z₀ ∧ IsSolutionOn P (Set.Ici t₀) z ∧ ∀ t ≥ t₀, z t ∈ nonnegOrthant) ∧
      ∀ z' : ℝ → State, z' t₀ = z₀ → IsSolutionOn P (Set.Ici t₀) z' →
        ∀ t ≥ t₀, z' t = z t := by
  have hex : ∀ n : ℕ, ∃ w : ℝ → State,
      w t₀ = z₀ ∧ IsSolutionOn P (Set.Icc t₀ (t₀ + ((n + 1 : ℕ) : ℝ))) w ∧
      ∀ t ∈ Set.Icc t₀ (t₀ + ((n + 1 : ℕ) : ℝ)), w t ∈ nonnegOrthant :=
    fun n ↦ exists_solution_Icc hH1 (by linarith [show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity]) hz₀
  choose w hw_init hw_sol hw_nonneg using hex
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (w m) (w n) (Set.Icc t₀ (t₀ + ((m + 1 : ℕ) : ℝ))) := by
    intro m n hmn
    have hmn_le : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.add_le_add_right hmn 1)
    have hsub : Set.Icc t₀ (t₀ + ((m + 1 : ℕ) : ℝ)) ⊆ Set.Icc t₀ (t₀ + ((n + 1 : ℕ) : ℝ)) :=
      Set.Icc_subset_Icc_right (by linarith)
    exact eqOn_Icc_of_isSolutionOn hH1 (by linarith [show (0 : ℝ) ≤ (m + 1 : ℕ) by positivity])
      ((hw_init m).trans (hw_init n).symm) (hw_sol m) (fun τ hτ ↦ (hw_sol n τ (hsub hτ)).mono hsub)
  let z : ℝ → State := fun t ↦ w (Nat.floor (t - t₀)) t
  have hz_init : z t₀ = z₀ := by dsimp [z]; rw [sub_self, Nat.floor_zero]; exact hw_init 0
  have hfl_lt : ∀ t : ℝ, t < t₀ + ((Nat.floor (t - t₀) + 1 : ℕ) : ℝ) := fun t ↦ by
    push_cast; linarith [Nat.lt_floor_add_one (t - t₀)]
  have hz_eq_wn : ∀ {n : ℕ} {s : ℝ}, s ∈ Set.Ico t₀ (t₀ + ((n + 1 : ℕ) : ℝ)) → z s = w n s := by
    intro n s hs; let m := Nat.floor (s - t₀)
    have hmn : m ≤ n := by
      rw [← Nat.lt_succ_iff, ← @Nat.cast_lt ℝ]
      have hm_le : (m : ℝ) ≤ s - t₀ := Nat.floor_le (sub_nonneg.mpr hs.1)
      push_cast at hs ⊢; linarith [hs.2]
    exact hagree m n hmn ⟨hs.1, by linarith [hfl_lt s]⟩
  have hz_sol : IsSolutionOn P (Set.Ici t₀) z := by
    intro t ht; let n := Nat.floor (t - t₀); let Tn : ℝ := t₀ + ((n + 1 : ℕ) : ℝ)
    have ht_lt : t < Tn := hfl_lt t
    have hnhds : Set.Ico t₀ Tn ∈ 𝓝[Set.Ici t₀] t := Filter.mem_of_superset
      (inter_mem_nhdsWithin (Set.Ici t₀) (Ioo_mem_nhds (sub_one_lt t) ht_lt))
      (fun _ hs ↦ ⟨hs.1, hs.2.2⟩)
    exact ((hw_sol n t ⟨ht, ht_lt.le⟩).mono Set.Ico_subset_Icc_self |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hs ↦ hz_eq_wn hs)
      (hz_eq_wn ⟨ht, ht_lt⟩)).mono_of_mem_nhdsWithin hnhds
  have hz_nonneg : ∀ t ≥ t₀, z t ∈ nonnegOrthant := fun t ht ↦ by
    rw [hz_eq_wn ⟨ht, hfl_lt t⟩]; exact hw_nonneg _ t ⟨ht, (hfl_lt t).le⟩
  exact ⟨z, ⟨hz_init, hz_sol, hz_nonneg⟩, fun z' hz'_init hz'_sol t ht ↦
    P.eqOn_Ici_of_isSolutionOn hH1 (hz'_init.trans hz_init.symm) hz'_sol hz_sol ht⟩

/-- **Global forward existence and uniqueness in `(0, ∞)^4`**: under `(H_1)`, for every `t₀ : ℝ`
and `z₀ ∈ posOrthant`, the unique forward solution on `[t₀, ∞)` starting at `z₀` remains in
`posOrthant` for all `t ≥ t₀`. -/
theorem CompetitivePatchParams.existsUnique_globalForwardSolution_posOrthant
    {P : CompetitivePatchParams} (hH1 : P.H1) (t₀ : ℝ) {z₀ : State}
    (hz₀ : z₀ ∈ posOrthant) :
    ∃ z : ℝ → State,
      (z t₀ = z₀ ∧ IsSolutionOn P (Set.Ici t₀) z ∧ ∀ t ≥ t₀, z t ∈ posOrthant) ∧
      ∀ z' : ℝ → State, z' t₀ = z₀ → IsSolutionOn P (Set.Ici t₀) z' →
        ∀ t ≥ t₀, z' t = z t := by
  obtain ⟨z, ⟨hz_init, hz_sol, _⟩, huniq⟩ :=
    P.existsUnique_globalForwardSolution hH1 t₀ (posOrthant_subset_nonnegOrthant hz₀)
  exact ⟨z, ⟨hz_init, hz_sol, P.posOrthant_invariant hH1 (hz_init ▸ hz₀) hz_sol⟩, huniq⟩

end GlobalForward

/-! ### 2. Repaired Permanence Condition and Attracting Invariant Box (Lemma 2.2) -/

section PermanenceBox

/-- Repaired permanence parameter condition for Lemma 2.2: intraspecific competition coefficients
have strictly positive infima on `[0, ∞)` and each species's minimal intrinsic growth rate exceeds
interpatch diffusion plus maximal interspecific competition at the competitor's single-species
carrying-capacity upper bound. -/
noncomputable def CompetitivePatchParams.IsPermanenceParams
    (P : CompetitivePatchParams) : Prop :=
  0 < infNonneg P.a₁₁ ∧ 0 < infNonneg P.a₂₂ ∧ 0 < infNonneg P.b₁₁ ∧ 0 < infNonneg P.b₂₂ ∧
  supNonneg P.D₁ +
      supNonneg P.a₁₂ * max (supNonneg P.r₂ / infNonneg P.a₂₂) (supNonneg P.s₂ / infNonneg P.b₂₂) <
    infNonneg P.r₁ ∧
  supNonneg P.D₁ +
      supNonneg P.b₁₂ * max (supNonneg P.r₂ / infNonneg P.a₂₂) (supNonneg P.s₂ / infNonneg P.b₂₂) <
    infNonneg P.s₁ ∧
  supNonneg P.D₂ +
      supNonneg P.a₂₁ * max (supNonneg P.r₁ / infNonneg P.a₁₁) (supNonneg P.s₁ / infNonneg P.b₁₁) <
    infNonneg P.r₂ ∧
  supNonneg P.D₂ +
      supNonneg P.b₂₁ * max (supNonneg P.r₁ / infNonneg P.a₁₁) (supNonneg P.s₁ / infNonneg P.b₁₁) <
    infNonneg P.s₂

/-- Unfolding equivalence for `CompetitivePatchParams.IsPermanenceParams`. -/
theorem CompetitivePatchParams.IsPermanenceParams_iff
    (P : CompetitivePatchParams) :
    P.IsPermanenceParams ↔
      0 < infNonneg P.a₁₁ ∧ 0 < infNonneg P.a₂₂ ∧ 0 < infNonneg P.b₁₁ ∧ 0 < infNonneg P.b₂₂ ∧
      supNonneg P.D₁ +
          supNonneg P.a₁₂ *
            max (supNonneg P.r₂ / infNonneg P.a₂₂) (supNonneg P.s₂ / infNonneg P.b₂₂) <
        infNonneg P.r₁ ∧
      supNonneg P.D₁ +
          supNonneg P.b₁₂ *
            max (supNonneg P.r₂ / infNonneg P.a₂₂) (supNonneg P.s₂ / infNonneg P.b₂₂) <
        infNonneg P.s₁ ∧
      supNonneg P.D₂ +
          supNonneg P.a₂₁ *
            max (supNonneg P.r₁ / infNonneg P.a₁₁) (supNonneg P.s₁ / infNonneg P.b₁₁) <
        infNonneg P.r₂ ∧
      supNonneg P.D₂ +
          supNonneg P.b₂₁ *
            max (supNonneg P.r₁ / infNonneg P.a₁₁) (supNonneg P.s₁ / infNonneg P.b₁₁) <
        infNonneg P.s₂ :=
  Iff.rfl

private theorem upper_pair_antitone_branch {u v u' : ℝ → ℝ} {tStar t₁ x q M c c' Mxy : ℝ}
    (hc : 0 < c) (hc' : c' = c / 2) (hx : tStar ≤ x) (hx_lt_q : x < q) (hq_le : q ≤ t₁)
    (hU_cont : ContinuousOn (fun t ↦ u t + c' * (t - tStar)) (Set.Icc tStar t₁))
    (hV_cont : ContinuousOn (fun t ↦ v t + c' * (t - tStar)) (Set.Icc tStar t₁))
    (hU_deriv : ∀ t ∈ Set.Ioc tStar t₁, HasDerivAt (fun s ↦ u s + c' * (s - tStar)) (u' t + c') t)
    (hu_dec : ∀ t ∈ Set.Ioc tStar t₁, M ≤ u t → v t ≤ u t → u' t ≤ -c)
    (habove : ∀ t ∈ Set.Ioc tStar t₁, M < max (u t) (v t))
    (hlt_before : ∀ s ∈ Set.Ico x q,
      max (u s + c' * (s - tStar)) (v s + c' * (s - tStar)) < Mxy)
    (hVU : v q + c' * (q - tStar) ≤ u q + c' * (q - tStar))
    (hUq_eq : u q + c' * (q - tStar) = Mxy) : False := by
  let U : ℝ → ℝ := fun t ↦ u t + c' * (t - tStar); let V : ℝ → ℝ := fun t ↦ v t + c' * (t - tStar)
  have hq_Ioc : q ∈ Set.Ioc tStar t₁ := ⟨hx.trans_lt hx_lt_q, hq_le⟩
  rcases lt_or_eq_of_le hVU with hlt_VU | heq_VU
  · have hnhds : ∀ᶠ s in 𝓝[<] q, V s - U s < 0 :=
      (((hV_cont.sub hU_cont) q (Set.Ioc_subset_Icc_self hq_Ioc)).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hx_lt_q) fun _ hs ↦
          ⟨hx.trans hs.1.le, hs.2.le.trans hq_le⟩))) (Iio_mem_nhds (sub_neg.mpr hlt_VU))
    obtain ⟨s, hs_lt, hs_Ioo⟩ := (nhdsLT_basis q).eventually_iff.mp hnhds
    let r := max ((x + q) / 2) s
    have hr_gt_x : x < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr_lt_q : r < q := max_lt (by linarith) hs_lt
    have hU_anti : AntitoneOn U (Set.Icc r q) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r q)
        (hU_cont.mono (Set.Icc_subset_Icc (hx.trans hr_gt_x.le) hq_le))
        (fun τ hτ ↦ by
          rw [interior_Icc] at hτ
          exact (hU_deriv τ
            ⟨hx.trans_lt (hr_gt_x.trans hτ.1), hτ.2.le.trans hq_le⟩).hasDerivWithinAt)
        (fun τ hτ ↦ ?_)
      rw [interior_Icc] at hτ
      have hτ_Ioc : τ ∈ Set.Ioc tStar t₁ := ⟨hx.trans_lt (hr_gt_x.trans hτ.1), hτ.2.le.trans hq_le⟩
      have hVτ_lt : V τ < U τ := sub_neg.mp (hs_Ioo ⟨(le_max_right _ _).trans_lt hτ.1, hτ.2⟩)
      have hvτ_le : v τ ≤ u τ := by dsimp [U, V] at hVτ_lt; linarith
      have huτ_ge : M ≤ u τ := by have := (habove τ hτ_Ioc).le; rwa [max_eq_left hvτ_le] at this
      have := hu_dec τ hτ_Ioc huτ_ge hvτ_le; linarith
    have hUq_le : U q ≤ U r := hU_anti ⟨le_rfl, hr_lt_q.le⟩ ⟨hr_lt_q.le, le_rfl⟩ hr_lt_q.le
    have hUr_lt : U r < Mxy := (le_max_left _ _).trans_lt (hlt_before r ⟨hr_gt_x.le, hr_lt_q⟩)
    change U q = Mxy at hUq_eq; linarith
  · have hvq_eq : v q = u q := by linarith
    have huq_ge : M ≤ u q := by have := (habove q hq_Ioc).le; rwa [hvq_eq, max_self] at this
    have hUq_neg : u' q + c' < 0 := by have := hu_dec q hq_Ioc huq_ge hvq_eq.le; linarith
    obtain ⟨s, hs_lt, hs_Ioo⟩ := (nhdsLT_basis q).eventually_iff.mp
      ((hasDerivAt_iff_tendsto_slope_left_right.mp (hU_deriv q hq_Ioc)).1 (Iio_mem_nhds hUq_neg))
    let r := (max ((x + q) / 2) s + q) / 2
    have hmax_lt : max ((x + q) / 2) s < q := max_lt (by linarith) hs_lt
    have hr_gt_x : x < r := by dsimp [r]; linarith [le_max_left ((x + q) / 2) s]
    have hr_lt_q : r < q := by dsimp [r]; linarith
    have hsl : slope U q r < 0 :=
      hs_Ioo ⟨by dsimp [r]; linarith [le_max_right ((x + q) / 2) s], hr_lt_q⟩
    rw [slope_def_field] at hsl
    have hUq_lt_Ur : U q < U r := by
      by_contra hle; push Not at hle
      exact not_le_of_gt hsl (div_nonneg_of_nonpos (by linarith) (sub_neg.mpr hr_lt_q).le)
    have hUr_lt : U r < Mxy := (le_max_left _ _).trans_lt (hlt_before r ⟨hr_gt_x.le, hr_lt_q⟩)
    change U q = Mxy at hUq_eq; linarith

private theorem upper_pair_antitone_aux {u v u' v' : ℝ → ℝ} {tStar t₁ M c : ℝ}
    (hc : 0 < c) (hu_cont : ContinuousOn u (Set.Icc tStar t₁))
    (hv_cont : ContinuousOn v (Set.Icc tStar t₁))
    (hu_deriv : ∀ t ∈ Set.Ioc tStar t₁, HasDerivAt u (u' t) t)
    (hv_deriv : ∀ t ∈ Set.Ioc tStar t₁, HasDerivAt v (v' t) t)
    (hu_dec : ∀ t ∈ Set.Ioc tStar t₁, M ≤ u t → v t ≤ u t → u' t ≤ -c)
    (hv_dec : ∀ t ∈ Set.Ioc tStar t₁, M ≤ v t → u t ≤ v t → v' t ≤ -c)
    (habove : ∀ t ∈ Set.Ioc tStar t₁, M < max (u t) (v t)) :
    AntitoneOn (fun t ↦ max (u t) (v t) + (c / 2) * (t - tStar)) (Set.Icc tStar t₁) := by
  let c' := c / 2
  let U : ℝ → ℝ := fun t ↦ u t + c' * (t - tStar); let V : ℝ → ℝ := fun t ↦ v t + c' * (t - tStar)
  let g : ℝ → ℝ := fun t ↦ max (U t) (V t)
  have hg_eq : (fun t ↦ max (u t) (v t) + (c / 2) * (t - tStar)) = g :=
    funext fun t ↦ (max_add_add_right (u t) (v t) (c' * (t - tStar))).symm
  rw [hg_eq]
  have hU_cont : ContinuousOn U (Set.Icc tStar t₁) :=
    hu_cont.add (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hV_cont : ContinuousOn V (Set.Icc tStar t₁) :=
    hv_cont.add (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hg_cont : ContinuousOn g (Set.Icc tStar t₁) := hU_cont.sup hV_cont
  intro x hx y hy hxy
  by_contra hlt; push Not at hlt
  have hsub_xy : Set.Icc x y ⊆ Set.Icc tStar t₁ := Set.Icc_subset_Icc hx.1 hy.2
  obtain ⟨p, hp_mem, hp_max⟩ :=
    isCompact_Icc.exists_isMaxOn (⟨x, le_rfl, hxy⟩ : (Set.Icc x y).Nonempty) (hg_cont.mono hsub_xy)
  let Mxy := g p
  have hgx_lt_Mxy : g x < Mxy := hlt.trans_le (hp_max ⟨hxy, le_rfl⟩)
  let K : Set ℝ := {s ∈ Set.Icc x y | Mxy ≤ g s}
  have hK_bdd : BddBelow K := ⟨x, fun _ hs ↦ hs.1.1⟩
  have hK_closed : IsClosed K :=
    ContinuousOn.preimage_isClosed_of_isClosed (hg_cont.mono hsub_xy) isClosed_Icc isClosed_Ici
  let q : ℝ := sInf K
  have hq_mem : q ∈ K := hK_closed.csInf_mem ⟨p, hp_mem, le_rfl⟩ hK_bdd
  have hq_eq : g q = Mxy := le_antisymm (hp_max hq_mem.1) hq_mem.2
  have hx_lt_q : x < q :=
    lt_of_le_of_ne hq_mem.1.1 (fun heq ↦ by rw [← heq] at hq_eq; linarith)
  have hlt_before : ∀ s ∈ Set.Ico x q, g s < Mxy := fun s hs ↦ by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (csInf_le hK_bdd ⟨⟨hs.1, hs.2.le.trans hq_mem.1.2⟩, hge⟩) hs.2
  have hlin_d : ∀ t : ℝ, HasDerivAt (fun s ↦ c' * (s - tStar)) c' t := fun t ↦ by
    simpa using (((hasDerivAt_id t).sub_const tStar).const_mul c')
  have hU_deriv : ∀ t ∈ Set.Ioc tStar t₁, HasDerivAt U (u' t + c') t := fun t ht ↦
    (hu_deriv t ht).add (hlin_d t)
  have hV_deriv : ∀ t ∈ Set.Ioc tStar t₁, HasDerivAt V (v' t + c') t := fun t ht ↦
    (hv_deriv t ht).add (hlin_d t)
  rcases le_total (V q) (U q) with hVU | hUV
  · exact upper_pair_antitone_branch hc rfl hx.1 hx_lt_q (hq_mem.1.2.trans hy.2) hU_cont hV_cont
      hU_deriv hu_dec habove hlt_before hVU (by rw [← hq_eq]; exact (max_eq_left hVU).symm)
  · exact upper_pair_antitone_branch hc rfl hx.1 hx_lt_q (hq_mem.1.2.trans hy.2) hV_cont hU_cont
      hV_deriv hv_dec (fun t ht ↦ by rw [max_comm]; exact habove t ht)
      (fun s hs ↦ by rw [max_comm]; exact hlt_before s hs) hUV
      (by rw [← hq_eq]; exact (max_eq_right hUV).symm)

private theorem upper_pair_bound_Icc {u v u' v' : ℝ → ℝ} {a b M c : ℝ}
    (hc : 0 < c) (hu_cont : ContinuousOn u (Set.Icc a b)) (hv_cont : ContinuousOn v (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioc a b, HasDerivAt u (u' t) t)
    (hv_deriv : ∀ t ∈ Set.Ioc a b, HasDerivAt v (v' t) t)
    (hu_dec : ∀ t ∈ Set.Ioc a b, M ≤ u t → v t ≤ u t → u' t ≤ -c)
    (hv_dec : ∀ t ∈ Set.Ioc a b, M ≤ v t → u t ≤ v t → v' t ≤ -c)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) :
    max (u t₁) (v t₁) ≤ max M (max (u a) (v a) - (c / 2) * (t₁ - a)) := by
  let w : ℝ → ℝ := fun t ↦ max (u t) (v t)
  by_contra hnot; push Not at hnot
  have hM_lt : M < w t₁ := (le_max_left _ _).trans_lt hnot
  have hlin_lt : w a - (c / 2) * (t₁ - a) < w t₁ := (le_max_right _ _).trans_lt hnot
  have ha_lt_t₁ : a < t₁ := lt_of_le_of_ne ht₁.1 (by rintro rfl; simp at hlin_lt)
  let E : Set ℝ := {t ∈ Set.Icc a t₁ | w t ≤ M}
  have hex : ∃ tStar ∈ Set.Ico a t₁,
      (∀ t ∈ Set.Ioc tStar t₁, M < w t) ∧ (tStar = a ∨ w tStar ≤ M) := by
    by_cases hE_ne : E.Nonempty
    · have hE_bdd : BddAbove E := ⟨t₁, fun _ ht ↦ ht.1.2⟩
      have hE_closed : IsClosed E := ContinuousOn.preimage_isClosed_of_isClosed
        ((hu_cont.sup hv_cont).mono (Set.Icc_subset_Icc_right ht₁.2)) isClosed_Icc isClosed_Iic
      let tStar : ℝ := sSup E
      have htStar_mem : tStar ∈ E := hE_closed.csSup_mem hE_ne hE_bdd
      have htStar_lt : tStar < t₁ := lt_of_le_of_ne htStar_mem.1.2
        (by rintro heq; rw [heq] at htStar_mem; linarith [htStar_mem.2])
      refine ⟨tStar, ⟨htStar_mem.1.1, htStar_lt⟩, fun t ht ↦ ?_, Or.inr htStar_mem.2⟩
      by_contra hle; push Not at hle
      exact not_lt_of_ge (le_csSup hE_bdd ⟨⟨htStar_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩) ht.1
    · rw [Set.not_nonempty_iff_eq_empty] at hE_ne
      refine ⟨a, ⟨le_rfl, ha_lt_t₁⟩, fun t ht ↦ ?_, Or.inl rfl⟩
      by_contra hle; push Not at hle
      have hmem : t ∈ E := ⟨⟨ht.1.le, ht.2⟩, hle⟩; rw [hE_ne] at hmem; exact hmem
  obtain ⟨tStar, htStar, habove, hbase⟩ := hex
  have hsub : Set.Icc tStar t₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc htStar.1 ht₁.2
  have hanti := upper_pair_antitone_aux hc (hu_cont.mono hsub) (hv_cont.mono hsub)
    (fun t ht ↦ hu_deriv t ⟨htStar.1.trans_lt ht.1, ht.2.trans ht₁.2⟩)
    (fun t ht ↦ hv_deriv t ⟨htStar.1.trans_lt ht.1, ht.2.trans ht₁.2⟩)
    (fun t ht ↦ hu_dec t ⟨htStar.1.trans_lt ht.1, ht.2.trans ht₁.2⟩)
    (fun t ht ↦ hv_dec t ⟨htStar.1.trans_lt ht.1, ht.2.trans ht₁.2⟩) habove
  have hle := hanti ⟨le_rfl, htStar.2.le⟩ ⟨htStar.2.le, le_rfl⟩ htStar.2.le
  simp only [sub_self, mul_zero, add_zero] at hle
  rcases hbase with rfl | hw_le
  · linarith
  · have := mul_pos (by linarith : 0 < c / 2) (sub_pos.mpr htStar.2); linarith [hw_le]

private theorem monotoneOn_of_lv_lt_half {u u' : ℝ → ℝ} {a b γ A : ℝ}
    (hγ : 0 < γ) (hA : 0 < A) (hu_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ u t)
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hu_inc : ∀ t ∈ Set.Ioo a b, u t * (γ - A * u t) ≤ u' t)
    (hu_lt : ∀ t ∈ Set.Ioo a b, u t < γ / (2 * A)) :
    MonotoneOn u (Set.Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hu_cont
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hu_deriv t ht).hasDerivWithinAt)
    (fun t ht ↦ ?_)
  rw [interior_Icc] at ht
  have hfac : A * u t ≤ γ / 2 := by
    have := mul_le_mul_of_nonneg_left (hu_lt t ht).le hA.le
    have hdiv : A * (γ / (2 * A)) = γ / 2 := by field_simp
    linarith
  exact (mul_nonneg (hu_nonneg t (Set.Ioo_subset_Icc_self ht)) (by linarith)).trans (hu_inc t ht)

private theorem lower_coord_invariant_Icc {u u' : ℝ → ℝ} {a b γ A L : ℝ}
    (hγ : 0 < γ) (hA : 0 < A) (hL_le : L ≤ γ / (2 * A))
    (hu_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ u t) (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hu_inc : ∀ t ∈ Set.Ioo a b, u t * (γ - A * u t) ≤ u' t)
    (hua : L ≤ u a) {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) :
    L ≤ u t₁ := by
  by_contra hnot; push Not at hnot
  have ha_lt_t₁ : a < t₁ := lt_of_le_of_ne ht₁.1 (by rintro rfl; linarith)
  let E : Set ℝ := {t ∈ Set.Icc a t₁ | L ≤ u t}
  have hE_bdd : BddAbove E := ⟨t₁, fun _ ht ↦ ht.1.2⟩
  have hE_closed : IsClosed E := ContinuousOn.preimage_isClosed_of_isClosed
    (hu_cont.mono (Set.Icc_subset_Icc_right ht₁.2)) isClosed_Icc isClosed_Ici
  let tStar : ℝ := sSup E
  have htStar_mem : tStar ∈ E := hE_closed.csSup_mem ⟨a, ⟨le_rfl, ha_lt_t₁.le⟩, hua⟩ hE_bdd
  have htStar_lt : tStar < t₁ := lt_of_le_of_ne htStar_mem.1.2
    (by rintro heq; rw [heq] at htStar_mem; linarith [htStar_mem.2])
  have hbelow : ∀ t ∈ Set.Ioo tStar t₁, u t < L := fun t ht ↦ by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (le_csSup hE_bdd ⟨⟨htStar_mem.1.1.trans ht.1.le, ht.2.le⟩, hge⟩) ht.1
  have hsub : Set.Icc tStar t₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc htStar_mem.1.1 ht₁.2
  have hmono := monotoneOn_of_lv_lt_half hγ hA
    (fun t ht ↦ hu_nonneg t (hsub ht)) (hu_cont.mono hsub)
    (fun t ht ↦ hu_deriv t ⟨htStar_mem.1.1.trans_lt ht.1, ht.2.trans_le ht₁.2⟩)
    (fun t ht ↦ hu_inc t ⟨htStar_mem.1.1.trans_lt ht.1, ht.2.trans_le ht₁.2⟩)
    (fun t ht ↦ (hbelow t ht).trans_le hL_le)
  have hle := hmono ⟨le_rfl, htStar_lt.le⟩ ⟨htStar_lt.le, le_rfl⟩ htStar_lt.le
  linarith [htStar_mem.2]

private theorem lower_coord_entry_Icc {u u' : ℝ → ℝ} {a b γ A L : ℝ}
    (hγ : 0 < γ) (hA : 0 < A) (hL_pos : 0 < L) (hL_le : L ≤ γ / (2 * A))
    (hu_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ u t) (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hu_inc : ∀ t ∈ Set.Ioo a b, u t * (γ - A * u t) ≤ u' t)
    (hua_pos : 0 < u a) (hb : a + 2 * L / (γ * u a) ≤ b) :
    L ≤ u b := by
  have hstep_pos : 0 < 2 * L / (γ * u a) := div_pos (by positivity) (mul_pos hγ hua_pos)
  have ha_lt_b : a < b := by linarith
  by_cases hreach : ∃ s ∈ Set.Icc a b, L ≤ u s
  · obtain ⟨s, hs, hus⟩ := hreach
    have hsub : Set.Icc s b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hs.1
    exact lower_coord_invariant_Icc hγ hA hL_le
      (fun t ht ↦ hu_nonneg t (hsub ht)) (hu_cont.mono hsub)
      (fun t ht ↦ hu_deriv t ⟨hs.1.trans_lt ht.1, ht.2⟩)
      (fun t ht ↦ hu_inc t ⟨hs.1.trans_lt ht.1, ht.2⟩) hus ⟨hs.2, le_rfl⟩
  · push Not at hreach
    have hmono_u := monotoneOn_of_lv_lt_half hγ hA hu_nonneg hu_cont hu_deriv hu_inc
      (fun t ht ↦ (hreach t (Set.Ioo_subset_Icc_self ht)).trans_le hL_le)
    let m : ℝ := (γ / 2) * u a
    have hm_pos : 0 < m := mul_pos (by linarith) hua_pos
    let g : ℝ → ℝ := fun t ↦ u t - m * (t - a)
    have hg_cont : ContinuousOn g (Set.Icc a b) :=
      hu_cont.sub (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    have hg_mono : MonotoneOn g (Set.Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact ((hu_deriv t ht).sub
            (((hasDerivAt_id t).sub_const a).const_mul m)).hasDerivWithinAt)
        (fun t ht ↦ ?_)
      rw [interior_Icc] at ht; have ht_Icc := Set.Ioo_subset_Icc_self ht
      have hua_le_ut : u a ≤ u t := hmono_u ⟨le_rfl, ha_lt_b.le⟩ ht_Icc ht.1.le
      have hfac : A * u t ≤ γ / 2 := by
        have := mul_le_mul_of_nonneg_left ((hreach t ht_Icc).trans_le hL_le).le hA.le
        have hdiv : A * (γ / (2 * A)) = γ / 2 := by field_simp
        linarith
      have h1 : m ≤ u t * (γ - A * u t) := by dsimp [m]; nlinarith [hu_nonneg t ht_Icc]
      linarith [hu_inc t ht]
    have hle := hg_mono ⟨le_rfl, ha_lt_b.le⟩ ⟨ha_lt_b.le, le_rfl⟩ ha_lt_b.le
    simp only [g, sub_self, mul_zero, sub_zero] at hle
    have hprod : m * (2 * L / (γ * u a)) = L := by dsimp [m]; field_simp
    have hmul : m * (2 * L / (γ * u a)) ≤ m * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
    linarith [hreach b ⟨ha_lt_b.le, le_rfl⟩]

private theorem lv_coord_upper_bound {r a b D u v w M c : ℝ} (rM aL : ℝ)
    (ha_nn : 0 ≤ a) (hb_nn : 0 ≤ b) (hD_nn : 0 ≤ D)
    (hu_nn : 0 ≤ u) (hv_nn : 0 ≤ v) (hM_pos : 0 < M)
    (hu_ge : M ≤ u) (hw_le : w ≤ u) (hr : r ≤ rM) (ha : aL ≤ a)
    (hgap : 0 < aL * M - rM) (hc : c ≤ (aL * M - rM) * M) :
    u * (r - a * u - b * v) + D * (w - u) ≤ -c := by
  have ha1 : aL * M ≤ a * u := mul_le_mul ha hu_ge hM_pos.le ha_nn
  have hb1 : 0 ≤ b * v := mul_nonneg hb_nn hv_nn
  have hd1 : D * (w - u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD_nn (sub_nonpos.mpr hw_le)
  have h1 := mul_le_mul_of_nonneg_left (by linarith : r - a * u - b * v ≤ -(aL * M - rM)) hu_nn
  have h2 : -(aL * M - rM) * u ≤ -(aL * M - rM) * M := mul_le_mul_of_nonpos_left hu_ge (by linarith)
  linarith

private theorem lv_coord_lower_bound {r a b D u v w M γ A : ℝ} (rL DM bM : ℝ)
    (hb_sup_nn : 0 ≤ bM) (hD_nn : 0 ≤ D)
    (hu_nn : 0 ≤ u) (hv_nn : 0 ≤ v) (hw_nn : 0 ≤ w) (hv_le : v ≤ M)
    (hr : rL ≤ r) (ha : a ≤ A) (hb : b ≤ bM) (hD : D ≤ DM)
    (hγ : γ ≤ rL - (DM + bM * M)) :
    u * (γ - A * u) ≤ u * (r - a * u - b * v) + D * (w - u) := by
  have h1 := mul_le_mul hb hv_le hv_nn hb_sup_nn; have h2 := mul_le_mul_of_nonneg_right ha hu_nn
  have h3 := mul_nonneg hD_nn hw_nn
  have h4 := mul_le_mul_of_nonneg_left (by linarith : γ - A * u ≤ r - a * u - b * v - D) hu_nn
  linarith

private def boxLower (B : PositiveBox) : Fin 4 → ℝ
  | 0 => B.x₁L | 1 => B.y₁L | 2 => B.x₂L | 3 => B.y₂L
private def boxUpper (B : PositiveBox) : Fin 4 → ℝ
  | 0 => B.x₁M | 1 => B.y₁M | 2 => B.x₂M | 3 => B.y₂M
private def compIdx : Fin 4 → Fin 4 | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2

private structure PermBoxData (P : CompetitivePatchParams) where
  B : PositiveBox
  cx : ℝ
  cy : ℝ
  γ : Fin 4 → ℝ
  A : Fin 4 → ℝ
  hxM_eq : B.x₁M = B.x₂M
  hyM_eq : B.y₁M = B.y₂M
  hcx_pos : 0 < cx
  hcy_pos : 0 < cy
  hγ_pos : ∀ i, 0 < γ i
  hA_pos : ∀ i, 0 < A i
  hL_le : ∀ i, boxLower B i ≤ γ i / (2 * A i)
  hfx_dec0 : ∀ t z, z ∈ nonnegOrthant → B.x₁M ≤ z 0 → z 2 ≤ z 0 → patchField P t z 0 ≤ -cx
  hfx_dec2 : ∀ t z, z ∈ nonnegOrthant → B.x₁M ≤ z 2 → z 0 ≤ z 2 → patchField P t z 2 ≤ -cx
  hfy_dec1 : ∀ t z, z ∈ nonnegOrthant → B.y₁M ≤ z 1 → z 3 ≤ z 1 → patchField P t z 1 ≤ -cy
  hfy_dec3 : ∀ t z, z ∈ nonnegOrthant → B.y₁M ≤ z 3 → z 1 ≤ z 3 → patchField P t z 3 ≤ -cy
  hlow : ∀ i t z, z ∈ nonnegOrthant → z (compIdx i) ≤ boxUpper B (compIdx i) →
    z i * (γ i - A i * z i) ≤ patchField P t z i

private structure PermBoxProps (P : CompetitivePatchParams)
    (Mx My cx cy : ℝ) (γ A : Fin 4 → ℝ) : Prop where
  hMx_pos : 0 < Mx
  hMy_pos : 0 < My
  hcx_pos : 0 < cx
  hcy_pos : 0 < cy
  hγ_pos : ∀ i, 0 < γ i
  hA_pos : ∀ i, 0 < A i
  hL_pos : ∀ i, 0 < min (γ i / (2 * A i)) ((![Mx, My, Mx, My] i) / 2)
  hfx_dec0 : ∀ t z, z ∈ nonnegOrthant → Mx ≤ z 0 → z 2 ≤ z 0 → patchField P t z 0 ≤ -cx
  hfx_dec2 : ∀ t z, z ∈ nonnegOrthant → Mx ≤ z 2 → z 0 ≤ z 2 → patchField P t z 2 ≤ -cx
  hfy_dec1 : ∀ t z, z ∈ nonnegOrthant → My ≤ z 1 → z 3 ≤ z 1 → patchField P t z 1 ≤ -cy
  hfy_dec3 : ∀ t z, z ∈ nonnegOrthant → My ≤ z 3 → z 1 ≤ z 3 → patchField P t z 3 ≤ -cy
  hlow : ∀ i t z, z ∈ nonnegOrthant → z (compIdx i) ≤ ![My, Mx, My, Mx] i →
    z i * (γ i - A i * z i) ≤ patchField P t z i

private noncomputable def permBoxData (P : CompetitivePatchParams) (hH1 : P.H1)
    (hperm : P.IsPermanenceParams) : PermBoxData P := by
  let Kx₀ := max (supNonneg P.r₁ / infNonneg P.a₁₁) (supNonneg P.s₁ / infNonneg P.b₁₁)
  let Ky₀ := max (supNonneg P.r₂ / infNonneg P.a₂₂) (supNonneg P.s₂ / infNonneg P.b₂₂)
  let g₁ := infNonneg P.r₁ - (supNonneg P.D₁ + supNonneg P.a₁₂ * Ky₀)
  let g₂ := infNonneg P.s₁ - (supNonneg P.D₁ + supNonneg P.b₁₂ * Ky₀)
  let g₃ := infNonneg P.r₂ - (supNonneg P.D₂ + supNonneg P.a₂₁ * Kx₀)
  let g₄ := infNonneg P.s₂ - (supNonneg P.D₂ + supNonneg P.b₂₁ * Kx₀)
  let g := min (min g₁ g₂) (min g₃ g₄)
  let Cinter :=
    max (max (supNonneg P.a₁₂) (supNonneg P.b₁₂)) (max (supNonneg P.a₂₁) (supNonneg P.b₂₁)) + 1
  let δ := g / (2 * Cinter)
  let Mx := Kx₀ + δ
  let My := Ky₀ + δ
  let cx := min ((infNonneg P.a₁₁ * Mx - supNonneg P.r₁) * Mx)
    ((infNonneg P.b₁₁ * Mx - supNonneg P.s₁) * Mx)
  let cy := min ((infNonneg P.a₂₂ * My - supNonneg P.r₂) * My)
    ((infNonneg P.b₂₂ * My - supNonneg P.s₂) * My)
  let γ : Fin 4 → ℝ := ![infNonneg P.r₁ - (supNonneg P.D₁ + supNonneg P.a₁₂ * My),
    infNonneg P.r₂ - (supNonneg P.D₂ + supNonneg P.a₂₁ * Mx),
    infNonneg P.s₁ - (supNonneg P.D₁ + supNonneg P.b₁₂ * My),
    infNonneg P.s₂ - (supNonneg P.D₂ + supNonneg P.b₂₁ * Mx)]
  let A : Fin 4 → ℝ :=
    ![supNonneg P.a₁₁ + 1, supNonneg P.a₂₂ + 1, supNonneg P.b₁₁ + 1, supNonneg P.b₂₂ + 1]
  have hp : PermBoxProps P Mx My cx cy γ A := by
    rcases hH1 with ⟨hr₁_nn, hr₁_ap, hr₂_nn, hr₂_ap, _, hs₁_ap, _, hs₂_ap,
      ha₁₁_nn, ha₁₁_ap, ha₁₂_nn, ha₁₂_ap, ha₂₁_nn, ha₂₁_ap, ha₂₂_nn, ha₂₂_ap,
      hb₁₁_nn, hb₁₁_ap, hb₁₂_nn, hb₁₂_ap, hb₂₁_nn, hb₂₁_ap, hb₂₂_nn, hb₂₂_ap,
      hD₁_nn, hD₁_ap, hD₂_nn, hD₂_ap⟩
    rcases hperm with ⟨ha₁₁_pos, ha₂₂_pos, hb₁₁_pos, hb₂₂_pos, hp1, hp2, hp3, hp4⟩
    have hKx₀_nn : 0 ≤ Kx₀ := (div_nonneg
      (supNonneg_nonneg_of_isAlmostPeriodic hr₁_ap (fun t _ ↦ hr₁_nn t)) ha₁₁_pos.le).trans
      (le_max_left _ _)
    have hKy₀_nn : 0 ≤ Ky₀ := (div_nonneg
      (supNonneg_nonneg_of_isAlmostPeriodic hr₂_ap (fun t _ ↦ hr₂_nn t)) ha₂₂_pos.le).trans
      (le_max_left _ _)
    have hg_pos : 0 < g :=
      lt_min (lt_min (sub_pos.mpr hp1) (sub_pos.mpr hp2))
        (lt_min (sub_pos.mpr hp3) (sub_pos.mpr hp4))
    have hCinter_pos : 0 < Cinter := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left
      ((supNonneg_nonneg_of_isAlmostPeriodic ha₁₂_ap (fun t _ ↦ ha₁₂_nn t)).trans
        ((le_max_left _ _).trans (le_max_left _ _))))
    have hδ_pos : 0 < δ := div_pos hg_pos (by positivity)
    have hMx_pos : 0 < Mx := by dsimp [Mx]; linarith
    have hMy_pos : 0 < My := by dsimp [My]; linarith
    have hεx₁ : 0 < infNonneg P.a₁₁ * Mx - supNonneg P.r₁ := by
      have hle : supNonneg P.r₁ / infNonneg P.a₁₁ ≤ Kx₀ := le_max_left _ _
      have := (div_le_iff₀ ha₁₁_pos).mp hle; dsimp [Mx]; nlinarith
    have hεx₂ : 0 < infNonneg P.b₁₁ * Mx - supNonneg P.s₁ := by
      have hle : supNonneg P.s₁ / infNonneg P.b₁₁ ≤ Kx₀ := le_max_right _ _
      have := (div_le_iff₀ hb₁₁_pos).mp hle; dsimp [Mx]; nlinarith
    have hεy₁ : 0 < infNonneg P.a₂₂ * My - supNonneg P.r₂ := by
      have hle : supNonneg P.r₂ / infNonneg P.a₂₂ ≤ Ky₀ := le_max_left _ _
      have := (div_le_iff₀ ha₂₂_pos).mp hle; dsimp [My]; nlinarith
    have hεy₂ : 0 < infNonneg P.b₂₂ * My - supNonneg P.s₂ := by
      have hle : supNonneg P.s₂ / infNonneg P.b₂₂ ≤ Ky₀ := le_max_right _ _
      have := (div_le_iff₀ hb₂₂_pos).mp hle; dsimp [My]; nlinarith
    have hCinter_prod : Cinter * δ = g / 2 := by dsimp [δ]; field_simp
    have hγ_pos : ∀ i, 0 < γ i := fun i ↦ by
      fin_cases i
      · have hg : g ≤ g₁ := (min_le_left _ _).trans (min_le_left g₁ g₂)
        have hc : supNonneg P.a₁₂ ≤ Cinter :=
          ((le_max_left _ _).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
        dsimp [γ, My, g₁] at hg ⊢; nlinarith
      · have hg : g ≤ g₃ := (min_le_right _ _).trans (min_le_left g₃ g₄)
        have hc : supNonneg P.a₂₁ ≤ Cinter :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
        dsimp [γ, Mx, g₃] at hg ⊢; nlinarith
      · have hg : g ≤ g₂ := (min_le_left _ _).trans (min_le_right g₁ g₂)
        have hc : supNonneg P.b₁₂ ≤ Cinter :=
          ((le_max_right _ _).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
        dsimp [γ, My, g₂] at hg ⊢; nlinarith
      · have hg : g ≤ g₄ := (min_le_right _ _).trans (min_le_right g₃ g₄)
        have hc : supNonneg P.b₂₁ ≤ Cinter :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
        dsimp [γ, Mx, g₄] at hg ⊢; nlinarith
    have hA_pos : ∀ i, 0 < A i := fun i ↦ by
      fin_cases i <;> dsimp [A] <;>
        linarith [supNonneg_nonneg_of_isAlmostPeriodic ha₁₁_ap (fun t _ ↦ ha₁₁_nn t),
          supNonneg_nonneg_of_isAlmostPeriodic ha₂₂_ap (fun t _ ↦ ha₂₂_nn t),
          supNonneg_nonneg_of_isAlmostPeriodic hb₁₁_ap (fun t _ ↦ hb₁₁_nn t),
          supNonneg_nonneg_of_isAlmostPeriodic hb₂₂_ap (fun t _ ↦ hb₂₂_nn t)]
    have hL_pos : ∀ i, 0 < min (γ i / (2 * A i)) ((![Mx, My, Mx, My] i) / 2) := fun i ↦
      lt_min (div_pos (hγ_pos i) (by have := hA_pos i; positivity))
        (by fin_cases i <;> dsimp <;> positivity)
    refine ⟨hMx_pos, hMy_pos,
      lt_min (mul_pos hεx₁ hMx_pos) (mul_pos hεx₂ hMx_pos),
      lt_min (mul_pos hεy₁ hMy_pos) (mul_pos hεy₂ hMy_pos),
      hγ_pos, hA_pos, hL_pos,
      (fun t z hz hz0 hz20 ↦ by
        rw [patchField_zero]; exact lv_coord_upper_bound _ _ (ha₁₁_nn t) (ha₁₂_nn t) (hD₁_nn t)
          (hz 0) (hz 1) hMx_pos hz0 hz20 (le_supNonneg_all hr₁_ap t) (infNonneg_le_all ha₁₁_ap t)
          hεx₁ (min_le_left _ _)),
      (fun t z hz hz2 hz02 ↦ by
        rw [patchField_two]; exact lv_coord_upper_bound _ _ (hb₁₁_nn t) (hb₁₂_nn t) (hD₁_nn t)
          (hz 2) (hz 3) hMx_pos hz2 hz02 (le_supNonneg_all hs₁_ap t) (infNonneg_le_all hb₁₁_ap t)
          hεx₂ (min_le_right _ _)),
      (fun t z hz hz1 hz31 ↦ by
        rw [patchField_one, sub_right_comm]; exact lv_coord_upper_bound _ _ (ha₂₂_nn t) (ha₂₁_nn t)
          (hD₂_nn t) (hz 1) (hz 0) hMy_pos hz1 hz31 (le_supNonneg_all hr₂_ap t)
          (infNonneg_le_all ha₂₂_ap t) hεy₁ (min_le_left _ _)),
      (fun t z hz hz3 hz13 ↦ by
        rw [patchField_three, sub_right_comm]; exact lv_coord_upper_bound _ _ (hb₂₂_nn t)
          (hb₂₁_nn t) (hD₂_nn t) (hz 3) (hz 2) hMy_pos hz3 hz13 (le_supNonneg_all hs₂_ap t)
          (infNonneg_le_all hb₂₂_ap t) hεy₂ (min_le_right _ _)),
      fun i t z hz hcomp ↦ ?_⟩
    fin_cases i <;> dsimp only at hcomp ⊢
    · change z 0 * (γ 0 - A 0 * z 0) ≤ patchField P t z 0; change z 1 ≤ My at hcomp
      rw [patchField_zero]; dsimp [γ, A] at hcomp ⊢
      exact lv_coord_lower_bound _ _ _
        (supNonneg_nonneg_of_isAlmostPeriodic ha₁₂_ap (fun s _ ↦ ha₁₂_nn s)) (hD₁_nn t)
        (hz 0) (hz 1) (hz 2) hcomp (infNonneg_le_all hr₁_ap t)
        (by linarith [le_supNonneg_all ha₁₁_ap t]) (le_supNonneg_all ha₁₂_ap t)
        (le_supNonneg_all hD₁_ap t) le_rfl
    · change z 1 * (γ 1 - A 1 * z 1) ≤ patchField P t z 1; change z 0 ≤ Mx at hcomp
      rw [patchField_one, sub_right_comm]; dsimp [γ, A] at hcomp ⊢
      exact lv_coord_lower_bound _ _ _
        (supNonneg_nonneg_of_isAlmostPeriodic ha₂₁_ap (fun s _ ↦ ha₂₁_nn s)) (hD₂_nn t)
        (hz 1) (hz 0) (hz 3) hcomp (infNonneg_le_all hr₂_ap t)
        (by linarith [le_supNonneg_all ha₂₂_ap t]) (le_supNonneg_all ha₂₁_ap t)
        (le_supNonneg_all hD₂_ap t) le_rfl
    · change z 2 * (γ 2 - A 2 * z 2) ≤ patchField P t z 2; change z 3 ≤ My at hcomp
      rw [patchField_two]; dsimp [γ, A] at hcomp ⊢
      exact lv_coord_lower_bound _ _ _
        (supNonneg_nonneg_of_isAlmostPeriodic hb₁₂_ap (fun s _ ↦ hb₁₂_nn s)) (hD₁_nn t)
        (hz 2) (hz 3) (hz 0) hcomp (infNonneg_le_all hs₁_ap t)
        (by linarith [le_supNonneg_all hb₁₁_ap t]) (le_supNonneg_all hb₁₂_ap t)
        (le_supNonneg_all hD₁_ap t) le_rfl
    · change z 3 * (γ 3 - A 3 * z 3) ≤ patchField P t z 3; change z 2 ≤ Mx at hcomp
      rw [patchField_three, sub_right_comm]; dsimp [γ, A] at hcomp ⊢
      exact lv_coord_lower_bound _ _ _
        (supNonneg_nonneg_of_isAlmostPeriodic hb₂₁_ap (fun s _ ↦ hb₂₁_nn s)) (hD₂_nn t)
        (hz 3) (hz 2) (hz 1) hcomp (infNonneg_le_all hs₂_ap t)
        (by linarith [le_supNonneg_all hb₂₂_ap t]) (le_supNonneg_all hb₂₁_ap t)
        (le_supNonneg_all hD₂_ap t) le_rfl
  let B : PositiveBox :=
    { x₁L := min (γ 0 / (2 * A 0)) (Mx / 2), x₁M := Mx, x₁L_pos := hp.hL_pos 0
      y₁L := min (γ 1 / (2 * A 1)) (My / 2), y₁M := My, y₁L_pos := hp.hL_pos 1
      x₂L := min (γ 2 / (2 * A 2)) (Mx / 2), x₂M := Mx, x₂L_pos := hp.hL_pos 2
      y₂L := min (γ 3 / (2 * A 3)) (My / 2), y₂M := My, y₂L_pos := hp.hL_pos 3
      x₁L_le := (min_le_right _ _).trans (by linarith [hp.hMx_pos])
      y₁L_le := (min_le_right _ _).trans (by linarith [hp.hMy_pos])
      x₂L_le := (min_le_right _ _).trans (by linarith [hp.hMx_pos])
      y₂L_le := (min_le_right _ _).trans (by linarith [hp.hMy_pos]) }
  exact PermBoxData.mk B cx cy γ A rfl rfl hp.hcx_pos hp.hcy_pos hp.hγ_pos hp.hA_pos
    (fun i ↦ by fin_cases i <;> exact min_le_left _ _)
    hp.hfx_dec0 hp.hfx_dec2 hp.hfy_dec1 hp.hfy_dec3
    (fun i t z hz hcomp ↦ hp.hlow i t z hz (by fin_cases i <;> exact hcomp))

/-- Explicit canonical compact positive box `P.permanenceBox hH1 hperm ⊆ (0, ∞)^4` constructed
for repaired Lemma 2.2 from `(H_1)` and `IsPermanenceParams`. -/
noncomputable def CompetitivePatchParams.permanenceBox (P : CompetitivePatchParams)
    (hH1 : P.H1) (hperm : P.IsPermanenceParams) : PositiveBox :=
  (permBoxData P hH1 hperm).B

/-- Exact closed-form coordinate bounds of the canonical permanence box
`P.permanenceBox hH1 hperm`. -/
theorem CompetitivePatchParams.permanenceBox_bounds
    (P : CompetitivePatchParams) (hH1 : P.H1) (hperm : P.IsPermanenceParams) :
    let Kx₀ := max (supNonneg P.r₁ / infNonneg P.a₁₁) (supNonneg P.s₁ / infNonneg P.b₁₁)
    let Ky₀ := max (supNonneg P.r₂ / infNonneg P.a₂₂) (supNonneg P.s₂ / infNonneg P.b₂₂)
    let g₁ := infNonneg P.r₁ - (supNonneg P.D₁ + supNonneg P.a₁₂ * Ky₀)
    let g₂ := infNonneg P.s₁ - (supNonneg P.D₁ + supNonneg P.b₁₂ * Ky₀)
    let g₃ := infNonneg P.r₂ - (supNonneg P.D₂ + supNonneg P.a₂₁ * Kx₀)
    let g₄ := infNonneg P.s₂ - (supNonneg P.D₂ + supNonneg P.b₂₁ * Kx₀)
    let g := min (min g₁ g₂) (min g₃ g₄)
    let Cinter :=
      max (max (supNonneg P.a₁₂) (supNonneg P.b₁₂))
        (max (supNonneg P.a₂₁) (supNonneg P.b₂₁)) + 1
    let δ := g / (2 * Cinter)
    let Mx := Kx₀ + δ
    let My := Ky₀ + δ
    (P.permanenceBox hH1 hperm).x₁L =
        min ((infNonneg P.r₁ - (supNonneg P.D₁ + supNonneg P.a₁₂ * My)) /
          (2 * (supNonneg P.a₁₁ + 1))) (Mx / 2) ∧
      (P.permanenceBox hH1 hperm).x₁M = Mx ∧
      (P.permanenceBox hH1 hperm).y₁L =
        min ((infNonneg P.r₂ - (supNonneg P.D₂ + supNonneg P.a₂₁ * Mx)) /
          (2 * (supNonneg P.a₂₂ + 1))) (My / 2) ∧
      (P.permanenceBox hH1 hperm).y₁M = My ∧
      (P.permanenceBox hH1 hperm).x₂L =
        min ((infNonneg P.s₁ - (supNonneg P.D₁ + supNonneg P.b₁₂ * My)) /
          (2 * (supNonneg P.b₁₁ + 1))) (Mx / 2) ∧
      (P.permanenceBox hH1 hperm).x₂M = Mx ∧
      (P.permanenceBox hH1 hperm).y₂L =
        min ((infNonneg P.s₂ - (supNonneg P.D₂ + supNonneg P.b₂₁ * Mx)) /
          (2 * (supNonneg P.b₂₂ + 1))) (My / 2) ∧
      (P.permanenceBox hH1 hperm).y₂M = My := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mem_box_iff_fin {B : PositiveBox} {z : State} :
    z ∈ B.toSet ↔ ∀ i : Fin 4, boxLower B i ≤ z i ∧ z i ≤ boxUpper B i := by
  rw [PositiveBox.mem_toSet_iff]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1, h 2, h 3⟩⟩

private theorem fin4_le_of_pair_max {z : State} {B : PositiveBox}
    (hxM : B.x₁M = B.x₂M) (hyM : B.y₁M = B.y₂M)
    (hx : max (z 0) (z 2) ≤ B.x₁M) (hy : max (z 1) (z 3) ≤ B.y₁M) (i : Fin 4) :
    z i ≤ boxUpper B i := by
  fin_cases i <;> dsimp [boxUpper]
  exacts [(le_max_left _ _).trans hx, (le_max_left _ _).trans hy,
    hxM ▸ (le_max_right _ _).trans hx, hyM ▸ (le_max_right _ _).trans hy]

private theorem box_upper_step {P : CompetitivePatchParams} (D : PermBoxData P)
    {t₀ a b : ℝ} {z : ℝ → State} (hz_sol : IsSolutionOn P (Set.Ici t₀) z)
    (hz_nonneg : ∀ t ≥ t₀, z t ∈ nonnegOrthant) (ha : t₀ ≤ a) (hab : a ≤ b)
    (hx : max (z a 0) (z a 2) - (D.cx / 2) * (b - a) ≤ D.B.x₁M)
    (hy : max (z a 1) (z a 3) - (D.cy / 2) * (b - a) ≤ D.B.y₁M) :
    ∀ i, z b i ≤ boxUpper D.B i := by
  have hc : ∀ i, ContinuousOn (fun t ↦ z t i) (Set.Icc a b) := fun i ↦
    (continuous_apply i).comp_continuousOn
      (fun t ht ↦ (hz_sol t (ha.trans ht.1)).continuousWithinAt.mono (fun _ h ↦ ha.trans h.1))
  have hd : ∀ {t : ℝ}, a < t → ∀ i, HasDerivAt (fun s ↦ z s i) (patchField P t (z t) i) t :=
    fun {t} ht i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt _
        ((hz_sol t (ha.trans ht.le)).hasDerivAt
          (Filter.mem_of_superset (Ioo_mem_nhds (ha.trans_lt ht) (lt_add_one _))
            fun _ hs ↦ hs.1.le))
  refine fin4_le_of_pair_max D.hxM_eq D.hyM_eq
    ((upper_pair_bound_Icc D.hcx_pos (hc 0) (hc 2) (fun _ hs ↦ hd hs.1 0) (fun _ hs ↦ hd hs.1 2)
      (fun s hs ↦ D.hfx_dec0 s (z s) (hz_nonneg s (ha.trans hs.1.le)))
      (fun s hs ↦ D.hfx_dec2 s (z s) (hz_nonneg s (ha.trans hs.1.le))) ⟨hab, le_rfl⟩).trans
      (max_le le_rfl hx))
    ((upper_pair_bound_Icc D.hcy_pos (hc 1) (hc 3) (fun _ hs ↦ hd hs.1 1) (fun _ hs ↦ hd hs.1 3)
      (fun s hs ↦ D.hfy_dec1 s (z s) (hz_nonneg s (ha.trans hs.1.le)))
      (fun s hs ↦ D.hfy_dec3 s (z s) (hz_nonneg s (ha.trans hs.1.le))) ⟨hab, le_rfl⟩).trans
      (max_le le_rfl hy))

private theorem perm_coord_hasDerivAt {P : CompetitivePatchParams} {t₀ : ℝ} {z : ℝ → State}
    (hz_sol : IsSolutionOn P (Set.Ici t₀) z) {t : ℝ} (ht : t₀ < t) (i : Fin 4) :
    HasDerivAt (fun s ↦ z s i) (patchField P t (z t) i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt _
    ((hz_sol _ ht.le).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds ht (lt_add_one _)) fun _ hs ↦ hs.1.le))

private theorem perm_coord_cont_Icc {P : CompetitivePatchParams} {t₀ a b : ℝ} {z : ℝ → State}
    (hz_sol : IsSolutionOn P (Set.Ici t₀) z) (ha : t₀ ≤ a) (i : Fin 4) :
    ContinuousOn (fun t ↦ z t i) (Set.Icc a b) :=
  (continuous_apply i).comp_continuousOn
    (fun t ht ↦ (hz_sol t (ha.trans ht.1)).continuousWithinAt.mono (fun _ h ↦ ha.trans h.1))

/-- Under `(H_1)` and `IsPermanenceParams`, the canonical box `(P.permanenceBox hH1 hperm).toSet`
is positively invariant for all initial times `t₀ ∈ ℝ`. -/
theorem CompetitivePatchParams.permanenceBox_isPositivelyInvariantOn
    {P : CompetitivePatchParams} (hH1 : P.H1) (hperm : P.IsPermanenceParams) :
    P.IsPositivelyInvariantOn (P.permanenceBox hH1 hperm).toSet := by
  let D := permBoxData P hH1 hperm
  change P.IsPositivelyInvariantOn D.B.toSet
  intro t₀ z₀ hz₀ z hz_init hz_sol T hT
  have hz_nonneg := P.nonnegOrthant_invariant hH1
    (hz_init ▸ posOrthant_subset_nonnegOrthant (D.B.toSet_subset_posOrthant hz₀)) hz_sol
  have hinit_box := mem_box_iff_fin.mp (hz_init ▸ hz₀)
  have h0 := (hinit_box 0).2; have h1 := (hinit_box 1).2
  have h2 := (hinit_box 2).2; have h3 := (hinit_box 3).2
  dsimp [boxUpper] at h0 h1 h2 h3
  have hup_all : ∀ t ∈ Set.Icc t₀ T, ∀ i, z t i ≤ boxUpper D.B i := fun t ht ↦
    box_upper_step D hz_sol hz_nonneg le_rfl ht.1
      (by have := max_le h0 (h2.trans D.hxM_eq.symm.le)
          have := mul_nonneg (by linarith [D.hcx_pos] : 0 ≤ D.cx / 2) (sub_nonneg.mpr ht.1)
          linarith)
      (by have := max_le h1 (h3.trans D.hyM_eq.symm.le)
          have := mul_nonneg (by linarith [D.hcy_pos] : 0 ≤ D.cy / 2) (sub_nonneg.mpr ht.1)
          linarith)
  refine mem_box_iff_fin.mpr fun i ↦ ⟨?_, hup_all T ⟨hT, le_rfl⟩ i⟩
  exact lower_coord_invariant_Icc (D.hγ_pos i) (D.hA_pos i) (D.hL_le i)
    (fun t ht ↦ hz_nonneg t ht.1 i) (perm_coord_cont_Icc hz_sol le_rfl i)
    (fun _ hs ↦ perm_coord_hasDerivAt hz_sol hs.1 i)
    (fun s hs ↦ D.hlow i s (z s) (hz_nonneg s hs.1.le)
      (hup_all s (Set.Ioo_subset_Icc_self hs) (compIdx i)))
    (hinit_box i).1 ⟨hT, le_rfl⟩

/-- Under `(H_1)` and `IsPermanenceParams`, the canonical box `(P.permanenceBox hH1 hperm).toSet`
is globally attracting for all trajectories starting in `(0, ∞)^4`. -/
theorem CompetitivePatchParams.permanenceBox_isAttractingSet
    {P : CompetitivePatchParams} (hH1 : P.H1) (hperm : P.IsPermanenceParams) :
    P.IsAttractingSet (P.permanenceBox hH1 hperm).toSet := by
  let D := permBoxData P hH1 hperm
  change P.IsAttractingSet D.B.toSet
  intro z₀ hz₀ z hz_init hz_sol
  have hz_pos := P.posOrthant_invariant hH1 (hz_init ▸ hz₀) hz_sol
  have hz_nonneg : ∀ t ≥ 0, z t ∈ nonnegOrthant :=
    fun t ht ↦ posOrthant_subset_nonnegOrthant (hz_pos t ht)
  let Tx := max (z 0 0) (z 0 2) / (D.cx / 2); let Ty := max (z 0 1) (z 0 3) / (D.cy / 2)
  have hTx_nn : 0 ≤ Tx :=
    div_nonneg (le_max_of_le_left (hz_nonneg 0 le_rfl 0)) (by linarith [D.hcx_pos])
  have hTy_nn : 0 ≤ Ty :=
    div_nonneg (le_max_of_le_left (hz_nonneg 0 le_rfl 1)) (by linarith [D.hcy_pos])
  let T₁ := max Tx Ty; have hT₁_nn : 0 ≤ T₁ := hTx_nn.trans (le_max_left _ _)
  have hup_after : ∀ t ≥ T₁, ∀ i, z t i ≤ boxUpper D.B i := fun t ht ↦
    box_upper_step D hz_sol hz_nonneg le_rfl (hT₁_nn.trans ht)
      (by have h1 : Tx ≤ t := (le_max_left _ _).trans ht
          have h2 : (D.cx / 2) * Tx = max (z 0 0) (z 0 2) :=
            mul_div_cancel₀ _ (by linarith [D.hcx_pos])
          have h3 := mul_le_mul_of_nonneg_left (by linarith : Tx ≤ t - 0)
            (by linarith [D.hcx_pos] : 0 ≤ D.cx / 2)
          linarith [D.B.x₁L_pos, D.B.x₁L_le])
      (by have h1 : Ty ≤ t := (le_max_right _ _).trans ht
          have h2 : (D.cy / 2) * Ty = max (z 0 1) (z 0 3) :=
            mul_div_cancel₀ _ (by linarith [D.hcy_pos])
          have h3 := mul_le_mul_of_nonneg_left (by linarith : Ty ≤ t - 0)
            (by linarith [D.hcy_pos] : 0 ≤ D.cy / 2)
          linarith [D.B.y₁L_pos, D.B.y₁L_le])
  let Ti : Fin 4 → ℝ := fun i ↦ T₁ + 2 * boxLower D.B i / (D.γ i * z T₁ i)
  have hL_pos : ∀ i, 0 < boxLower D.B i := fun i ↦ by
    fin_cases i <;> dsimp [boxLower]; exacts [D.B.x₁L_pos, D.B.y₁L_pos, D.B.x₂L_pos, D.B.y₂L_pos]
  have hTi_ge : ∀ i, T₁ ≤ Ti i := fun i ↦ by
    have := div_pos (mul_pos zero_lt_two (hL_pos i)) (mul_pos (D.hγ_pos i) (hz_pos T₁ hT₁_nn i))
    dsimp [Ti]; linarith
  let T := max (max (Ti 0) (Ti 1)) (max (Ti 2) (Ti 3))
  have hT_ge_T₁ : T₁ ≤ T := (hTi_ge 0).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨T, hT₁_nn.trans hT_ge_T₁, fun t ht ↦ mem_box_iff_fin.mpr fun i ↦ ?_⟩
  have hTi_le_t : Ti i ≤ t := by
    have hle : Ti i ≤ T := by
      fin_cases i
      exacts [(le_max_left _ _).trans (le_max_left _ _),
        (le_max_right _ _).trans (le_max_left _ _),
        (le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)]
    exact hle.trans ht
  refine ⟨lower_coord_entry_Icc (D.hγ_pos i) (D.hA_pos i) (hL_pos i) (D.hL_le i)
    (fun s hs ↦ hz_nonneg s (hT₁_nn.trans hs.1) i) (perm_coord_cont_Icc hz_sol hT₁_nn i)
    (fun _ hs ↦ perm_coord_hasDerivAt hz_sol (hT₁_nn.trans_lt hs.1) i)
    (fun s hs ↦ D.hlow i s (z s) (hz_nonneg s (hT₁_nn.trans hs.1.le))
      (hup_after s hs.1.le (compIdx i)))
    (hz_pos T₁ hT₁_nn i) hTi_le_t, hup_after t (hT_ge_T₁.trans ht) i⟩

/-- **Repaired Lemma 2.2**: under `(H_1)` and `IsPermanenceParams`, there exists a compact positive
coordinate box `B : PositiveBox` (`B.toSet ⊆ (0, ∞)^4`) that is both positively invariant for all
initial times `t₀ ∈ ℝ` and globally attracting for all trajectories starting in `(0, ∞)^4`. -/
theorem CompetitivePatchParams.exists_attracting_invariant_positiveBox
    {P : CompetitivePatchParams} (hH1 : P.H1) (hperm : P.IsPermanenceParams) :
    ∃ B : PositiveBox, P.IsPositivelyInvariantOn B.toSet ∧ P.IsAttractingSet B.toSet :=
  ⟨P.permanenceBox hH1 hperm,
    P.permanenceBox_isPositivelyInvariantOn hH1 hperm,
    P.permanenceBox_isAttractingSet hH1 hperm⟩

end PermanenceBox

end Papers.arxiv_1303_4807
