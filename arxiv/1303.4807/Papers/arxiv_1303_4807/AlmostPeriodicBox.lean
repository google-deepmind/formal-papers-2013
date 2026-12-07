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

public import PaperLib.Analysis.AlmostPeriodic.Basic
public import PaperLib.Analysis.Real.DiniDeriv
public import Papers.arxiv_1303_4807.System
public import Papers.arxiv_1303_4807.Permanence
public import Papers.arxiv_1303_4807.PermanenceBox
public import Papers.arxiv_1303_4807.AlmostPeriodicComparison

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Yoshizawa Almost-Periodic Existence (Open Domains and Invariant Positive Boxes)

Formalizes Lemma 2.3 (Yoshizawa's existence, uniqueness, and uniform asymptotic stability theorem)
with the repaired negative-exponential Dini decay condition `D⁺ V ≤ -c V` (`c > 0`), both in full
open-domain generality (`Ω ⊆ D` compact inside an open set `D` with `t₀ ≥ 0`, in particular
`t₀ > 0`) and in the positively invariant coordinate-box specialization used in Theorem 3.1:
- `CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_on_open`: general Lemma 2.3 for an
  open set `D : Set State`, compact `Ω ⊆ D`, `zRef` in `Ω` for `t ≥ t₀` (`0 ≤ t₀`), giving
  uniform asymptotic stability and uniqueness among almost periodic solutions in `D`;
- `CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_on_nonnegOpen`: variant for
  `D = U ∩ nonnegOrthant` (`IsOpen U`), covering `D = nonnegOrthant` (`ℝ_+^4`);
- `CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_timeDep_on_box`: general
  time-dependent Lyapunov functional `V : ℝ → State → State → ℝ` on `[0, ∞) × B × B`, with
  uniqueness among almost periodic global solutions in `B`;
- `CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_on_box`: autonomous specialization
  `V : State → State → ℝ` used directly in Theorem 3.1, giving uniqueness among all global
  solutions in `B`.

## Main declarations

* `CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_on_open`,
  `CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_on_nonnegOpen`,
  `CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_timeDep_on_box`,
  `CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_on_box`.
-/

public section

open Filter MeasureTheory Metric Set Topology

open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_1303_4807

section YoshizawaBox

private def boxMaxRadius (B : PositiveBox) : ℝ :=
  max (max (max B.x₁M B.y₁M) (max B.x₂M B.y₂M)) 1

private lemma boxMaxRadius_pos (B : PositiveBox) : 0 < boxMaxRadius B :=
  lt_of_lt_of_le zero_lt_one (le_max_right _ _)

private lemma abs_apply_le_boxMaxRadius {B : PositiveBox} {z : State} (hz : z ∈ B.toSet)
    (i : Fin 4) : |z i| ≤ boxMaxRadius B := by
  rw [PositiveBox.mem_toSet_iff] at hz
  obtain ⟨hx₁, hy₁, hx₂, hy₂⟩ := hz
  have hM1 : max (max B.x₁M B.y₁M) (max B.x₂M B.y₂M) ≤ boxMaxRadius B := le_max_left _ _
  fin_cases i
  · change |z 0| ≤ boxMaxRadius B
    rw [abs_of_pos (B.x₁L_pos.trans_le hx₁.1)]
    exact hx₁.2.trans (((le_max_left _ _).trans (le_max_left _ _)).trans hM1)
  · change |z 1| ≤ boxMaxRadius B
    rw [abs_of_pos (B.y₁L_pos.trans_le hy₁.1)]
    exact hy₁.2.trans (((le_max_right _ _).trans (le_max_left _ _)).trans hM1)
  · change |z 2| ≤ boxMaxRadius B
    rw [abs_of_pos (B.x₂L_pos.trans_le hx₂.1)]
    exact hx₂.2.trans (((le_max_left _ _).trans (le_max_right _ _)).trans hM1)
  · change |z 3| ≤ boxMaxRadius B
    rw [abs_of_pos (B.y₂L_pos.trans_le hy₂.1)]
    exact hy₂.2.trans (((le_max_right _ _).trans (le_max_right _ _)).trans hM1)

private lemma exp_neg_mul_lt_of_ge_log_div {c A B T : ℝ} (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hT : (Real.log (B / A) + 1) / c ≤ T) :
    Real.exp (-c * T) < A / B := by
  have hlog : Real.log (B / A) < c * T := by linarith [(div_le_iff₀ hc).mp hT]
  have hexp : B / A < Real.exp (c * T) := by
    simpa [Real.exp_log (div_pos hB hA)] using Real.exp_lt_exp.mpr hlog
  rw [show -c * T = -(c * T) by ring, Real.exp_neg,
    inv_lt_comm₀ (Real.exp_pos _) (div_pos hA hB)]
  convert hexp using 1; field_simp [hA.ne', hB.ne']

private lemma mul_div_two_mul_add_one_le {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 ≤ ε) :
    x * (ε / (2 * (x + 1))) ≤ ε / 2 := by
  have hden : (0 : ℝ) < 2 * (x + 1) := by positivity
  rw [show x * (ε / (2 * (x + 1))) = (x * ε) / (2 * (x + 1)) by ring,
    div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  have hle : x * 2 ≤ 2 * (x + 1) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hle hε
  linarith [show x * ε * 2 = x * 2 * ε by ring]

private lemma continuousOn_lyapunov_comp_timeDep {S I : Set ℝ} (hIS : I ⊆ S)
    {D : Set State} {V : ℝ → State → State → ℝ}
    (hV_cont : ∀ u ∈ D, ∀ v ∈ D, ContinuousOn (fun t ↦ V t u v) S)
    {k : ℝ} (hk : 0 < k)
    (hV_lip : ∀ t ∈ S, ∀ u₁ ∈ D, ∀ v₁ ∈ D, ∀ u₂ ∈ D, ∀ v₂ ∈ D,
      |V t u₁ v₁ - V t u₂ v₂| ≤ k * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    {z₁ z₂ : ℝ → State}
    (hc1 : ContinuousOn z₁ I) (hc2 : ContinuousOn z₂ I)
    (hb1 : ∀ s ∈ I, z₁ s ∈ D) (hb2 : ∀ s ∈ I, z₂ s ∈ D) :
    ContinuousOn (fun s ↦ V s (z₁ s) (z₂ s)) I := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  have hsS : s ∈ S := hIS hs
  obtain ⟨δ₀, hδ₀, h0⟩ := Metric.continuousWithinAt_iff.mp
    (hV_cont (z₁ s) (hb1 s hs) (z₂ s) (hb2 s hs) s hsS) (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp (hc1 s hs) (ε / (4 * k)) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp (hc2 s hs) (ε / (4 * k)) (by positivity)
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun r hr hd ↦ ?_⟩
  rw [Real.dist_eq]
  have hrS : r ∈ S := hIS hr
  have hlip := hV_lip r hrS (z₁ r) (hb1 r hr) (z₂ r) (hb2 r hr) (z₁ s) (hb1 s hs) (z₂ s) (hb2 s hs)
  have htime : |V r (z₁ s) (z₂ s) - V s (z₁ s) (z₂ s)| < ε / 2 :=
    Real.dist_eq _ _ ▸ h0 hrS (hd.trans_le (min_le_left _ _))
  have hd1 : ‖z₁ r - z₁ s‖ < ε / (4 * k) :=
    dist_eq_norm (z₁ r) (z₁ s) ▸ h1 hr (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hd2 : ‖z₂ r - z₂ s‖ < ε / (4 * k) :=
    dist_eq_norm (z₂ r) (z₂ s) ▸ h2 hr (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hmul : k * (‖z₁ r - z₁ s‖ + ‖z₂ r - z₂ s‖) < k * (ε / (4 * k) + ε / (4 * k)) :=
    mul_lt_mul_of_pos_left (add_lt_add hd1 hd2) hk
  have hcancel : k * (ε / (4 * k) + ε / (4 * k)) = ε / 2 := by field_simp [hk.ne']; ring
  have htri := abs_add_le (V r (z₁ r) (z₂ r) - V r (z₁ s) (z₂ s))
    (V r (z₁ s) (z₂ s) - V s (z₁ s) (z₂ s))
  have hdiff : V r (z₁ r) (z₂ r) - V s (z₁ s) (z₂ s) =
      (V r (z₁ r) (z₂ r) - V r (z₁ s) (z₂ s)) + (V r (z₁ s) (z₂ s) - V s (z₁ s) (z₂ s)) := by
    ring
  rw [hdiff]
  linarith

private theorem exists_local_solution_on_box {P : CompetitivePatchParams} (hH1 : P.H1)
    {B : PositiveBox} (hinv : P.IsPositivelyInvariantOn B.toSet)
    (t₀ : ℝ) {x₀ : State} (hx₀ : x₀ ∈ B.toSet) :
    ∃ t' > t₀, ∃ w : ℝ → State,
      w t₀ = x₀ ∧ IsSolutionOn P (Set.Icc t₀ t') w ∧ ∀ s ∈ Set.Icc t₀ t', w s ∈ B.toSet := by
  obtain ⟨w, ⟨hw_init, hw_sol, _⟩, _⟩ := P.existsUnique_globalForwardSolution hH1 t₀
    (posOrthant_subset_nonnegOrthant (B.toSet_subset_posOrthant hx₀))
  refine ⟨t₀ + 1, lt_add_one t₀, w, hw_init,
    fun s hs ↦ (hw_sol s hs.1).mono Set.Icc_subset_Ici_self,
    fun s hs ↦ hinv t₀ x₀ hx₀ w hw_init hw_sol s hs.1⟩

private theorem exists_local_solution_in_open {P : CompetitivePatchParams} (hH1 : P.H1)
    {D U : Set State} (hD_sub : D ⊆ U) (hU_open : IsOpen U)
    (hD_inv : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → ∀ z : ℝ → State,
      IsSolutionOn P (Set.Icc t₁ t₂) z → z t₁ ∈ D →
      (∀ s ∈ Set.Icc t₁ t₂, z s ∈ U) → ∀ s ∈ Set.Icc t₁ t₂, z s ∈ D)
    (t₀ : ℝ) {x₀ : State} (hx₀ : x₀ ∈ D) :
    ∃ t' > t₀, ∃ w : ℝ → State,
      w t₀ = x₀ ∧ IsSolutionOn P (Set.Icc t₀ t') w ∧ ∀ s ∈ Set.Icc t₀ t', w s ∈ D := by
  let R : ℝ := ‖x₀‖ + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  obtain ⟨K, hK⟩ := P.exists_lipschitz_truncatedPatchField hH1 hR_pos.le
  let w : ℝ → State := ODE.nonautFlowGlobal (truncatedPatchField P R) t₀ x₀
  have hw_init : w t₀ = x₀ := ODE.nonautFlowGlobal_init _ _ _
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (truncatedPatchField P R s (w s)) s := fun s ↦
    ODE.hasDerivAt_nonautFlowGlobal (P.continuous_uncurry_truncatedPatchField hH1 R) hK t₀ x₀ s
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s).continuousAt
  have hV_open : IsOpen (w ⁻¹' (U ∩ Metric.ball 0 R)) :=
    (hU_open.inter Metric.isOpen_ball).preimage hw_cont
  have ht₀_mem : t₀ ∈ w ⁻¹' (U ∩ Metric.ball 0 R) := by
    refine ⟨hD_sub (hw_init ▸ hx₀), ?_⟩
    rw [Metric.mem_ball, dist_zero_right, hw_init]
    dsimp [R]; linarith
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open t₀ ht₀_mem
  let t' : ℝ := t₀ + δ / 2
  have ht'_gt : t₀ < t' := by dsimp [t']; linarith
  have hw_U : ∀ s ∈ Set.Icc t₀ t', w s ∈ U := fun s hs ↦ by
    have hdist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : s ≤ t₀ + δ / 2 := hs.2
      linarith
    exact (hδ_sub hdist).1
  have hw_sol : IsSolutionOn P (Set.Icc t₀ t') w := fun s hs ↦ by
    have hdist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : s ≤ t₀ + δ / 2 := hs.2
      linarith
    have hnorm : ‖w s‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using (hδ_sub hdist).2
    have hbdd : ∀ i, |w s i| ≤ R := fun i ↦
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (w s) i).trans hnorm.le
    have hd := (hw_deriv s).hasDerivWithinAt (s := Set.Icc t₀ t')
    rwa [truncatedPatchField_eq_patchField hbdd s] at hd
  exact ⟨t', ht'_gt, w, hw_init, hw_sol, hD_inv t₀ t' ht'_gt.le w hw_sol (hw_init ▸ hx₀) hw_U⟩

private theorem box_dini_Ici_to_Icc {P : CompetitivePatchParams} (hH1 : P.H1)
    {B : PositiveBox} (hinv : P.IsPositivelyInvariantOn B.toSet)
    {V : ℝ → State → State → ℝ} {c : ℝ} {t₁ t₂ : ℝ}
    (hV_dini : ∀ z₁ z₂ : ℝ → State,
      IsSolutionOn P (Set.Ici t₁) z₁ → IsSolutionOn P (Set.Ici t₁) z₂ →
      (∀ s ≥ t₁, z₁ s ∈ B.toSet) → (∀ s ≥ t₁, z₂ s ∈ B.toSet) →
      ∀ t > t₁, Real.upperRightDini (fun s ↦ V s (z₁ s) (z₂ s)) t ≤
        ((-c * V t (z₁ t) (z₂ t) : ℝ) : EReal))
    (ht₁₂ : t₁ < t₂) {z₁ z₂ : ℝ → State}
    (hz₁_sol : IsSolutionOn P (Set.Icc t₁ t₂) z₁)
    (hz₂_sol : IsSolutionOn P (Set.Icc t₁ t₂) z₂)
    (hz₁_mem : ∀ s ∈ Set.Icc t₁ t₂, z₁ s ∈ B.toSet)
    (hz₂_mem : ∀ s ∈ Set.Icc t₁ t₂, z₂ s ∈ B.toSet)
    {t : ℝ} (ht : t ∈ Set.Ioo t₁ t₂) :
    Real.upperRightDini (fun s ↦ V s (z₁ s) (z₂ s)) t ≤
      ((-c * V t (z₁ t) (z₂ t) : ℝ) : EReal) := by
  have hz₁_t₁ : z₁ t₁ ∈ B.toSet := hz₁_mem t₁ ⟨le_rfl, ht₁₂.le⟩
  have hz₂_t₁ : z₂ t₁ ∈ B.toSet := hz₂_mem t₁ ⟨le_rfl, ht₁₂.le⟩
  obtain ⟨w₁, ⟨hw₁_init, hw₁_sol, _⟩, _⟩ := P.existsUnique_globalForwardSolution hH1 t₁
    (posOrthant_subset_nonnegOrthant (B.toSet_subset_posOrthant hz₁_t₁))
  obtain ⟨w₂, ⟨hw₂_init, hw₂_sol, _⟩, _⟩ := P.existsUnique_globalForwardSolution hH1 t₁
    (posOrthant_subset_nonnegOrthant (B.toSet_subset_posOrthant hz₂_t₁))
  have hw₁_box : ∀ s ≥ t₁, w₁ s ∈ B.toSet := hinv t₁ (z₁ t₁) hz₁_t₁ w₁ hw₁_init hw₁_sol
  have hw₂_box : ∀ s ≥ t₁, w₂ s ∈ B.toSet := hinv t₁ (z₂ t₁) hz₂_t₁ w₂ hw₂_init hw₂_sol
  have hR_nn : 0 ≤ boxMaxRadius B := (boxMaxRadius_pos B).le
  have ht₁_mem : t₁ ∈ Set.Icc t₁ t₂ := ⟨le_rfl, ht₁₂.le⟩
  have heq₁ : EqOn z₁ w₁ (Set.Icc t₁ t₂) := by
    have h1 := P.eq_nonautFlow_of_isSolutionOn hH1 hR_nn ht₁_mem hz₁_sol
      (fun s hs ↦ abs_apply_le_boxMaxRadius (hz₁_mem s hs))
    have h2 := P.eq_nonautFlow_of_isSolutionOn hH1 hR_nn ht₁_mem
      (fun s hs ↦ (hw₁_sol s hs.1).mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ abs_apply_le_boxMaxRadius (hw₁_box s hs.1))
    rw [hw₁_init] at h2
    exact fun s hs ↦ (h1 hs).trans (h2 hs).symm
  have heq₂ : EqOn z₂ w₂ (Set.Icc t₁ t₂) := by
    have h1 := P.eq_nonautFlow_of_isSolutionOn hH1 hR_nn ht₁_mem hz₂_sol
      (fun s hs ↦ abs_apply_le_boxMaxRadius (hz₂_mem s hs))
    have h2 := P.eq_nonautFlow_of_isSolutionOn hH1 hR_nn ht₁_mem
      (fun s hs ↦ (hw₂_sol s hs.1).mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ abs_apply_le_boxMaxRadius (hw₂_box s hs.1))
    rw [hw₂_init] at h2
    exact fun s hs ↦ (h1 hs).trans (h2 hs).symm
  have hcongr : Real.upperRightDini (fun s ↦ V s (z₁ s) (z₂ s)) t =
      Real.upperRightDini (fun s ↦ V s (w₁ s) (w₂ s)) t := by
    refine Real.upperRightDini_congr ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
      have hs_mem : s ∈ Set.Icc t₁ t₂ := ⟨(ht.1.trans hs.1).le, hs.2.le⟩
      rw [heq₁ hs_mem, heq₂ hs_mem]
    · have ht_mem : t ∈ Set.Icc t₁ t₂ := ⟨ht.1.le, ht.2.le⟩
      rw [heq₁ ht_mem, heq₂ ht_mem]
  rw [hcongr]
  have ht_mem : t ∈ Set.Icc t₁ t₂ := ⟨ht.1.le, ht.2.le⟩
  have hVw : V t (z₁ t) (z₂ t) = V t (w₁ t) (w₂ t) := by rw [heq₁ ht_mem, heq₂ ht_mem]
  rw [hVw]
  exact hV_dini w₁ w₂ hw₁_sol hw₂_sol hw₁_box hw₂_box t ht.1

private theorem upperRightDini_lyapunov_shifted_le {S : Set ℝ}
    (hS_up : ∀ {a b : ℝ}, a ∈ S → a ≤ b → b ∈ S)
    {P : CompetitivePatchParams}
    {Ω D : Set State} (hΩ_sub : Ω ⊆ D)
    (hLocal : ∀ t : ℝ, ∀ x₀ ∈ Ω, ∃ t' > t, ∃ w : ℝ → State,
      w t = x₀ ∧ IsSolutionOn P (Set.Icc t t') w ∧ ∀ s ∈ Set.Icc t t', w s ∈ D)
    {V : ℝ → State → State → ℝ}
    (hV_cont : ∀ u ∈ D, ∀ v ∈ D, ContinuousOn (fun t ↦ V t u v) S)
    {k : ℝ} (hk : 0 < k)
    (hV_lip : ∀ t ∈ S, ∀ u₁ ∈ D, ∀ v₁ ∈ D, ∀ u₂ ∈ D, ∀ v₂ ∈ D,
      |V t u₁ v₁ - V t u₂ v₂| ≤ k * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    {c : ℝ}
    (hV_dini : ∀ t₁ t₂ : ℝ, t₁ ∈ S → t₁ < t₂ → ∀ w₁ w₂ : ℝ → State,
      IsSolutionOn P (Set.Icc t₁ t₂) w₁ → IsSolutionOn P (Set.Icc t₁ t₂) w₂ →
      (∀ s ∈ Set.Icc t₁ t₂, w₁ s ∈ D) → (∀ s ∈ Set.Icc t₁ t₂, w₂ s ∈ D) →
      ∀ t ∈ Set.Ioo t₁ t₂, Real.upperRightDini (fun s ↦ V s (w₁ s) (w₂ s)) t ≤
        ((-c * V t (w₁ t) (w₂ t) : ℝ) : EReal))
    {t₀ τ₁ τ₂ : ℝ} (ht₀ : t₀ ∈ S) {z₁ z₂ : ℝ → State}
    (hz₁_sol : ∀ s ≥ t₀, HasDerivWithinAt z₁ (patchField P (s + τ₁) (z₁ s)) (Set.Ici t₀) s)
    (hz₂_sol : ∀ s ≥ t₀, HasDerivWithinAt z₂ (patchField P (s + τ₂) (z₂ s)) (Set.Ici t₀) s)
    (hz₁_mem : ∀ s ≥ t₀, z₁ s ∈ Ω) (hz₂_mem : ∀ s ≥ t₀, z₂ s ∈ Ω)
    {t : ℝ} (ht : t₀ < t) :
    Real.upperRightDini (fun s ↦ V s (z₁ s) (z₂ s)) t ≤
      ((-c * V t (z₁ t) (z₂ t) +
        k * (‖patchField P (t + τ₁) (z₁ t) - patchField P t (z₁ t)‖ +
             ‖patchField P (t + τ₂) (z₂ t) - patchField P t (z₂ t)‖) : ℝ) : EReal) := by
  have htS : t ∈ S := hS_up ht₀ ht.le
  obtain ⟨t₁', ht₁', w₁, hw₁_init, hw₁_sol, hw₁_D⟩ := hLocal t (z₁ t) (hz₁_mem t ht.le)
  obtain ⟨t₂', ht₂', w₂, hw₂_init, hw₂_sol, hw₂_D⟩ := hLocal t (z₂ t) (hz₂_mem t ht.le)
  let t' : ℝ := min t₁' t₂'
  have ht' : t < t' := lt_min ht₁' ht₂'
  have hw₁_sol' : IsSolutionOn P (Set.Icc t t') w₁ :=
    fun s hs ↦ (hw₁_sol s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).mono
      (Set.Icc_subset_Icc_right (min_le_left _ _))
  have hw₂_sol' : IsSolutionOn P (Set.Icc t t') w₂ :=
    fun s hs ↦ (hw₂_sol s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).mono
      (Set.Icc_subset_Icc_right (min_le_right _ _))
  have hw₁_D' : ∀ s ∈ Set.Icc t t', w₁ s ∈ D :=
    fun s hs ↦ hw₁_D s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hw₂_D' : ∀ s ∈ Set.Icc t t', w₂ s ∈ D :=
    fun s hs ↦ hw₂_D s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  let φW : ℝ → ℝ := fun s ↦ V s (w₁ s) (w₂ s)
  have hIcc_S : Set.Icc t t' ⊆ S := fun _ hs ↦ hS_up htS hs.1
  have hφW_cont : ContinuousOn φW (Set.Icc t t') :=
    continuousOn_lyapunov_comp_timeDep hIcc_S hV_cont hk hV_lip
      (fun s hs ↦ (hw₁_sol' s hs).continuousWithinAt)
      (fun s hs ↦ (hw₂_sol' s hs).continuousWithinAt)
      hw₁_D' hw₂_D'
  have hφW_exp : ∀ y ∈ Set.Icc t t', φW y ≤ φW t * Real.exp (-c * (y - t)) :=
    exp_mul_le_of_upperRightDini_le_Icc hφW_cont
      (hV_dini t t' htS ht' w₁ w₂ hw₁_sol' hw₂_sol' hw₁_D' hw₂_D')
  have hφW_t_eq : φW t = V t (z₁ t) (z₂ t) := by simp [φW, hw₁_init, hw₂_init]
  let R_rhs : ℝ := -c * V t (z₁ t) (z₂ t) +
    k * (‖patchField P (t + τ₁) (z₁ t) - patchField P t (z₁ t)‖ +
         ‖patchField P (t + τ₂) (z₂ t) - patchField P t (z₂ t)‖)
  have hw₁_slope : Tendsto (slope w₁ t) (𝓝[>] t) (𝓝 (patchField P t (z₁ t))) := by
    have hd : HasDerivWithinAt w₁ (patchField P t (z₁ t)) (Set.Ioo t t') t := by
      simpa [hw₁_init] using (hw₁_sol' t ⟨le_rfl, ht'.le⟩).mono Set.Ioo_subset_Icc_self
    have hst := hasDerivWithinAt_iff_tendsto_slope.mp hd
    have hnh : 𝓝[Set.Ioo t t' \ {t}] t = 𝓝[>] t := by
      rw [Set.sdiff_singleton_eq_self (by simp : t ∉ Set.Ioo t t')]
      exact nhdsWithin_Ioo_eq_nhdsGT ht'
    rwa [hnh] at hst
  have hw₂_slope : Tendsto (slope w₂ t) (𝓝[>] t) (𝓝 (patchField P t (z₂ t))) := by
    have hd : HasDerivWithinAt w₂ (patchField P t (z₂ t)) (Set.Ioo t t') t := by
      simpa [hw₂_init] using (hw₂_sol' t ⟨le_rfl, ht'.le⟩).mono Set.Ioo_subset_Icc_self
    have hst := hasDerivWithinAt_iff_tendsto_slope.mp hd
    have hnh : 𝓝[Set.Ioo t t' \ {t}] t = 𝓝[>] t := by
      rw [Set.sdiff_singleton_eq_self (by simp : t ∉ Set.Ioo t t')]
      exact nhdsWithin_Ioo_eq_nhdsGT ht'
    rwa [hnh] at hst
  have hz₁_slope : Tendsto (slope z₁ t) (𝓝[>] t) (𝓝 (patchField P (t + τ₁) (z₁ t))) :=
    (hasDerivAt_iff_tendsto_slope.mp ((hz₁_sol t ht.le).hasDerivAt (Ici_mem_nhds ht))).mono_left
      (nhdsWithin_mono t fun _ hy ↦ ne_of_gt hy)
  have hz₂_slope : Tendsto (slope z₂ t) (𝓝[>] t) (𝓝 (patchField P (t + τ₂) (z₂ t))) :=
    (hasDerivAt_iff_tendsto_slope.mp ((hz₂_sol t ht.le).hasDerivAt (Ici_mem_nhds ht))).mono_left
      (nhdsWithin_mono t fun _ hy ↦ ne_of_gt hy)
  have hexp_slope : Tendsto (slope (fun s ↦ Real.exp (-c * (s - t))) t) (𝓝[>] t) (𝓝 (-c)) := by
    have hd : HasDerivAt (fun s ↦ Real.exp (-c * (s - t))) (-c) t := by
      simpa using (((hasDerivAt_id t).sub_const t).const_mul (-c)).exp
    exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono t fun _ hy ↦ ne_of_gt hy)
  let rhsFn : ℝ → ℝ := fun y ↦
    k * (‖slope z₁ t y - slope w₁ t y‖ + ‖slope z₂ t y - slope w₂ t y‖) +
      φW t * slope (fun s ↦ Real.exp (-c * (s - t))) t y
  have hrhs_lim : Tendsto rhsFn (𝓝[>] t) (𝓝 R_rhs) := by
    convert (((hz₁_slope.sub hw₁_slope).norm.add (hz₂_slope.sub hw₂_slope).norm).const_mul k).add
      (hexp_slope.const_mul (φW t)) using 2
    dsimp [R_rhs]; rw [hφW_t_eq]; ring
  refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
  induction z using EReal.rec with
  | bot => exact absurd hz (not_lt_of_ge bot_le)
  | top => exact le_top
  | coe r =>
    have hev_rhs : ∀ᶠ y in 𝓝[>] t, rhsFn y < r :=
      hrhs_lim.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hz))
    rw [Real.upperRightDini_def]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT ht', hev_rhs] with
      y (hy : t < y) hy_Ioc hy_rhs
    refine EReal.coe_le_coe_iff.mpr ?_
    have hy_sub : 0 < y - t := sub_pos.mpr hy
    have hyS : y ∈ S := hS_up htS hy.le
    have hy_Icc : y ∈ Set.Icc t t' := ⟨hy.le, hy_Ioc.2⟩
    have hslope_split : slope (fun s ↦ V s (z₁ s) (z₂ s)) t y =
        (V y (z₁ y) (z₂ y) - V y (w₁ y) (w₂ y)) / (y - t) + slope φW t y := by
      simp only [slope_def_field, φW, hw₁_init, hw₂_init]; field_simp [hy_sub.ne']; ring
    have hV_diff : V y (z₁ y) (z₂ y) - V y (w₁ y) (w₂ y) ≤
        k * (‖z₁ y - w₁ y‖ + ‖z₂ y - w₂ y‖) :=
      (le_abs_self _).trans (hV_lip y hyS (z₁ y) (hΩ_sub (hz₁_mem y (ht.le.trans hy.le)))
        (z₂ y) (hΩ_sub (hz₂_mem y (ht.le.trans hy.le)))
        (w₁ y) (hw₁_D' y hy_Icc) (w₂ y) (hw₂_D' y hy_Icc))
    have hnorm1 : ‖z₁ y - w₁ y‖ / (y - t) = ‖slope z₁ t y - slope w₁ t y‖ := by
      have heq : slope z₁ t y - slope w₁ t y = (y - t)⁻¹ • (z₁ y - w₁ y) := by
        simp only [slope, vsub_eq_sub, hw₁_init]; rw [← smul_sub]; congr 1; abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_sub), div_eq_inv_mul]
    have hnorm2 : ‖z₂ y - w₂ y‖ / (y - t) = ‖slope z₂ t y - slope w₂ t y‖ := by
      have heq : slope z₂ t y - slope w₂ t y = (y - t)⁻¹ • (z₂ y - w₂ y) := by
        simp only [slope, vsub_eq_sub, hw₂_init]; rw [← smul_sub]; congr 1; abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_sub), div_eq_inv_mul]
    have hterm1 : (V y (z₁ y) (z₂ y) - V y (w₁ y) (w₂ y)) / (y - t) ≤
        k * (‖slope z₁ t y - slope w₁ t y‖ + ‖slope z₂ t y - slope w₂ t y‖) := by
      calc
        (V y (z₁ y) (z₂ y) - V y (w₁ y) (w₂ y)) / (y - t)
            ≤ (k * (‖z₁ y - w₁ y‖ + ‖z₂ y - w₂ y‖)) / (y - t) :=
              div_le_div_of_nonneg_right hV_diff hy_sub.le
        _ = k * (‖slope z₁ t y - slope w₁ t y‖ + ‖slope z₂ t y - slope w₂ t y‖) := by
              rw [← hnorm1, ← hnorm2]; ring
    have hterm2 : slope φW t y ≤ φW t * slope (fun s ↦ Real.exp (-c * (s - t))) t y := by
      simp only [slope_def_field, sub_self, mul_zero, Real.exp_zero]
      have hdiv : (φW y - φW t) / (y - t) ≤
          (φW t * Real.exp (-c * (y - t)) - φW t) / (y - t) :=
        div_le_div_of_nonneg_right (sub_le_sub_right (hφW_exp y hy_Icc) _) hy_sub.le
      linarith [show (φW t * Real.exp (-c * (y - t)) - φW t) / (y - t) =
        φW t * ((Real.exp (-c * (y - t)) - 1) / (y - t)) by ring]
    dsimp [rhsFn] at hy_rhs; linarith

private theorem yoshizawa_limit_isGlobalSolution {P : CompetitivePatchParams} (hH1 : P.H1)
    {Ω : Set State} {RΩ : ℝ} (hRΩ : 0 < RΩ) (hΩ_bdd : ∀ z ∈ Ω, ∀ i : Fin 4, |z i| ≤ RΩ)
    {tRef : ℝ} {τ : ℕ → ℝ} (hτ_ge : ∀ n : ℕ, (n : ℝ) + tRef ≤ τ n)
    (hτ_ap : ∀ n : ℕ, IsCommonAlmostPeriod P (1 / ((n : ℝ) + 1)) (τ n))
    {zSeq : ℕ → ℝ → State} {zStar : ℝ → State}
    (hzSeq_mem : ∀ n : ℕ, ∀ t ≥ tRef - τ n, zSeq n t ∈ Ω)
    (hzSeq_sol : ∀ n : ℕ, ∀ t ≥ tRef - τ n,
      HasDerivWithinAt (zSeq n) (patchField P (t + τ n) (zSeq n t)) (Set.Ici (tRef - τ n)) t)
    (hzStar_unif : ∀ T : ℕ, TendstoUniformlyOn zSeq zStar atTop (Set.Ici (-(T : ℝ))))
    (hzStar_mem : ∀ t : ℝ, zStar t ∈ Ω) (hzStar_cont : Continuous zStar) :
    IsGlobalSolution P zStar := by
  intro t
  obtain ⟨T, hT⟩ := exists_nat_ge (-t + 3)
  let LΩ : ℝ := 3 * RΩ + 2 * RΩ * RΩ
  have hLΩ_pos : 0 < LΩ := by dsimp [LΩ]; positivity
  obtain ⟨K, hK_nn, hK_lip⟩ := P.exists_lipschitz_on_box hH1 hRΩ.le
  have hcont_rhs : Continuous (fun s ↦ patchField P s (zStar s)) :=
    (P.continuous_uncurry_patchField hH1).comp (continuous_id.prodMk hzStar_cont)
  have hint_eq : ∀ r ∈ Set.Icc (t - 1) (t + 1),
      zStar r = zStar (t - 1) + ∫ s in (t - 1)..r, patchField P s (zStar s) := by
    intro r hr
    have hn_cont : ∀ n ≥ T, ContinuousOn (zSeq n) (Set.Icc (t - 1) r) := by
      intro n hn s hs
      have hsn : tRef - τ n ≤ s := by
        have hTn : (T : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith [hτ_ge n, hs.1]
      exact (hzSeq_sol n s hsn).continuousWithinAt.mono fun x hx ↦ by
        simp only [Set.mem_Ici]
        have hTn : (T : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith [hτ_ge n, hx.1]
    have hlim_rhs : Tendsto (fun n ↦ zSeq n (t - 1) +
        ∫ s in (t - 1)..r, patchField P (s + τ n) (zSeq n s))
        atTop (𝓝 (zStar (t - 1) + ∫ s in (t - 1)..r, patchField P s (zStar s))) := by
      refine ((hzStar_unif T).tendsto_at (by simp only [Set.mem_Ici]; linarith)).add ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ_u : ℝ := (ε / 4) / (2 * (K + 1))
      obtain ⟨N₁, hN₁⟩ :=
        exists_nat_one_div_lt (by positivity : 0 < (ε / 4) / (2 * (LΩ + 1)))
      have hunif_sub :=
        Metric.tendstoUniformlyOn_iff.mp (hzStar_unif T) δ_u (by dsimp [δ_u]; positivity)
      filter_upwards [eventually_ge_atTop (max T N₁), hunif_sub] with n hn hunif_n
      have hnT : T ≤ n := (le_max_left T N₁).trans hn
      have hnN1 : N₁ ≤ n := (le_max_right T N₁).trans hn
      rw [dist_eq_norm, ← intervalIntegral.integral_sub]
      · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 4)
            fun s hs ↦ ?_).trans_lt ?_
        · rw [Set.uIoc_of_le hr.1] at hs
          have hs_T : s ∈ Set.Ici (-(T : ℝ)) := by simp only [Set.mem_Ici]; linarith [hs.1]
          have hs_τn : tRef - τ n ≤ s := by
            have hTn : (T : ℝ) ≤ n := Nat.cast_le.mpr hnT
            linarith [hτ_ge n, hs.1]
          have htri : ‖patchField P (s + τ n) (zSeq n s) - patchField P s (zStar s)‖ ≤
              ‖patchField P (s + τ n) (zSeq n s) - patchField P s (zSeq n s)‖ +
              ‖patchField P s (zSeq n s) - patchField P s (zStar s)‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le
              (patchField P (s + τ n) (zSeq n s) - patchField P s (zSeq n s))
              (patchField P s (zSeq n s) - patchField P s (zStar s))
          have hp1 := patchField_sub_add_norm_le_of_bound hRΩ.le
            (by positivity) (hτ_ap n) (hΩ_bdd _ (hzSeq_mem n s hs_τn)) (t := s)
          have hp2 := hK_lip s (zSeq n s) (zStar s)
            (hΩ_bdd _ (hzSeq_mem n s hs_τn)) (hΩ_bdd _ (hzStar_mem s))
          have hnorm_n : ‖zSeq n s - zStar s‖ < δ_u := by
            rw [← dist_eq_norm, dist_comm]; exact hunif_n s hs_T
          have h1_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity)
              (by have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN1; linarith)
          have hb1 : LΩ * (1 / ((n : ℝ) + 1)) ≤ ε / 8 := by
            have hmul := mul_le_mul_of_nonneg_left (h1_le.trans hN₁.le) hLΩ_pos.le
            have hbound := mul_div_two_mul_add_one_le hLΩ_pos.le (by positivity : 0 ≤ ε / 4)
            linarith
          have hb2 : K * ‖zSeq n s - zStar s‖ ≤ ε / 8 := by
            have hmul := mul_le_mul_of_nonneg_left hnorm_n.le hK_nn
            have hbound := mul_div_two_mul_add_one_le hK_nn (by positivity : 0 ≤ ε / 4)
            dsimp [δ_u] at hmul; linarith
          dsimp [LΩ] at hb1 ⊢; linarith
        · have habs : |r - (t - 1)| ≤ 2 := by
            rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]
          nlinarith
      · refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hr.1]
        exact (P.continuous_uncurry_patchField hH1).continuousOn.comp
          ((continuousOn_id.add continuousOn_const).prodMk (hn_cont n hnT))
          (fun _ _ ↦ Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_univ _⟩)
      · exact hcont_rhs.intervalIntegrable (t - 1) r
    have hev_ftc : ∀ᶠ n in atTop,
        zSeq n r = zSeq n (t - 1) + ∫ s in (t - 1)..r, patchField P (s + τ n) (zSeq n s) := by
      filter_upwards [eventually_ge_atTop T] with n hn
      have h_int : IntervalIntegrable
          (fun s ↦ patchField P (s + τ n) (zSeq n s)) volume (t - 1) r := by
        refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hr.1]
        exact (P.continuous_uncurry_patchField hH1).continuousOn.comp
          ((continuousOn_id.add continuousOn_const).prodMk (hn_cont n hn))
          (fun _ _ ↦ Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_univ _⟩)
      have h_deriv : ∀ x ∈ Set.uIcc (t - 1) r,
          HasDerivAt (zSeq n) (patchField P (x + τ n) (zSeq n x)) x := by
        intro x hx; rw [Set.uIcc_of_le hr.1] at hx
        have hxn : tRef - τ n < x := by
          have hTn : (T : ℝ) ≤ n := Nat.cast_le.mpr hn
          linarith [hτ_ge n, hx.1]
        exact (hzSeq_sol n x hxn.le).hasDerivAt (Ici_mem_nhds hxn)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int, add_sub_cancel]
    exact tendsto_nhds_unique
      ((hzStar_unif T).tendsto_at (by simp only [Set.mem_Ici]; linarith [hr.1]))
      (hlim_rhs.congr' (hev_ftc.mono fun _ h ↦ h.symm))
  have hprim : HasDerivAt (fun r ↦ zStar (t - 1) + ∫ s in (t - 1)..r, patchField P s (zStar s))
      (patchField P t (zStar t)) t := by
    simpa using (hcont_rhs.integral_hasStrictDerivAt (t - 1) t).hasDerivAt.const_add (zStar (t - 1))
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)] with r hr
  exact hint_eq r hr

private theorem yoshizawa_limit_isAlmostPeriodic {S : Set ℝ}
    (hS_up : ∀ {a b : ℝ}, a ∈ S → a ≤ b → b ∈ S)
    {P : CompetitivePatchParams} (hH1 : P.H1)
    {Ω D : Set State} (hΩ_sub : Ω ⊆ D)
    {RΩ : ℝ} (hRΩ : 0 < RΩ) (hΩ_bdd : ∀ z ∈ Ω, ∀ i : Fin 4, |z i| ≤ RΩ)
    (hLocal : ∀ t : ℝ, ∀ x₀ ∈ Ω, ∃ t' > t, ∃ w : ℝ → State,
      w t = x₀ ∧ IsSolutionOn P (Set.Icc t t') w ∧ ∀ s ∈ Set.Icc t t', w s ∈ D)
    {V : ℝ → State → State → ℝ}
    (hV_cont : ∀ u ∈ D, ∀ v ∈ D, ContinuousOn (fun t ↦ V t u v) S)
    {a : ℝ → ℝ} (ha_mono : StrictMono a) (ha_zero : a 0 = 0)
    (hV_low : ∀ t ∈ S, ∀ u ∈ D, ∀ v ∈ D, a ‖u - v‖ ≤ V t u v)
    {k : ℝ} (hk : 0 < k)
    (hV_lip : ∀ t ∈ S, ∀ u₁ ∈ D, ∀ v₁ ∈ D, ∀ u₂ ∈ D, ∀ v₂ ∈ D,
      |V t u₁ v₁ - V t u₂ v₂| ≤ k * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    {c : ℝ} (hc : 0 < c)
    (hV_dini : ∀ t₁ t₂ : ℝ, t₁ ∈ S → t₁ < t₂ → ∀ z₁ z₂ : ℝ → State,
      IsSolutionOn P (Set.Icc t₁ t₂) z₁ → IsSolutionOn P (Set.Icc t₁ t₂) z₂ →
      (∀ s ∈ Set.Icc t₁ t₂, z₁ s ∈ D) → (∀ s ∈ Set.Icc t₁ t₂, z₂ s ∈ D) →
      ∀ t ∈ Set.Ioo t₁ t₂, Real.upperRightDini (fun s ↦ V s (z₁ s) (z₂ s)) t ≤
        ((-c * V t (z₁ t) (z₂ t) : ℝ) : EReal))
    {MV : ℝ} (hMV_pos : 0 < MV)
    (hV_le_MV : ∀ t ∈ S, ∀ u ∈ Ω, ∀ v ∈ Ω, V t u v ≤ MV)
    {tRef : ℝ} (htRef : 0 ≤ tRef)
    {zRef : ℝ → State} (hzRef_mem : ∀ t ≥ tRef, zRef t ∈ Ω)
    (hzRef_sol : IsSolutionOn P (Set.Ici tRef) zRef)
    {τ : ℕ → ℝ} (hτ_ge : ∀ n : ℕ, (n : ℝ) + tRef ≤ τ n)
    {zSeq : ℕ → ℝ → State} (hzSeq_eq : ∀ n t, tRef ≤ t + τ n → zSeq n t = zRef (t + τ n))
    {zStar : ℝ → State}
    (hzStar_unif : ∀ T : ℕ, TendstoUniformlyOn zSeq zStar atTop (Set.Ici (-(T : ℝ))))
    (hzStar_cont : Continuous zStar)
    (hS_nonneg : Set.Ici (0 : ℝ) ⊆ S) :
    IsAlmostPeriodic zStar := by
  refine ⟨hzStar_cont, fun ε hε ↦ ?_⟩
  let CB : ℝ := k * (3 * RΩ + 2 * RΩ * RΩ)
  have hCB_pos : 0 < CB := by dsimp [CB]; positivity
  let η : ℝ := a ε / 2
  have hη_pos : 0 < η := half_pos (ha_zero ▸ ha_mono hε)
  let δP : ℝ := (c * η) / (2 * (CB + 1))
  have hδP_pos : 0 < δP := div_pos (mul_pos hc hη_pos) (by positivity)
  refine (isRelativelyDense_isCommonAlmostPeriod hH1 hδP_pos).mono fun σ hσ_ap t ↦ ?_
  let L : ℝ := max 0 ((Real.log (MV / (η / 2)) + 1) / c)
  have hL_nn : 0 ≤ L := le_max_left _ _
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (-t + L) (-(t + σ) + L) + 1)
  have hnorm_n : ∀ n ≥ N₀, ‖zRef (t + τ n + σ) - zRef (t + τ n)‖ < ε := by
    intro n hn
    have hτn_ge : max (-t + L) (-(t + σ) + L) + 1 + tRef ≤ τ n := by
      have hN₀n : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith [hN₀, hτ_ge n]
    let s₁ : ℝ := t + τ n
    let s₀ : ℝ := s₁ - L
    have hs₀_ge : tRef ≤ s₀ := by
      dsimp [s₀, s₁]; linarith [le_max_left (-t + L) (-(t + σ) + L)]
    have hs₀_σ_ge : tRef ≤ s₀ + σ := by
      dsimp [s₀, s₁]; linarith [le_max_right (-t + L) (-(t + σ) + L)]
    have hs₀_nn : 0 ≤ s₀ := htRef.trans hs₀_ge
    have hs₀S : s₀ ∈ S := hS_nonneg hs₀_nn
    let u₁ : ℝ → State := fun r ↦ zRef (r + σ)
    let u₂ : ℝ → State := zRef
    have hu₁_sol : ∀ s ≥ s₀,
        HasDerivWithinAt u₁ (patchField P (s + σ) (u₁ s)) (Set.Ici s₀) s := by
      intro s hs
      have hadd : HasDerivWithinAt (fun r ↦ r + σ) 1 (Set.Ici s₀) s := by
        simpa using ((hasDerivAt_id s).add_const σ).hasDerivWithinAt
      have hsc := HasDerivWithinAt.scomp s
        (hzRef_sol (s + σ) (by simp only [Set.mem_Ici]; linarith))
        hadd (fun r hr ↦ by simp only [Set.mem_Ici] at hr ⊢; linarith)
      simpa only [Function.comp_def, one_smul] using hsc
    have hu₂_sol : ∀ s ≥ s₀,
        HasDerivWithinAt u₂ (patchField P (s + 0) (u₂ s)) (Set.Ici s₀) s := fun s hs ↦ by
      simpa only [add_zero] using (hzRef_sol s (hs₀_ge.trans hs)).mono
        (Set.Ici_subset_Ici.mpr hs₀_ge)
    have hdini_σ : ∀ s > s₀,
        Real.upperRightDini (fun r ↦ V r (u₁ r) (u₂ r)) s ≤
          ((-c * V s (u₁ s) (u₂ s) + CB * δP : ℝ) : EReal) := by
      intro s hs
      have hup := upperRightDini_lyapunov_shifted_le hS_up hΩ_sub hLocal hV_cont hk hV_lip hV_dini
        hs₀S (τ₁ := σ) (τ₂ := 0) (z₁ := u₁) (z₂ := u₂)
        hu₁_sol hu₂_sol (fun r hr ↦ hzRef_mem _ (by linarith))
        (fun r hr ↦ hzRef_mem _ (hs₀_ge.trans hr)) hs
      refine hup.trans (EReal.coe_le_coe_iff.mpr ?_)
      have hp1 := patchField_sub_add_norm_le_of_bound hRΩ.le hδP_pos.le hσ_ap
        (hΩ_bdd _ (hzRef_mem (s + σ) (by linarith))) (t := s)
      have hp2 : ‖patchField P (s + 0) (u₂ s) - patchField P s (u₂ s)‖ = 0 := by simp
      have hmul_k := mul_le_mul_of_nonneg_left (add_le_add hp1 hp2.le) hk.le
      dsimp [u₁, u₂, CB] at hmul_k ⊢
      linarith [show k * ((3 * RΩ + 2 * RΩ * RΩ) * δP + 0) =
        k * (3 * RΩ + 2 * RΩ * RΩ) * δP by ring]
    have hs₁_ge : s₀ ≤ s₁ := by dsimp [s₀]; linarith [hL_nn]
    have hV_σ := exp_mul_le_of_upperRightDini_le_add hc (by positivity : 0 ≤ CB * δP)
      (continuousOn_lyapunov_comp_timeDep (fun _ hs ↦ hS_up hs₀S hs) hV_cont hk hV_lip
        (fun s hs ↦ (hu₁_sol s hs).continuousWithinAt)
        (fun s hs ↦ (hu₂_sol s hs).continuousWithinAt)
        (fun s hs ↦ hΩ_sub (hzRef_mem _ (by linarith [hs₀_σ_ge, show s₀ ≤ s from hs])))
        (fun s hs ↦ hΩ_sub (hzRef_mem _ (hs₀_ge.trans hs))))
      hdini_σ s₁ hs₁_ge
    have hexp_le : Real.exp (-c * (s₁ - s₀)) ≤ (η / 2) / MV :=
      (exp_neg_mul_lt_of_ge_log_div hc (half_pos hη_pos) hMV_pos
        (by have := le_max_right 0 ((Real.log (MV / (η / 2)) + 1) / c); dsimp [s₀, L]; linarith)).le
    have hterm1 : V s₀ (u₁ s₀) (u₂ s₀) * Real.exp (-c * (s₁ - s₀)) ≤ η / 2 := by
      calc
        V s₀ (u₁ s₀) (u₂ s₀) * Real.exp (-c * (s₁ - s₀))
            ≤ MV * ((η / 2) / MV) :=
              mul_le_mul
                (hV_le_MV s₀ hs₀S _ (hzRef_mem _ hs₀_σ_ge) _ (hzRef_mem _ hs₀_ge))
                hexp_le (Real.exp_pos _).le hMV_pos.le
        _ = η / 2 := mul_div_cancel₀ _ hMV_pos.ne'
    have hterm2 : (CB * δP) / c ≤ η / 2 := by
      have h1 := mul_div_two_mul_add_one_le hCB_pos.le (mul_nonneg hc.le hη_pos.le)
      have heq : (CB * δP) / c = (CB * ((c * η) / (2 * (CB + 1)))) / c := rfl
      rw [heq, div_le_iff₀ hc]
      nlinarith [show η / 2 * c = (c * η) / 2 by ring]
    by_contra hgt; push Not at hgt
    have hs₁_ge_ref : tRef ≤ s₁ := hs₀_ge.trans hs₁_ge
    have hs₁_nn : 0 ≤ s₁ := hs₀_nn.trans hs₁_ge
    have hle : a ε ≤ V s₁ (zRef (s₁ + σ)) (zRef s₁) :=
      (ha_mono.monotone hgt).trans
        (hV_low s₁ (hS_nonneg hs₁_nn) _ (hΩ_sub (hzRef_mem _ (by linarith))) _
          (hΩ_sub (hzRef_mem _ hs₁_ge_ref)))
    have haε_pos : 0 < a ε := ha_zero ▸ ha_mono hε
    dsimp [u₁, u₂, s₁, η] at hV_σ hterm1 hterm2; linarith
  obtain ⟨T, hT⟩ := exists_nat_ge (max (-t) (-(t + σ)) + 1)
  have hlim1 : Tendsto (fun n ↦ zRef (t + τ n + σ)) atTop (𝓝 (zStar (t + σ))) := by
    have hev : ∀ᶠ n in atTop, zRef (t + τ n + σ) = zSeq n (t + σ) := by
      filter_upwards [eventually_ge_atTop T] with n hn
      have hge : tRef ≤ (t + σ) + τ n := by
        have hTn : (T : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith [hT, hτ_ge n, le_max_right (-t) (-(t + σ))]
      rw [hzSeq_eq n (t + σ) hge, show t + τ n + σ = (t + σ) + τ n by ring]
    have htnd := (hzStar_unif T).tendsto_at
      (show t + σ ∈ Set.Ici (-(T : ℝ)) by
        simp only [Set.mem_Ici]; linarith [le_max_right (-t) (-(t + σ))])
    exact htnd.congr' (hev.mono fun _ h ↦ h.symm)
  have hlim2 : Tendsto (fun n ↦ zRef (t + τ n)) atTop (𝓝 (zStar t)) := by
    have hev : ∀ᶠ n in atTop, zRef (t + τ n) = zSeq n t := by
      filter_upwards [eventually_ge_atTop T] with n hn
      have hge : tRef ≤ t + τ n := by
        have hTn : (T : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith [hT, hτ_ge n, le_max_left (-t) (-(t + σ))]
      rw [hzSeq_eq n t hge]
    have htnd := (hzStar_unif T).tendsto_at
      (show t ∈ Set.Ici (-(T : ℝ)) by
        simp only [Set.mem_Ici]; linarith [le_max_left (-t) (-(t + σ))])
    exact htnd.congr' (hev.mono fun _ h ↦ h.symm)
  rw [dist_eq_norm]
  exact le_of_tendsto (hlim1.sub hlim2).norm
    (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ (hnorm_n n hn).le⟩)

private theorem yoshizawa_core {S : Set ℝ}
    (hS_up : ∀ {a b : ℝ}, a ∈ S → a ≤ b → b ∈ S) (hS_nonneg : Set.Ici (0 : ℝ) ⊆ S)
    {P : CompetitivePatchParams} (hH1 : P.H1)
    {Ω D : Set State} (hΩ_compact : IsCompact Ω) (hΩ_sub : Ω ⊆ D)
    {RΩ : ℝ} (hRΩ : 0 < RΩ) (hΩ_bdd : ∀ z ∈ Ω, ∀ i : Fin 4, |z i| ≤ RΩ)
    (hLocal : ∀ t : ℝ, ∀ x₀ ∈ Ω, ∃ t' > t, ∃ w : ℝ → State,
      w t = x₀ ∧ IsSolutionOn P (Set.Icc t t') w ∧ ∀ s ∈ Set.Icc t t', w s ∈ D)
    {tRef : ℝ} (htRef : 0 ≤ tRef)
    {zRef : ℝ → State}
    (hzRef_mem : ∀ t ≥ tRef, zRef t ∈ Ω)
    (hzRef_sol : IsSolutionOn P (Set.Ici tRef) zRef)
    (V : ℝ → State → State → ℝ)
    (hV_cont : ∀ u ∈ D, ∀ v ∈ D, ContinuousOn (fun t ↦ V t u v) S)
    {a b : ℝ → ℝ} (ha_mono : StrictMono a) (ha_zero : a 0 = 0)
    (hb_mono : StrictMono b) (hb_zero : b 0 = 0)
    (hV_ab : ∀ t ∈ S, ∀ u ∈ D, ∀ v ∈ D, a ‖u - v‖ ≤ V t u v ∧ V t u v ≤ b ‖u - v‖)
    {k : ℝ} (hk : 0 < k)
    (hV_k : ∀ t ∈ S, ∀ u₁ ∈ D, ∀ v₁ ∈ D, ∀ u₂ ∈ D, ∀ v₂ ∈ D,
      |V t u₁ v₁ - V t u₂ v₂| ≤ k * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    {c : ℝ} (hc : 0 < c)
    (hV_c : ∀ t₁ t₂ : ℝ, t₁ ∈ S → t₁ < t₂ → ∀ z₁ z₂ : ℝ → State,
      IsSolutionOn P (Set.Icc t₁ t₂) z₁ → IsSolutionOn P (Set.Icc t₁ t₂) z₂ →
      (∀ s ∈ Set.Icc t₁ t₂, z₁ s ∈ D) → (∀ s ∈ Set.Icc t₁ t₂, z₂ s ∈ D) →
      ∀ t ∈ Set.Ioo t₁ t₂, Real.upperRightDini (fun s ↦ V s (z₁ s) (z₂ s)) t ≤
        ((-c * V t (z₁ t) (z₂ t) : ℝ) : EReal)) :
    ∃ zStar : ℝ → State,
      (IsGlobalSolution P zStar ∧
        (∀ t : ℝ, zStar t ∈ Ω) ∧
        IsAlmostPeriodic zStar ∧
        (∀ {t₁ t₂ : ℝ}, t₁ ∈ S → t₁ ≤ t₂ → ∀ {z : ℝ → State},
          IsSolutionOn P (Set.Icc t₁ t₂) z → (∀ s ∈ Set.Icc t₁ t₂, z s ∈ D) →
          a ‖z t₂ - zStar t₂‖ ≤ b ‖z t₁ - zStar t₁‖ * Real.exp (-c * (t₂ - t₁)))) ∧
      (∀ z₂ : ℝ → State,
        IsGlobalSolution P z₂ → (∀ t : ℝ, z₂ t ∈ D) → IsAlmostPeriodic z₂ → z₂ = zStar) ∧
      (∀ z₂ : ℝ → State,
        IsGlobalSolution P z₂ → (∀ t : ℝ, z₂ t ∈ D) →
        (∃ M : ℝ, ∀ t : ℝ, ‖z₂ t‖ ≤ M) →
        (∀ t L₀ : ℝ, ∃ L ≥ L₀, t - L ∈ S) → z₂ = zStar) := by
  let CB : ℝ := k * (3 * RΩ + 2 * RΩ * RΩ)
  have hCB_pos : 0 < CB := by dsimp [CB]; positivity
  let MV : ℝ := max (b (2 * RΩ)) 1
  have hMV_pos : 0 < MV := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnorm_Ω_le : ∀ z ∈ Ω, ‖z‖ ≤ RΩ := fun z hz ↦
    (pi_norm_le_iff_of_nonneg hRΩ.le).mpr fun i ↦ Real.norm_eq_abs _ ▸ hΩ_bdd z hz i
  have hnorm_Ω_diff : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖u - v‖ ≤ 2 * RΩ := fun u hu v hv ↦ by
    calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      _ ≤ RΩ + RΩ := add_le_add (hnorm_Ω_le u hu) (hnorm_Ω_le v hv)
      _ = 2 * RΩ := by ring
  have hV_le_MV : ∀ t ∈ S, ∀ u ∈ Ω, ∀ v ∈ Ω, V t u v ≤ MV := fun t ht u hu v hv ↦
    (hV_ab t ht u (hΩ_sub hu) v (hΩ_sub hv)).2.trans
      ((hb_mono.monotone (hnorm_Ω_diff u hu v hv)).trans (le_max_left _ _))
  choose τ hτ_ge hτ_ap using fun n : ℕ ↦
    exists_common_almostPeriods_params hH1 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
      ((n : ℝ) + tRef)
  let zSeq : ℕ → ℝ → State := fun n t ↦ if tRef ≤ t + τ n then zRef (t + τ n) else zRef tRef
  have hzSeq_eq : ∀ n t, tRef ≤ t + τ n → zSeq n t = zRef (t + τ n) := fun n t ht ↦ by
    dsimp [zSeq]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  have hzSeq_mem : ∀ n : ℕ, ∀ t ≥ tRef - τ n, zSeq n t ∈ Ω := fun n t ht ↦ by
    rw [hzSeq_eq n t (by linarith)]; exact hzRef_mem _ (by linarith)
  have hzSeq_sol : ∀ n : ℕ, ∀ t ≥ tRef - τ n,
      HasDerivWithinAt (zSeq n) (patchField P (t + τ n) (zSeq n t)) (Set.Ici (tRef - τ n)) t := by
    intro n t ht
    have hadd : HasDerivWithinAt (fun r ↦ r + τ n) 1 (Set.Ici (tRef - τ n)) t := by
      simpa using ((hasDerivAt_id t).add_const (τ n)).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun r ↦ zRef (r + τ n))
        (patchField P (t + τ n) (zRef (t + τ n))) (Set.Ici (tRef - τ n)) t := by
      have hsc := HasDerivWithinAt.scomp t
        (hzRef_sol (t + τ n) (by simp only [Set.mem_Ici]; linarith))
        hadd (fun s hs ↦ by simp only [Set.mem_Ici] at hs ⊢; linarith)
      simpa only [Function.comp_def, one_smul] using hsc
    have hcongr : EqOn (zSeq n) (fun s ↦ zRef (s + τ n)) (Set.Ici (tRef - τ n)) := fun s hs ↦ by
      simp only [Set.mem_Ici] at hs; exact hzSeq_eq n s (by linarith)
    rw [hcongr ht]; exact hcomp.congr hcongr (hcongr ht)
  have hzSeq_cauchy : ∀ T : ℕ, UniformCauchySeqOn zSeq atTop (Set.Ici (-(T : ℝ))) := by
    intro T
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let η : ℝ := a ε / 2
    have hη_pos : 0 < η := half_pos (ha_zero ▸ ha_mono hε)
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (by positivity : 0 < (η / 2) / (4 * (CB / c + 1)))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((Real.log (MV / (η / 2)) + 1) / c)
    refine ⟨max (max T N₁) (T + N₂), fun n hn m hm t ht ↦ ?_⟩
    have hnT : (T : ℝ) + tRef ≤ τ n := by
      have hTn : (T : ℝ) ≤ n :=
        Nat.cast_le.mpr ((le_max_left T N₁).trans ((le_max_left _ _).trans hn))
      linarith [hτ_ge n]
    have hmT : (T : ℝ) + tRef ≤ τ m := by
      have hTm : (T : ℝ) ≤ m :=
        Nat.cast_le.mpr ((le_max_left T N₁).trans ((le_max_left _ _).trans hm))
      linarith [hτ_ge m]
    have hnTN2 : (T : ℝ) + (N₂ : ℝ) + tRef ≤ τ n := by
      have hle : T + N₂ ≤ n := (le_max_right _ _).trans hn
      have hcast : (T : ℝ) + (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      linarith [hτ_ge n]
    have hmTN2 : (T : ℝ) + (N₂ : ℝ) + tRef ≤ τ m := by
      have hle : T + N₂ ≤ m := (le_max_right _ _).trans hm
      have hcast : (T : ℝ) + (N₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
      linarith [hτ_ge m]
    let μ : ℝ := min (τ n) (τ m)
    have hμ_ge_T : (T : ℝ) + tRef ≤ μ := le_min hnT hmT
    have hμ_ge_TN2 : (T : ℝ) + (N₂ : ℝ) + tRef ≤ μ := le_min hnTN2 hmTN2
    let w₁ : ℝ → State := fun s ↦ zRef (s + (τ n - μ))
    let w₂ : ℝ → State := fun s ↦ zRef (s + (τ m - μ))
    have hw₁_mem : ∀ s ≥ tRef, w₁ s ∈ Ω := fun s hs ↦
      hzRef_mem _ (by linarith [sub_nonneg.mpr (min_le_left (τ n) (τ m))])
    have hw₂_mem : ∀ s ≥ tRef, w₂ s ∈ Ω := fun s hs ↦
      hzRef_mem _ (by linarith [sub_nonneg.mpr (min_le_right (τ n) (τ m))])
    have hw₁_sol : ∀ s ≥ tRef,
        HasDerivWithinAt w₁ (patchField P (s + (τ n - μ)) (w₁ s)) (Set.Ici tRef) s := by
      intro s hs
      have hadd : HasDerivWithinAt (fun r ↦ r + (τ n - μ)) 1 (Set.Ici tRef) s := by
        simpa using ((hasDerivAt_id s).add_const (τ n - μ)).hasDerivWithinAt
      have hsc := HasDerivWithinAt.scomp s
        (hzRef_sol (s + (τ n - μ))
          (by simp only [Set.mem_Ici]; linarith [sub_nonneg.mpr (min_le_left (τ n) (τ m))]))
        hadd (fun r hr ↦ by
          simp only [Set.mem_Ici] at hr ⊢
          linarith [sub_nonneg.mpr (min_le_left (τ n) (τ m))])
      simpa only [Function.comp_def, one_smul] using hsc
    have hw₂_sol : ∀ s ≥ tRef,
        HasDerivWithinAt w₂ (patchField P (s + (τ m - μ)) (w₂ s)) (Set.Ici tRef) s := by
      intro s hs
      have hadd : HasDerivWithinAt (fun r ↦ r + (τ m - μ)) 1 (Set.Ici tRef) s := by
        simpa using ((hasDerivAt_id s).add_const (τ m - μ)).hasDerivWithinAt
      have hsc := HasDerivWithinAt.scomp s
        (hzRef_sol (s + (τ m - μ))
          (by simp only [Set.mem_Ici]; linarith [sub_nonneg.mpr (min_le_right (τ n) (τ m))]))
        hadd (fun r hr ↦ by
          simp only [Set.mem_Ici] at hr ⊢
          linarith [sub_nonneg.mpr (min_le_right (τ n) (τ m))])
      simpa only [Function.comp_def, one_smul] using hsc
    have hshift_ap : IsCommonAlmostPeriod P (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) (τ n - μ) ∧
        IsCommonAlmostPeriod P (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) (τ m - μ) := by
      have hsub := isCommonAlmostPeriod_sub (hτ_ap n) (hτ_ap m)
      have hsub_neg := isCommonAlmostPeriod_neg hsub
      rcases le_total (τ n) (τ m) with hnm | hmn
      · have hμ : μ = τ n := min_eq_left hnm
        rw [hμ, sub_self]
        refine ⟨fun t ↦ ?_, by convert hsub_neg using 2; ring⟩
        simp only [add_zero, sub_self, abs_zero, and_self]; positivity
      · have hμ : μ = τ m := min_eq_right hmn
        rw [hμ, sub_self]
        refine ⟨hsub, fun t ↦ ?_⟩
        simp only [add_zero, sub_self, abs_zero, and_self]; positivity
    let M_nm : ℝ := CB * (2 * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)))
    have htRef_S : tRef ∈ S := hS_nonneg htRef
    have hdini_nm : ∀ s > tRef,
        Real.upperRightDini (fun r ↦ V r (w₁ r) (w₂ r)) s ≤
          ((-c * V s (w₁ s) (w₂ s) + M_nm : ℝ) : EReal) := by
      intro s hs
      have hup := upperRightDini_lyapunov_shifted_le hS_up hΩ_sub hLocal hV_cont hk hV_k hV_c
        htRef_S (τ₁ := τ n - μ) (τ₂ := τ m - μ) (z₁ := w₁) (z₂ := w₂)
        hw₁_sol hw₂_sol hw₁_mem hw₂_mem hs
      refine hup.trans (EReal.coe_le_coe_iff.mpr ?_)
      have hp1 := patchField_sub_add_norm_le_of_bound hRΩ.le
        (by positivity) hshift_ap.1 (hΩ_bdd _ (hw₁_mem s hs.le)) (t := s)
      have hp2 := patchField_sub_add_norm_le_of_bound hRΩ.le
        (by positivity) hshift_ap.2 (hΩ_bdd _ (hw₂_mem s hs.le)) (t := s)
      dsimp [M_nm, CB] at hp1 hp2 ⊢; nlinarith
    have htμ_ge : tRef ≤ t + μ := by have : -(T : ℝ) ≤ t := ht; linarith
    have htμ_nn : 0 ≤ t + μ := htRef.trans htμ_ge
    have hV_bound := exp_mul_le_of_upperRightDini_le_add hc (by dsimp [M_nm]; positivity)
      (continuousOn_lyapunov_comp_timeDep (fun _ hs ↦ hS_up htRef_S hs) hV_cont hk hV_k
        (fun s hs ↦ (hw₁_sol s hs).continuousWithinAt)
        (fun s hs ↦ (hw₂_sol s hs).continuousWithinAt)
        (fun s hs ↦ hΩ_sub (hw₁_mem s hs)) (fun s hs ↦ hΩ_sub (hw₂_mem s hs)))
      hdini_nm (t + μ) htμ_ge
    have hexp_le : Real.exp (-c * (t + μ - tRef)) ≤ (η / 2) / MV := by
      have ht' : -(T : ℝ) ≤ t := ht
      exact (exp_neg_mul_lt_of_ge_log_div hc (half_pos hη_pos) hMV_pos
        (by linarith [hN₂])).le
    have hterm1 : V tRef (w₁ tRef) (w₂ tRef) * Real.exp (-c * (t + μ - tRef)) ≤ η / 2 := by
      calc
        V tRef (w₁ tRef) (w₂ tRef) * Real.exp (-c * (t + μ - tRef))
            ≤ MV * ((η / 2) / MV) :=
              mul_le_mul
                (hV_le_MV tRef htRef_S _ (hw₁_mem tRef le_rfl) _ (hw₂_mem tRef le_rfl))
                hexp_le (Real.exp_pos _).le hMV_pos.le
        _ = η / 2 := mul_div_cancel₀ _ hMV_pos.ne'
    have hterm2 : M_nm / c ≤ η / 2 := by
      have hn1_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by have : (N₁ : ℝ) ≤ (n : ℝ) :=
                Nat.cast_le.mpr ((le_max_right T N₁).trans ((le_max_left _ _).trans hn))
              linarith)
      have hm1_le : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by have : (N₁ : ℝ) ≤ (m : ℝ) :=
                Nat.cast_le.mpr ((le_max_right T N₁).trans ((le_max_left _ _).trans hm))
              linarith)
      have hdiv_le : M_nm / c ≤ 2 * ((CB / c) * ((η / 2) / (2 * (CB / c + 1)))) := by
        have hstep : M_nm / c ≤ (CB / c) * (4 * ((η / 2) / (4 * (CB / c + 1)))) := by
          dsimp [M_nm]; rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_left (by linarith) (div_pos hCB_pos hc).le
        have h4 : (CB / c) * (4 * ((η / 2) / (4 * (CB / c + 1)))) =
            2 * ((CB / c) * ((η / 2) / (2 * (CB / c + 1)))) := by
          have hden : (0 : ℝ) < CB / c + 1 := by positivity
          field_simp [hden.ne']
        linarith
      have hbound := mul_div_two_mul_add_one_le (div_pos hCB_pos hc).le (half_pos hη_pos).le
      linarith
    have htμS : t + μ ∈ S := hS_nonneg htμ_nn
    have hw_zSeq_n : w₁ (t + μ) = zSeq n t := by
      have hnt : tRef ≤ t + τ n := by linarith [htμ_ge, min_le_left (τ n) (τ m)]
      rw [hzSeq_eq n t hnt]; dsimp [w₁]; congr 1; ring
    have hw_zSeq_m : w₂ (t + μ) = zSeq m t := by
      have hmt : tRef ≤ t + τ m := by linarith [htμ_ge, min_le_right (τ n) (τ m)]
      rw [hzSeq_eq m t hmt]; dsimp [w₂]; congr 1; ring
    rw [dist_eq_norm]
    by_contra hgt; push Not at hgt
    have hV_low_nm : a ε ≤ V (t + μ) (w₁ (t + μ)) (w₂ (t + μ)) := by
      have h1 := (hV_ab (t + μ) htμS _ (hΩ_sub (hw₁_mem (t + μ) htμ_ge)) _
        (hΩ_sub (hw₂_mem (t + μ) htμ_ge))).1
      have h2 : a ε ≤ a ‖w₁ (t + μ) - w₂ (t + μ)‖ := by
        rw [hw_zSeq_n, hw_zSeq_m]; exact ha_mono.monotone hgt
      exact h2.trans h1
    have hV_le : V (t + μ) (w₁ (t + μ)) (w₂ (t + μ)) ≤ η / 2 + η / 2 := by
      linarith [hV_bound, hterm1, hterm2]
    have haε_pos : 0 < a ε := ha_zero ▸ ha_mono hε
    dsimp [η] at hV_le; linarith
  let zStar : ℝ → State := fun t ↦ limUnder atTop (fun n ↦ zSeq n t)
  have hzStar_unif : ∀ T : ℕ, TendstoUniformlyOn zSeq zStar atTop (Set.Ici (-(T : ℝ))) := fun T ↦
    (hzSeq_cauchy T).tendstoUniformlyOn_of_tendsto fun t ht ↦
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ((hzSeq_cauchy T).cauchySeq ht))
  have hzStar_mem : ∀ t : ℝ, zStar t ∈ Ω := by
    intro t; obtain ⟨T, hT⟩ := exists_nat_ge (-t)
    refine hΩ_compact.isClosed.mem_of_tendsto
      ((hzStar_unif T).tendsto_at (by simp only [Set.mem_Ici]; linarith)) ?_
    filter_upwards [eventually_ge_atTop T] with n hn
    exact hzSeq_mem n t
      (by have hTn : (T : ℝ) ≤ n := Nat.cast_le.mpr hn
          linarith [hτ_ge n])
  have hzStar_cont : Continuous zStar := by
    rw [continuous_iff_continuousAt]; intro t; obtain ⟨T, hT⟩ := exists_nat_ge (-t + 1)
    have hcont_on : ContinuousOn zStar (Set.Ici (-(T : ℝ))) := by
      refine (hzStar_unif T).continuousOn (Filter.Eventually.frequently ?_)
      filter_upwards [eventually_ge_atTop T] with n hn s hs
      simp only [Set.mem_Ici] at hs
      have hsn : tRef - τ n ≤ s := by
        have hTn : (T : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith [hτ_ge n]
      exact (hzSeq_sol n s hsn).continuousWithinAt.mono fun x hx ↦ by
        simp only [Set.mem_Ici] at hx ⊢
        have hTn : (T : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith [hτ_ge n]
    exact (hcont_on t (by simp only [Set.mem_Ici]; linarith)).continuousAt
      (Ici_mem_nhds (by linarith))
  have hzStar_sol : IsGlobalSolution P zStar :=
    yoshizawa_limit_isGlobalSolution hH1 hRΩ hΩ_bdd hτ_ge hτ_ap hzSeq_mem hzSeq_sol
      hzStar_unif hzStar_mem hzStar_cont
  have hzStar_ap : IsAlmostPeriodic zStar :=
    yoshizawa_limit_isAlmostPeriodic hS_up hH1 hΩ_sub hRΩ hΩ_bdd hLocal hV_cont ha_mono ha_zero
      (fun t ht u hu v hv ↦ (hV_ab t ht u hu v hv).1) hk hV_k hc hV_c hMV_pos hV_le_MV
      htRef hzRef_mem hzRef_sol hτ_ge hzSeq_eq hzStar_unif hzStar_cont hS_nonneg
  have hV_decay_Icc : ∀ {t₁ t₂ : ℝ}, t₁ ∈ S → t₁ ≤ t₂ → ∀ {z : ℝ → State},
      IsSolutionOn P (Set.Icc t₁ t₂) z → (∀ s ∈ Set.Icc t₁ t₂, z s ∈ D) →
      a ‖z t₂ - zStar t₂‖ ≤ b ‖z t₁ - zStar t₁‖ * Real.exp (-c * (t₂ - t₁)) := by
    intro t₁ t₂ ht₁ ht₁₂ z hz_sol hz_D
    rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
    · simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      have h1 := hV_ab t₁ ht₁ (z t₁) (hz_D t₁ ⟨le_rfl, le_rfl⟩) (zStar t₁) (hΩ_sub (hzStar_mem t₁))
      exact h1.1.trans h1.2
    · have hIcc_S : Set.Icc t₁ t₂ ⊆ S := fun _ hs ↦ hS_up ht₁ hs.1
      have hcont_V : ContinuousOn (fun s ↦ V s (z s) (zStar s)) (Set.Icc t₁ t₂) :=
        continuousOn_lyapunov_comp_timeDep hIcc_S hV_cont hk hV_k
          (fun s hs ↦ (hz_sol s hs).continuousWithinAt) hzStar_cont.continuousOn
          hz_D (fun s _ ↦ hΩ_sub (hzStar_mem s))
      have hexp := exp_mul_le_of_upperRightDini_le_Icc hcont_V
        (hV_c t₁ t₂ ht₁ hlt z zStar hz_sol
          (fun s hs ↦ (hzStar_sol.isSolutionOn (Set.Icc t₁ t₂) s hs))
          hz_D (fun s _ ↦ hΩ_sub (hzStar_mem s)))
        t₂ ⟨ht₁₂, le_rfl⟩
      have h1 := (hV_ab t₂ (hS_up ht₁ ht₁₂) (z t₂) (hz_D t₂ ⟨ht₁₂, le_rfl⟩)
        (zStar t₂) (hΩ_sub (hzStar_mem t₂))).1
      have h2 := (hV_ab t₁ ht₁ (z t₁) (hz_D t₁ ⟨le_rfl, ht₁₂⟩)
        (zStar t₁) (hΩ_sub (hzStar_mem t₁))).2
      exact h1.trans (hexp.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le))
  refine ⟨zStar, ⟨hzStar_sol, hzStar_mem, hzStar_ap, hV_decay_Icc⟩, ?_, ?_⟩
  · intro z₂ hz₂_sol hz₂_D hz₂_ap
    obtain ⟨R₂, hR₂⟩ := hz₂_ap.totallyBounded_range.isBounded.subset_closedBall 0
    let M : ℝ := max R₂ 0 + RΩ + 1
    have hM_pos : 0 < M := by positivity
    have hnorm_diff_le : ∀ s : ℝ, ‖z₂ s - zStar s‖ ≤ M := fun s ↦ by
      have h1 : ‖z₂ s‖ ≤ R₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₂ ⟨s, rfl⟩
      have h2 : ‖zStar s‖ ≤ RΩ := hnorm_Ω_le _ (hzStar_mem s)
      calc ‖z₂ s - zStar s‖ ≤ ‖z₂ s‖ + ‖zStar s‖ := norm_sub_le _ _
        _ ≤ R₂ + RΩ := add_le_add h1 h2
        _ ≤ M := by dsimp [M]; linarith [le_max_left R₂ 0]
    ext t i
    have hnorm_zero : ‖z₂ t - zStar t‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have ha_eps3 : 0 < a (ε / 3) := ha_zero ▸ ha_mono (by positivity)
      have hb_pos : 0 < b M + 1 := by
        have : 0 ≤ b M := hb_zero ▸ hb_mono.monotone hM_pos.le
        linarith
      let L : ℝ := max 0 ((Real.log ((b M + 1) / a (ε / 3)) + 1) / c)
      let pair' : ℝ → Fin 8 → ℝ := fun s k ↦
        if hk : k.1 < 4 then z₂ s ⟨k.1, hk⟩ else zStar s ⟨k.1 - 4, by omega⟩
      have hpair'_ap : IsAlmostPeriodic pair' := by
        refine isAlmostPeriodic_pi fun j ↦ ?_
        dsimp [pair']
        split_ifs with hj
        · refine ⟨(continuous_apply _).comp hz₂_ap.continuous, fun η hη ↦ ?_⟩
          exact (hz₂_ap.2 η hη).mono fun τ hτ s ↦
            (Real.norm_eq_abs _ ▸ norm_le_pi_norm (z₂ (s + τ) - z₂ s) ⟨j.1, hj⟩).trans
              ((dist_eq_norm _ _).symm.trans_le (mem_almostPeriods_iff.mp hτ s))
        · refine ⟨(continuous_apply _).comp hzStar_ap.continuous, fun η hη ↦ ?_⟩
          exact (hzStar_ap.2 η hη).mono fun τ hτ s ↦
            (Real.norm_eq_abs _ ▸ norm_le_pi_norm (zStar (s + τ) - zStar s)
              ⟨j.1 - 4, by omega⟩).trans
              ((dist_eq_norm _ _).symm.trans_le (mem_almostPeriods_iff.mp hτ s))
      obtain ⟨τ, hτ_ge_L, hτ_mem⟩ :=
        hpair'_ap.exists_mem_almostPeriods_ge (by positivity : (0 : ℝ) < ε / 3) (L - t)
      have htτL : 0 ≤ t + τ - L := by linarith
      have htτL_S : t + τ - L ∈ S := hS_nonneg htτL
      have hexp_lt : Real.exp (-c * (t + τ - (t + τ - L))) < a (ε / 3) / (b M + 1) := by
        rw [sub_sub_cancel]
        exact exp_neg_mul_lt_of_ge_log_div hc ha_eps3 hb_pos
          (le_max_right 0 ((Real.log ((b M + 1) / a (ε / 3)) + 1) / c))
      have hL_nn : 0 ≤ L := le_max_left _ _
      have hlt_a : a ‖z₂ (t + τ) - zStar (t + τ)‖ < a (ε / 3) := by
        calc
          a ‖z₂ (t + τ) - zStar (t + τ)‖
              ≤ b ‖z₂ (t + τ - L) - zStar (t + τ - L)‖ *
                  Real.exp (-c * (t + τ - (t + τ - L))) :=
                hV_decay_Icc htτL_S (by linarith) (hz₂_sol.isSolutionOn _) (fun s _ ↦ hz₂_D s)
          _ ≤ (b M + 1) * Real.exp (-c * (t + τ - (t + τ - L))) :=
              mul_le_mul_of_nonneg_right
                ((hb_mono.monotone (hnorm_diff_le _)).trans (by linarith))
                (Real.exp_pos _).le
          _ < (b M + 1) * (a (ε / 3) / (b M + 1)) := mul_lt_mul_of_pos_left hexp_lt hb_pos
          _ = a (ε / 3) := mul_div_cancel₀ _ hb_pos.ne'
      have hmid_lt : ‖z₂ (t + τ) - zStar (t + τ)‖ < ε / 3 := by
        by_contra hge; push Not at hge; exact not_lt_of_ge (ha_mono.monotone hge) hlt_a
      have hτp : ‖pair' (t + τ) - pair' t‖ ≤ ε / 3 :=
        (dist_eq_norm _ _).symm.trans_le (mem_almostPeriods_iff.mp hτ_mem t)
      have hz₂_diff : ‖z₂ (t + τ) - z₂ t‖ ≤ ε / 3 := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro r
        have hnr := norm_le_pi_norm (pair' (t + τ) - pair' t) ⟨r.1, by omega⟩
        simpa [pair', r.isLt] using hnr.trans hτp
      have hzStar_diff : ‖zStar (t + τ) - zStar t‖ ≤ ε / 3 := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro r
        have hnr := norm_le_pi_norm (pair' (t + τ) - pair' t) ⟨r.1 + 4, by omega⟩
        have hnot : ¬ (r.1 + 4 < 4) := by omega
        simpa [pair', hnot] using hnr.trans hτp
      have hsplit : z₂ t - zStar t =
          (z₂ t - z₂ (t + τ)) + ((z₂ (t + τ) - zStar (t + τ)) + (zStar (t + τ) - zStar t)) := by
        abel
      have hlt_eps : ‖z₂ t - zStar t‖ < ε := by
        rw [hsplit]
        calc
          ‖(z₂ t - z₂ (t + τ)) + ((z₂ (t + τ) - zStar (t + τ)) + (zStar (t + τ) - zStar t))‖
              ≤ ‖z₂ t - z₂ (t + τ)‖ +
                  ‖(z₂ (t + τ) - zStar (t + τ)) + (zStar (t + τ) - zStar t)‖ := norm_add_le _ _
          _ ≤ ‖z₂ t - z₂ (t + τ)‖ +
                  (‖z₂ (t + τ) - zStar (t + τ)‖ + ‖zStar (t + τ) - zStar t‖) :=
                add_le_add_right (norm_add_le _ _) _
          _ ≤ ε / 3 + (‖z₂ (t + τ) - zStar (t + τ)‖ + ε / 3) := by
                rw [norm_sub_rev (z₂ t) (z₂ (t + τ))]; gcongr
          _ < ε := by linarith
      exact hlt_eps.le
    have hi_zero : |z₂ t i - zStar t i| ≤ 0 := by
      have := norm_le_pi_norm (z₂ t - zStar t) i
      rwa [hnorm_zero, Pi.sub_apply, Real.norm_eq_abs] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hi_zero)
  · intro z₂ hz₂_sol hz₂_D ⟨M₂, hM₂⟩ hS_shift
    let M : ℝ := max M₂ 0 + RΩ + 1
    have hM_pos : 0 < M := by positivity
    have hnorm_diff_le : ∀ s : ℝ, ‖z₂ s - zStar s‖ ≤ M := fun s ↦ by
      calc ‖z₂ s - zStar s‖ ≤ ‖z₂ s‖ + ‖zStar s‖ := norm_sub_le _ _
        _ ≤ M₂ + RΩ := add_le_add (hM₂ s) (hnorm_Ω_le _ (hzStar_mem s))
        _ ≤ M := by dsimp [M]; linarith [le_max_left M₂ 0]
    ext t i
    have hnorm_zero : ‖z₂ t - zStar t‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have haε_pos : 0 < a ε := ha_zero ▸ ha_mono hε
      have hb1_pos : 0 < b M + 1 := by
        have : 0 ≤ b M := hb_zero ▸ hb_mono.monotone hM_pos.le
        linarith
      let L₀ : ℝ := max 0 ((Real.log ((b M + 1) / a ε) + 1) / c)
      obtain ⟨L₁, hL₁_ge0, htL_S⟩ := hS_shift t L₀
      have hL₁_nn : 0 ≤ L₁ := (le_max_left _ _).trans hL₁_ge0
      have hexp_lt : Real.exp (-c * (t - (t - L₁))) < a ε / (b M + 1) := by
        rw [sub_sub_cancel]
        exact (Real.exp_le_exp.mpr (by nlinarith [le_max_left 0 ((Real.log ((b M +
          1) / a ε) + 1) / c)])).trans_lt
          (exp_neg_mul_lt_of_ge_log_div hc haε_pos hb1_pos
            ((le_max_right 0 ((Real.log ((b M + 1) / a ε) + 1) / c)).trans hL₁_ge0))
      have hlt_a : a ‖z₂ t - zStar t‖ < a ε := by
        calc
          a ‖z₂ t - zStar t‖ ≤ b ‖z₂ (t - L₁) - zStar (t - L₁)‖ * Real.exp (-c * (t - (t - L₁))) :=
            hV_decay_Icc htL_S (by linarith) (hz₂_sol.isSolutionOn _) (fun s _ ↦ hz₂_D s)
          _ ≤ (b M + 1) * Real.exp (-c * (t - (t - L₁))) :=
              mul_le_mul_of_nonneg_right
                ((hb_mono.monotone (hnorm_diff_le _)).trans (by linarith))
                (Real.exp_pos _).le
          _ < (b M + 1) * (a ε / (b M + 1)) := mul_lt_mul_of_pos_left hexp_lt hb1_pos
          _ = a ε := mul_div_cancel₀ _ hb1_pos.ne'
      by_contra hgt; push Not at hgt; exact not_lt_of_ge (ha_mono.monotone hgt.le) hlt_a
    have hi_zero : |z₂ t i - zStar t i| ≤ 0 := by
      have := norm_le_pi_norm (z₂ t - zStar t) i
      rwa [hnorm_zero, Pi.sub_apply, Real.norm_eq_abs] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hi_zero)

private lemma box_stability_from_decay {S : Set ℝ} {P : CompetitivePatchParams} {B : PositiveBox}
    {zStar : ℝ → State} {a b : ℝ → ℝ} {c : ℝ}
    (ha_mono : StrictMono a) (ha_zero : a 0 = 0)
    (hb_mono : StrictMono b) (hb_cont : Continuous b) (hb_zero : b 0 = 0) (hc : 0 < c)
    (hdecay : ∀ {t₁ t₂ : ℝ}, t₁ ∈ S → t₁ ≤ t₂ → ∀ {z : ℝ → State},
      IsSolutionOn P (Set.Icc t₁ t₂) z → (∀ s ∈ Set.Icc t₁ t₂, z s ∈ B.toSet) →
      a ‖z t₂ - zStar t₂‖ ≤ b ‖z t₁ - zStar t₁‖ * Real.exp (-c * (t₂ - t₁))) :
    (∀ ε > 0, ∃ δ > 0, ∀ t₀ ∈ S, ∀ z : ℝ → State,
      IsSolutionOn P (Set.Ici t₀) z → (∀ s ≥ t₀, z s ∈ B.toSet) →
      ‖z t₀ - zStar t₀‖ < δ → ∀ t ≥ t₀, ‖z t - zStar t‖ < ε) ∧
    (∃ δ₀ > 0, ∀ ε > 0, ∃ T ≥ 0, ∀ t₀ ∈ S, ∀ z : ℝ → State,
      IsSolutionOn P (Set.Ici t₀) z → (∀ s ≥ t₀, z s ∈ B.toSet) →
      ‖z t₀ - zStar t₀‖ < δ₀ → ∀ t ≥ t₀ + T, ‖z t - zStar t‖ < ε) := by
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ_pos, hb_lt⟩ := Metric.continuousAt_iff.mp (hb_cont.continuousAt (x := 0))
      (a ε) (ha_zero ▸ ha_mono hε)
    refine ⟨δ, hδ_pos, fun t₀ ht₀ z hz_sol hz_box hinit t ht ↦ ?_⟩
    have hdist0 : dist ‖z t₀ - zStar t₀‖ 0 < δ := by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hb0 : b ‖z t₀ - zStar t₀‖ < a ε := by
      have hb_abs := hb_lt hdist0
      rwa [hb_zero, Real.dist_eq, sub_zero, abs_of_nonneg
        (hb_zero ▸ hb_mono.monotone (norm_nonneg _))] at hb_abs
    have hlt_a : a ‖z t - zStar t‖ < a ε := by
      calc
        a ‖z t - zStar t‖ ≤ b ‖z t₀ - zStar t₀‖ * Real.exp (-c * (t - t₀)) :=
          hdecay ht₀ ht (fun s hs ↦ (hz_sol s hs.1).mono Set.Icc_subset_Ici_self)
            (fun s hs ↦ hz_box s hs.1)
        _ ≤ b ‖z t₀ - zStar t₀‖ * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sub_nonneg.mpr ht)))
          (hb_zero ▸ hb_mono.monotone (norm_nonneg _))
        _ < a ε := by linarith
    by_contra hge; push Not at hge; exact not_lt_of_ge (ha_mono.monotone hge) hlt_a
  · refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
    have haε_pos : 0 < a ε := ha_zero ▸ ha_mono hε
    have hb1_pos : 0 < b 1 := hb_zero ▸ hb_mono zero_lt_one
    let T : ℝ := max 0 ((Real.log (b 1 / a ε) + 1) / c)
    refine ⟨T, le_max_left _ _, fun t₀ ht₀ z hz_sol hz_box hinit t ht ↦ ?_⟩
    have ht_ge : t₀ ≤ t := by linarith [le_max_left 0 ((Real.log (b 1 / a ε) + 1) / c)]
    have hexp_lt : Real.exp (-c * (t - t₀)) < a ε / b 1 :=
      (Real.exp_le_exp.mpr (by nlinarith [le_max_left 0 ((Real.log (b 1 / a ε) + 1) / c)])).trans_lt
        (exp_neg_mul_lt_of_ge_log_div hc haε_pos hb1_pos
          (le_max_right 0 ((Real.log (b 1 / a ε) + 1) / c)))
    have hlt_a : a ‖z t - zStar t‖ < a ε := by
      calc
        a ‖z t - zStar t‖ ≤ b ‖z t₀ - zStar t₀‖ * Real.exp (-c * (t - t₀)) :=
          hdecay ht₀ ht_ge (fun s hs ↦ (hz_sol s hs.1).mono Set.Icc_subset_Ici_self)
            (fun s hs ↦ hz_box s hs.1)
        _ ≤ b 1 * Real.exp (-c * (t - t₀)) :=
          mul_le_mul_of_nonneg_right (hb_mono.monotone hinit.le) (Real.exp_pos _).le
        _ < b 1 * (a ε / b 1) := mul_lt_mul_of_pos_left hexp_lt hb1_pos
        _ = a ε := mul_div_cancel₀ _ hb1_pos.ne'
    by_contra hge; push Not at hge; exact not_lt_of_ge (ha_mono.monotone hge) hlt_a

private lemma open_stay_and_decay {P : CompetitivePatchParams}
    {D U Ω : Set State} (hD_sub : D ⊆ U) (hU_open : IsOpen U)
    (hD_inv : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → ∀ z : ℝ → State,
      IsSolutionOn P (Set.Icc t₁ t₂) z → z t₁ ∈ D →
      (∀ s ∈ Set.Icc t₁ t₂, z s ∈ U) → ∀ s ∈ Set.Icc t₁ t₂, z s ∈ D)
    (hΩ_compact : IsCompact Ω) (hΩ_sub : Ω ⊆ D)
    {zStar : ℝ → State} (hzStar_mem : ∀ t : ℝ, zStar t ∈ Ω) (hzStar_cont : Continuous zStar)
    {a b : ℝ → ℝ} (ha_mono : StrictMono a) (ha_zero : a 0 = 0)
    (hb_mono : StrictMono b) (hb_cont : Continuous b) (hb_zero : b 0 = 0)
    {c : ℝ} (hc : 0 < c)
    (hdecay : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → ∀ {z : ℝ → State},
      IsSolutionOn P (Set.Icc t₁ t₂) z → (∀ s ∈ Set.Icc t₁ t₂, z s ∈ D) →
      a ‖z t₂ - zStar t₂‖ ≤ b ‖z t₁ - zStar t₁‖ * Real.exp (-c * (t₂ - t₁))) :
    (∀ ε > 0, ∃ δ > 0, ∀ t₁ ≥ (0 : ℝ), ∀ z : ℝ → State,
      IsSolutionOn P (Set.Ici t₁) z → z t₁ ∈ D →
      ‖z t₁ - zStar t₁‖ < δ → (∀ t ≥ t₁, z t ∈ D) ∧ (∀ t ≥ t₁, ‖z t - zStar t‖ < ε)) ∧
    (∃ δ₀ > 0, ∀ ε > 0, ∃ T ≥ 0, ∀ t₁ ≥ (0 : ℝ), ∀ z : ℝ → State,
      IsSolutionOn P (Set.Ici t₁) z → z t₁ ∈ D →
      ‖z t₁ - zStar t₁‖ < δ₀ → (∀ t ≥ t₁, z t ∈ D) ∧ (∀ t ≥ t₁ + T, ‖z t - zStar t‖ < ε)) := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    hΩ_compact.exists_thickening_subset_open hU_open (hΩ_sub.trans hD_sub)
  have htrap : ∀ {r : ℝ}, 0 < r → r < r₀ → ∃ δ > 0, δ ≤ r ∧
      ∀ {t₁ : ℝ}, 0 ≤ t₁ → ∀ {z : ℝ → State},
        IsSolutionOn P (Set.Ici t₁) z → z t₁ ∈ D → ‖z t₁ - zStar t₁‖ < δ →
        (∀ t ≥ t₁, ‖z t - zStar t‖ < r) ∧ (∀ t ≥ t₁, z t ∈ D) := by
    intro r hr_pos hr_lt
    obtain ⟨δ₁, hδ₁_pos, hb_lt⟩ := Metric.continuousAt_iff.mp (hb_cont.continuousAt (x := 0))
      (a r) (ha_zero ▸ ha_mono hr_pos)
    refine ⟨min δ₁ r, lt_min hδ₁_pos hr_pos, min_le_right _ _,
      fun {t₁} ht₁ {z} hz_sol hz_t₁ hinit ↦ ?_⟩
    have hlt_r : ∀ t ≥ t₁, ‖z t - zStar t‖ < r := by
      by_contra hnot; push Not at hnot
      obtain ⟨T, hT_ge, hT_norm⟩ := hnot
      let S_bad : Set ℝ := {s ∈ Set.Icc t₁ T | r ≤ ‖z s - zStar s‖}
      have hz_cont : ContinuousOn z (Set.Icc t₁ T) :=
        fun s hs ↦ ((hz_sol s hs.1).mono Set.Icc_subset_Ici_self).continuousWithinAt
      have hdiff_cont : ContinuousOn (fun s ↦ ‖z s - zStar s‖) (Set.Icc t₁ T) :=
        (hz_cont.sub (hzStar_cont.continuousOn.mono (Set.subset_univ _))).norm
      have hS_closed : IsClosed S_bad :=
        ContinuousOn.preimage_isClosed_of_isClosed hdiff_cont isClosed_Icc isClosed_Ici
      have hS_bdd : BddBelow S_bad := ⟨t₁, fun _ hs ↦ hs.1.1⟩
      let t_exit : ℝ := sInf S_bad
      have ht_exit_mem : t_exit ∈ S_bad :=
        hS_closed.csInf_mem ⟨T, ⟨hT_ge, le_rfl⟩, hT_norm⟩ hS_bdd
      have ht₁_lt_exit : t₁ < t_exit := lt_of_le_of_ne ht_exit_mem.1.1 (by
        rintro heq
        rw [← heq] at ht_exit_mem
        have := hinit.trans_le (min_le_right _ _)
        linarith [ht_exit_mem.2])
      have hlt_before : ∀ s ∈ Set.Ico t₁ t_exit, ‖z s - zStar s‖ < r := fun s hs ↦ by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (csInf_le hS_bdd
          ⟨⟨hs.1, hs.2.le.trans ht_exit_mem.1.2⟩, hle⟩) hs.2
      have hle_on : ∀ s ∈ Set.Icc t₁ t_exit, ‖z s - zStar s‖ ≤ r := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · have hcont_at := (hdiff_cont.mono (Set.Icc_subset_Icc_right ht_exit_mem.1.2))
            t_exit ⟨ht_exit_mem.1.1, le_rfl⟩
          refine le_of_tendsto (hcont_at.tendsto.mono_left (nhdsWithin_le_iff.mpr
            (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁_lt_exit) fun x hx ↦
              ⟨hx.1.le, hx.2.le⟩))) ?_
          filter_upwards [Ioo_mem_nhdsLT ht₁_lt_exit] with x hx
          exact (hlt_before x ⟨hx.1.le, hx.2⟩).le
        · exact (hlt_before s ⟨hs.1, hlt⟩).le
      have hU_on : ∀ s ∈ Set.Icc t₁ t_exit, z s ∈ U := fun s hs ↦
        hr₀_sub (Metric.mem_thickening_iff.mpr
          ⟨zStar s, hzStar_mem s, by rw [dist_eq_norm]; exact (hle_on s hs).trans_lt hr_lt⟩)
      have hz_sol_exit : IsSolutionOn P (Set.Icc t₁ t_exit) z :=
        fun s hs ↦ (hz_sol s hs.1).mono Set.Icc_subset_Ici_self
      have hD_on : ∀ s ∈ Set.Icc t₁ t_exit, z s ∈ D :=
        hD_inv t₁ t_exit ht₁_lt_exit.le z hz_sol_exit hz_t₁ hU_on
      have hdist0 : dist ‖z t₁ - zStar t₁‖ 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        exact hinit.trans_le (min_le_left _ _)
      have hb0 : b ‖z t₁ - zStar t₁‖ < a r := by
        have hb_abs := hb_lt hdist0
        rwa [hb_zero, Real.dist_eq, sub_zero, abs_of_nonneg
          (hb_zero ▸ hb_mono.monotone (norm_nonneg _))] at hb_abs
      have hexp_le_one : Real.exp (-c * (t_exit - t₁)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sub_nonneg.mpr ht₁_lt_exit.le))
      have ha_lt : a ‖z t_exit - zStar t_exit‖ < a r := by
        calc a ‖z t_exit - zStar t_exit‖
            ≤ b ‖z t₁ - zStar t₁‖ * Real.exp (-c * (t_exit - t₁)) :=
              hdecay ht₁ ht₁_lt_exit.le hz_sol_exit hD_on
          _ ≤ b ‖z t₁ - zStar t₁‖ * 1 :=
              mul_le_mul_of_nonneg_left hexp_le_one (hb_zero ▸ hb_mono.monotone (norm_nonneg _))
          _ < a r := by linarith
      exact not_lt_of_ge (ha_mono.monotone ht_exit_mem.2) ha_lt
    have hD_all : ∀ t ≥ t₁, z t ∈ D := fun t ht ↦
      hD_inv t₁ t ht z (fun s hs ↦ (hz_sol s hs.1).mono Set.Icc_subset_Ici_self) hz_t₁
        (fun s hs ↦ hr₀_sub (Metric.mem_thickening_iff.mpr
          ⟨zStar s, hzStar_mem s, by rw [dist_eq_norm]; exact (hlt_r s hs.1).trans hr_lt⟩))
        t ⟨ht, le_rfl⟩
    exact ⟨hlt_r, hD_all⟩
  refine ⟨?_, ?_⟩
  · intro ε hε
    let r : ℝ := min ε (r₀ / 2)
    have hr_pos : 0 < r := lt_min hε (half_pos hr₀_pos)
    have hr_lt : r < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀_pos)
    obtain ⟨δ, hδ_pos, _, H⟩ := htrap hr_pos hr_lt
    refine ⟨δ, hδ_pos, fun t₁ ht₁ z hz_sol hz_t₁ hinit ↦ ?_⟩
    obtain ⟨hr_all, hD_all⟩ := H ht₁ hz_sol hz_t₁ hinit
    exact ⟨hD_all, fun t ht ↦ (hr_all t ht).trans_le (min_le_left _ _)⟩
  · obtain ⟨δ₀, hδ₀_pos, hδ₀_le, H₀⟩ := htrap (half_pos hr₀_pos) (half_lt_self hr₀_pos)
    refine ⟨δ₀, hδ₀_pos, fun ε hε ↦ ?_⟩
    have haε_pos : 0 < a ε := ha_zero ▸ ha_mono hε
    have hb_pos : 0 < b (r₀ / 2) + 1 := by
      have : 0 ≤ b (r₀ / 2) := hb_zero ▸ hb_mono.monotone (half_pos hr₀_pos).le
      linarith
    let T : ℝ := max 0 ((Real.log ((b (r₀ / 2) + 1) / a ε) + 1) / c)
    refine ⟨T, le_max_left _ _, fun t₁ ht₁ z hz_sol hz_t₁ hinit ↦ ?_⟩
    obtain ⟨_, hD_all⟩ := H₀ ht₁ hz_sol hz_t₁ hinit
    refine ⟨hD_all, fun t ht ↦ ?_⟩
    have ht_ge : t₁ ≤ t := by linarith [le_max_left 0 ((Real.log ((b (r₀ / 2) + 1) / a ε) + 1) / c)]
    have hexp_lt : Real.exp (-c * (t - t₁)) < a ε / (b (r₀ / 2) + 1) :=
      (Real.exp_le_exp.mpr
        (by nlinarith [le_max_left 0 ((Real.log ((b (r₀ / 2) + 1) / a ε) + 1) / c)])).trans_lt
        (exp_neg_mul_lt_of_ge_log_div hc haε_pos hb_pos
          (le_max_right 0 ((Real.log ((b (r₀ / 2) + 1) / a ε) + 1) / c)))
    have hlt_a : a ‖z t - zStar t‖ < a ε := by
      calc a ‖z t - zStar t‖
          ≤ b ‖z t₁ - zStar t₁‖ * Real.exp (-c * (t - t₁)) :=
            hdecay ht₁ ht_ge (fun s hs ↦ (hz_sol s hs.1).mono Set.Icc_subset_Ici_self)
              (fun s hs ↦ hD_all s hs.1)
        _ ≤ (b (r₀ / 2) + 1) * Real.exp (-c * (t - t₁)) :=
            mul_le_mul_of_nonneg_right
              ((hb_mono.monotone (hinit.le.trans hδ₀_le)).trans (by linarith))
              (Real.exp_pos _).le
        _ < (b (r₀ / 2) + 1) * (a ε / (b (r₀ / 2) + 1)) := mul_lt_mul_of_pos_left hexp_lt hb_pos
        _ = a ε := mul_div_cancel₀ _ hb_pos.ne'
    by_contra hge; push Not at hge; exact not_lt_of_ge (ha_mono.monotone hge) hlt_a

/-- **Repaired Lemma 2.3 (time-dependent Yoshizawa theorem on `[0, ∞) × B × B`)**:
under `(H_1)`, if `B : PositiveBox` is positively invariant, `zRef` is a forward solution in `B`,
and `V : ℝ → State → State → ℝ` satisfies the continuity, positive-definiteness (`(i)`), Lipschitz
(`(ii)`), and negative-exponential Dini decay (`(iii)`: `D⁺ V(t, z₁(t), z₂(t)) ≤ -c V` with
`c > 0`, repairing the printed `+c V`) conditions on `[0, ∞) × B × B`, then `(1.2)` admits an
almost periodic global solution `zStar` in `B`, uniformly asymptotically stable on `B` for
`t₀ ≥ 0`, and unique among almost periodic global solutions in `B`. -/
theorem CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_timeDep_on_box
    {P : CompetitivePatchParams} (hH1 : P.H1)
    {B : PositiveBox} (hinv : P.IsPositivelyInvariantOn B.toSet)
    {zRef : ℝ → State}
    (hzRef_mem : ∀ t ≥ 0, zRef t ∈ B.toSet)
    (hzRef_sol : IsSolutionOn P (Set.Ici 0) zRef)
    (V : ℝ → State → State → ℝ)
    (hV_cont : ∀ u ∈ B.toSet, ∀ v ∈ B.toSet, ContinuousOn (fun t ↦ V t u v) (Set.Ici 0))
    (hV_bounds : ∃ a b : ℝ → ℝ, StrictMono a ∧ Continuous a ∧ a 0 = 0 ∧
      StrictMono b ∧ Continuous b ∧ b 0 = 0 ∧
      ∀ t ≥ (0 : ℝ), ∀ u ∈ B.toSet, ∀ v ∈ B.toSet, a ‖u - v‖ ≤ V t u v ∧ V t u v ≤ b ‖u - v‖)
    (hV_lip : ∃ k > 0, ∀ t ≥ (0 : ℝ), ∀ u₁ ∈ B.toSet, ∀ v₁ ∈ B.toSet,
      ∀ u₂ ∈ B.toSet, ∀ v₂ ∈ B.toSet, |V t u₁ v₁ - V t u₂ v₂| ≤ k * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    (hV_dini : ∃ c > 0, ∀ t₀ ≥ (0 : ℝ), ∀ z₁ z₂ : ℝ → State,
      IsSolutionOn P (Set.Ici t₀) z₁ → IsSolutionOn P (Set.Ici t₀) z₂ →
      (∀ s ≥ t₀, z₁ s ∈ B.toSet) → (∀ s ≥ t₀, z₂ s ∈ B.toSet) →
      ∀ t > t₀, Real.upperRightDini (fun s ↦ V s (z₁ s) (z₂ s)) t ≤
        ((-c * V t (z₁ t) (z₂ t) : ℝ) : EReal)) :
    ∃ zStar : ℝ → State,
      (IsGlobalSolution P zStar ∧
        (∀ t : ℝ, zStar t ∈ B.toSet) ∧
        IsAlmostPeriodic zStar ∧
        (∀ ε > 0, ∃ δ > 0, ∀ t₀ ≥ (0 : ℝ), ∀ z : ℝ → State,
          IsSolutionOn P (Set.Ici t₀) z → (∀ s ≥ t₀, z s ∈ B.toSet) →
          ‖z t₀ - zStar t₀‖ < δ → ∀ t ≥ t₀, ‖z t - zStar t‖ < ε) ∧
        (∃ δ₀ > 0, ∀ ε > 0, ∃ T ≥ 0, ∀ t₀ ≥ (0 : ℝ), ∀ z : ℝ → State,
          IsSolutionOn P (Set.Ici t₀) z → (∀ s ≥ t₀, z s ∈ B.toSet) →
          ‖z t₀ - zStar t₀‖ < δ₀ → ∀ t ≥ t₀ + T, ‖z t - zStar t‖ < ε)) ∧
      (∀ z₂ : ℝ → State,
        IsGlobalSolution P z₂ → (∀ t : ℝ, z₂ t ∈ B.toSet) → IsAlmostPeriodic z₂ → z₂ = zStar) := by
  obtain ⟨a, b, ha_mono, _, ha_zero, hb_mono, hb_cont, hb_zero, hV_ab⟩ := hV_bounds
  obtain ⟨k, hk, hV_k⟩ := hV_lip
  obtain ⟨c, hc, hV_c⟩ := hV_dini
  obtain ⟨zStar, ⟨hsol, hmem, hap, hdec⟩, huniq, _⟩ := yoshizawa_core
    (S := Set.Ici (0 : ℝ)) (fun ha hab ↦ le_trans ha hab) Set.Subset.rfl hH1
    B.isCompact_toSet Set.Subset.rfl (boxMaxRadius_pos B) (fun _ h ↦ abs_apply_le_boxMaxRadius h)
    (fun t _ hx₀ ↦ exists_local_solution_on_box hH1 hinv t hx₀) le_rfl hzRef_mem hzRef_sol V
    hV_cont ha_mono ha_zero hb_mono hb_zero hV_ab hk hV_k hc
    (fun t₁ _ ht₁ ↦ box_dini_Ici_to_Icc hH1 hinv (hV_c t₁ ht₁))
  obtain ⟨hus, hua⟩ := box_stability_from_decay ha_mono ha_zero hb_mono hb_cont hb_zero hc hdec
  exact ⟨zStar, ⟨hsol, hmem, hap, hus, hua⟩, huniq⟩

/-- **Repaired Lemma 2.3 (autonomous Lyapunov functional on an invariant positive box)**:
specialization of `yoshizawa_core` on `S = Set.univ` to an autonomous functional
`V : State → State → ℝ`, giving uniqueness among all global solutions in `B` as used in
Theorem 3.1. -/
theorem CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_on_box
    {P : CompetitivePatchParams} (hH1 : P.H1)
    {B : PositiveBox} (hinv : P.IsPositivelyInvariantOn B.toSet)
    {zRef : ℝ → State}
    (hzRef_mem : ∀ t ≥ 0, zRef t ∈ B.toSet)
    (hzRef_sol : IsSolutionOn P (Set.Ici 0) zRef)
    (V : State → State → ℝ)
    (hV_bounds : ∃ a b : ℝ → ℝ, StrictMono a ∧ Continuous a ∧ a 0 = 0 ∧
      StrictMono b ∧ Continuous b ∧ b 0 = 0 ∧
      ∀ u ∈ B.toSet, ∀ v ∈ B.toSet, a ‖u - v‖ ≤ V u v ∧ V u v ≤ b ‖u - v‖)
    (hV_lip : ∃ k > 0, ∀ u₁ ∈ B.toSet, ∀ v₁ ∈ B.toSet, ∀ u₂ ∈ B.toSet, ∀ v₂ ∈ B.toSet,
      |V u₁ v₁ - V u₂ v₂| ≤ k * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    (hV_dini : ∃ c > 0, ∀ t₀ : ℝ, ∀ z₁ z₂ : ℝ → State,
      IsSolutionOn P (Set.Ici t₀) z₁ → IsSolutionOn P (Set.Ici t₀) z₂ →
      (∀ s ≥ t₀, z₁ s ∈ B.toSet) → (∀ s ≥ t₀, z₂ s ∈ B.toSet) →
      ∀ t > t₀, Real.upperRightDini (fun s ↦ V (z₁ s) (z₂ s)) t ≤
        ((-c * V (z₁ t) (z₂ t) : ℝ) : EReal)) :
    ∃ zStar : ℝ → State,
      (IsGlobalSolution P zStar ∧
        (∀ t : ℝ, zStar t ∈ B.toSet) ∧
        IsAlmostPeriodic zStar ∧
        (∀ ε > 0, ∃ δ > 0, ∀ t₀ : ℝ, ∀ z : ℝ → State,
          IsSolutionOn P (Set.Ici t₀) z → (∀ s ≥ t₀, z s ∈ B.toSet) →
          ‖z t₀ - zStar t₀‖ < δ → ∀ t ≥ t₀, ‖z t - zStar t‖ < ε) ∧
        (∃ δ₀ > 0, ∀ ε > 0, ∃ T ≥ 0, ∀ t₀ : ℝ, ∀ z : ℝ → State,
          IsSolutionOn P (Set.Ici t₀) z → (∀ s ≥ t₀, z s ∈ B.toSet) →
          ‖z t₀ - zStar t₀‖ < δ₀ → ∀ t ≥ t₀ + T, ‖z t - zStar t‖ < ε)) ∧
      (∀ z₂ : ℝ → State,
        IsGlobalSolution P z₂ → (∀ t : ℝ, z₂ t ∈ B.toSet) → z₂ = zStar) := by
  obtain ⟨a, b, ha_mono, _, ha_zero, hb_mono, hb_cont, hb_zero, hV_ab⟩ := hV_bounds
  obtain ⟨k, hk, hV_k⟩ := hV_lip
  obtain ⟨c, hc, hV_c⟩ := hV_dini
  obtain ⟨zStar, ⟨hsol, hmem, hap, hdec⟩, _, huniq⟩ := yoshizawa_core
    (S := Set.univ) (fun _ _ ↦ Set.mem_univ _) (Set.subset_univ _) hH1
    B.isCompact_toSet Set.Subset.rfl (boxMaxRadius_pos B) (fun _ h ↦ abs_apply_le_boxMaxRadius h)
    (fun t _ hx₀ ↦ exists_local_solution_on_box hH1 hinv t hx₀) le_rfl hzRef_mem hzRef_sol
    (fun _ ↦ V) (fun _ _ _ _ ↦ continuousOn_const) ha_mono ha_zero hb_mono hb_zero
    (fun _ _ ↦ hV_ab) hk (fun _ _ ↦ hV_k) hc
    (fun t₁ _ _ ↦ box_dini_Ici_to_Icc hH1 hinv (hV_c t₁))
  obtain ⟨hus, hua⟩ := box_stability_from_decay ha_mono ha_zero hb_mono hb_cont hb_zero hc hdec
  refine ⟨zStar, ⟨hsol, hmem, hap,
    fun ε hε ↦ let ⟨δ, hδ, H⟩ := hus ε hε; ⟨δ, hδ, fun t₀ ↦ H t₀ (Set.mem_univ _)⟩,
    let ⟨δ₀, hδ₀, H⟩ := hua; ⟨δ₀, hδ₀, fun ε hε ↦ let ⟨T, hT, HT⟩ := H ε hε
      ⟨T, hT, fun t₀ ↦ HT t₀ (Set.mem_univ _)⟩⟩⟩,
    fun z₂ hz₂_sol hz₂_box ↦ huniq z₂ hz₂_sol hz₂_box
      ⟨boxMaxRadius B * 4, fun t ↦ (pi_norm_le_iff_of_nonneg
        (by have := boxMaxRadius_pos B; positivity)).mpr fun i ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_apply_le_boxMaxRadius (hz₂_box t) i).trans
            (by linarith [boxMaxRadius_pos B])⟩
      fun _ L₀ ↦ ⟨L₀, le_rfl, Set.mem_univ _⟩⟩

/-- **Repaired Lemma 2.3 (general open domain `D` containing compact `Ω`)**:
under `(H_1)`, if `D : Set State` is open (`IsOpen D`), `Ω ⊆ D` is compact, `zRef` is a forward
solution remaining in `Ω` for `t ≥ t₀` (`0 ≤ t₀`, in particular `t₀ > 0`), and
`V : ℝ → State → State → ℝ` satisfies continuity, positive-definiteness (`(i)`), Lipschitz
(`(ii)`), and negative-exponential Dini decay (`(iii)`: `D⁺ V ≤ -c V` with `c > 0`, repairing the
printed `+c V`) on `[0, ∞) × D × D`, then `(1.2)` admits an almost periodic global solution
`zStar` lying in `Ω`, uniformly asymptotically stable in `D` for `t₁ ≥ 0`, and unique among all
almost periodic global solutions in `D`. -/
theorem CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_on_open
    {P : CompetitivePatchParams} (hH1 : P.H1)
    {D Ω : Set State} (hD_open : IsOpen D) (hΩ_compact : IsCompact Ω) (hΩ_sub : Ω ⊆ D)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {zRef : ℝ → State}
    (hzRef_mem : ∀ t ≥ t₀, zRef t ∈ Ω)
    (hzRef_sol : IsSolutionOn P (Set.Ici t₀) zRef)
    (V : ℝ → State → State → ℝ)
    (hV_cont : ∀ u ∈ D, ∀ v ∈ D, ContinuousOn (fun t ↦ V t u v) (Set.Ici 0))
    (hV_bounds : ∃ a b : ℝ → ℝ, StrictMono a ∧ Continuous a ∧ a 0 = 0 ∧
      StrictMono b ∧ Continuous b ∧ b 0 = 0 ∧
      ∀ t ≥ (0 : ℝ), ∀ u ∈ D, ∀ v ∈ D, a ‖u - v‖ ≤ V t u v ∧ V t u v ≤ b ‖u - v‖)
    (hV_lip : ∃ k > 0, ∀ t ≥ (0 : ℝ), ∀ u₁ ∈ D, ∀ v₁ ∈ D,
      ∀ u₂ ∈ D, ∀ v₂ ∈ D, |V t u₁ v₁ - V t u₂ v₂| ≤ k * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    (hV_dini : ∃ c > 0, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → ∀ z₁ z₂ : ℝ → State,
      IsSolutionOn P (Set.Icc t₁ t₂) z₁ → IsSolutionOn P (Set.Icc t₁ t₂) z₂ →
      (∀ s ∈ Set.Icc t₁ t₂, z₁ s ∈ D) → (∀ s ∈ Set.Icc t₁ t₂, z₂ s ∈ D) →
      ∀ t ∈ Set.Ioo t₁ t₂, Real.upperRightDini (fun s ↦ V s (z₁ s) (z₂ s)) t ≤
        ((-c * V t (z₁ t) (z₂ t) : ℝ) : EReal)) :
    ∃ zStar : ℝ → State,
      (IsGlobalSolution P zStar ∧
        (∀ t : ℝ, zStar t ∈ Ω) ∧
        IsAlmostPeriodic zStar ∧
        (∀ ε > 0, ∃ δ > 0, ∀ t₁ ≥ (0 : ℝ), ∀ z : ℝ → State,
          IsSolutionOn P (Set.Ici t₁) z → ‖z t₁ - zStar t₁‖ < δ →
          (∀ t ≥ t₁, z t ∈ D) ∧ (∀ t ≥ t₁, ‖z t - zStar t‖ < ε)) ∧
        (∃ δ₀ > 0, ∀ ε > 0, ∃ T ≥ 0, ∀ t₁ ≥ (0 : ℝ), ∀ z : ℝ → State,
          IsSolutionOn P (Set.Ici t₁) z → ‖z t₁ - zStar t₁‖ < δ₀ →
          (∀ t ≥ t₁, z t ∈ D) ∧ (∀ t ≥ t₁ + T, ‖z t - zStar t‖ < ε))) ∧
      (∀ z₂ : ℝ → State,
        IsGlobalSolution P z₂ → (∀ t : ℝ, z₂ t ∈ D) → IsAlmostPeriodic z₂ → z₂ = zStar) := by
  obtain ⟨a, b, ha_mono, _, ha_zero, hb_mono, hb_cont, hb_zero, hV_ab⟩ := hV_bounds
  obtain ⟨k, hk, hV_k⟩ := hV_lip
  obtain ⟨c, hc, hV_c⟩ := hV_dini
  obtain ⟨R₀, hR₀⟩ := hΩ_compact.isBounded.subset_closedBall 0
  let RΩ : ℝ := max R₀ 1
  have hRΩ_pos : 0 < RΩ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΩ_bdd : ∀ z ∈ Ω, ∀ i : Fin 4, |z i| ≤ RΩ := fun z hz i ↦ by
    have hnorm : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hz
    exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm z i).trans (hnorm.trans (le_max_left _ _))
  have hD_inv : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → ∀ z : ℝ → State, IsSolutionOn P (Set.Icc t₁ t₂) z →
      z t₁ ∈ D → (∀ s ∈ Set.Icc t₁ t₂, z s ∈ D) → ∀ s ∈ Set.Icc t₁ t₂, z s ∈ D :=
    fun _ _ _ _ _ _ hD ↦ hD
  obtain ⟨zStar, ⟨hsol, hmem, hap, hdec⟩, huniq, _⟩ := yoshizawa_core
    (S := Set.Ici (0 : ℝ)) (fun ha hab ↦ le_trans ha hab) Set.Subset.rfl hH1
    hΩ_compact hΩ_sub hRΩ_pos hΩ_bdd
    (fun t x₀ hx₀ ↦ exists_local_solution_in_open hH1 Set.Subset.rfl hD_open hD_inv t
      (hΩ_sub hx₀))
    ht₀ hzRef_mem hzRef_sol V hV_cont ha_mono ha_zero hb_mono hb_zero hV_ab hk hV_k hc hV_c
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hΩ_compact.exists_thickening_subset_open hD_open hΩ_sub
  obtain ⟨hus, δ₀, hδ₀_pos, hua⟩ := open_stay_and_decay Set.Subset.rfl hD_open hD_inv hΩ_compact
    hΩ_sub hmem hap.continuous ha_mono ha_zero hb_mono hb_cont hb_zero hc hdec
  have hinit_mem : ∀ {t₁ : ℝ} {z : ℝ → State}, ‖z t₁ - zStar t₁‖ < r₀ → z t₁ ∈ D := fun {t₁ _} h ↦
    hr₀_sub (Metric.mem_thickening_iff.mpr ⟨zStar t₁, hmem t₁, by rwa [dist_eq_norm]⟩)
  refine ⟨zStar, ⟨hsol, hmem, hap, ?_, ?_⟩, huniq⟩
  · intro ε hε
    obtain ⟨δ, hδ_pos, H⟩ := hus ε hε
    refine ⟨min δ r₀, lt_min hδ_pos hr₀_pos, fun t₁ ht₁ z hz_sol hinit ↦
      H t₁ ht₁ z hz_sol (hinit_mem (hinit.trans_le (min_le_right _ _)))
        (hinit.trans_le (min_le_left _ _))⟩
  · refine ⟨min δ₀ r₀, lt_min hδ₀_pos hr₀_pos, fun ε hε ↦ ?_⟩
    obtain ⟨T, hT_nn, H⟩ := hua ε hε
    exact ⟨T, hT_nn, fun t₁ ht₁ z hz_sol hinit ↦
      H t₁ ht₁ z hz_sol (hinit_mem (hinit.trans_le (min_le_right _ _)))
        (hinit.trans_le (min_le_left _ _))⟩

/-- **Repaired Lemma 2.3 (open subset of the closed nonnegative orthant `ℝ^4_{+0}`)**:
covers `D = U ∩ nonnegOrthant` with `IsOpen U` (including `D = nonnegOrthant`, corresponding to
the `ℝ_+ × ℝ_+^4 × ℝ_+^4` case of Lemma 2.3). -/
theorem CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_on_nonnegOpen
    {P : CompetitivePatchParams} (hH1 : P.H1)
    {D U Ω : Set State} (hU_open : IsOpen U) (hD_eq : D = U ∩ nonnegOrthant)
    (hΩ_compact : IsCompact Ω) (hΩ_sub : Ω ⊆ D)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {zRef : ℝ → State}
    (hzRef_mem : ∀ t ≥ t₀, zRef t ∈ Ω)
    (hzRef_sol : IsSolutionOn P (Set.Ici t₀) zRef)
    (V : ℝ → State → State → ℝ)
    (hV_cont : ∀ u ∈ D, ∀ v ∈ D, ContinuousOn (fun t ↦ V t u v) (Set.Ici 0))
    (hV_bounds : ∃ a b : ℝ → ℝ, StrictMono a ∧ Continuous a ∧ a 0 = 0 ∧
      StrictMono b ∧ Continuous b ∧ b 0 = 0 ∧
      ∀ t ≥ (0 : ℝ), ∀ u ∈ D, ∀ v ∈ D, a ‖u - v‖ ≤ V t u v ∧ V t u v ≤ b ‖u - v‖)
    (hV_lip : ∃ k > 0, ∀ t ≥ (0 : ℝ), ∀ u₁ ∈ D, ∀ v₁ ∈ D,
      ∀ u₂ ∈ D, ∀ v₂ ∈ D, |V t u₁ v₁ - V t u₂ v₂| ≤ k * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    (hV_dini : ∃ c > 0, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → ∀ z₁ z₂ : ℝ → State,
      IsSolutionOn P (Set.Icc t₁ t₂) z₁ → IsSolutionOn P (Set.Icc t₁ t₂) z₂ →
      (∀ s ∈ Set.Icc t₁ t₂, z₁ s ∈ D) → (∀ s ∈ Set.Icc t₁ t₂, z₂ s ∈ D) →
      ∀ t ∈ Set.Ioo t₁ t₂, Real.upperRightDini (fun s ↦ V s (z₁ s) (z₂ s)) t ≤
        ((-c * V t (z₁ t) (z₂ t) : ℝ) : EReal)) :
    ∃ zStar : ℝ → State,
      (IsGlobalSolution P zStar ∧
        (∀ t : ℝ, zStar t ∈ Ω) ∧
        IsAlmostPeriodic zStar ∧
        (∀ ε > 0, ∃ δ > 0, ∀ t₁ ≥ (0 : ℝ), ∀ z : ℝ → State,
          IsSolutionOn P (Set.Ici t₁) z → z t₁ ∈ D →
          ‖z t₁ - zStar t₁‖ < δ → (∀ t ≥ t₁, z t ∈ D) ∧ (∀ t ≥ t₁, ‖z t - zStar t‖ < ε)) ∧
        (∃ δ₀ > 0, ∀ ε > 0, ∃ T ≥ 0, ∀ t₁ ≥ (0 : ℝ), ∀ z : ℝ → State,
          IsSolutionOn P (Set.Ici t₁) z → z t₁ ∈ D →
          ‖z t₁ - zStar t₁‖ < δ₀ → (∀ t ≥ t₁, z t ∈ D) ∧ (∀ t ≥ t₁ + T, ‖z t - zStar t‖ < ε))) ∧
      (∀ z₂ : ℝ → State,
        IsGlobalSolution P z₂ → (∀ t : ℝ, z₂ t ∈ D) → IsAlmostPeriodic z₂ → z₂ = zStar) := by
  subst hD_eq
  obtain ⟨a, b, ha_mono, _, ha_zero, hb_mono, hb_cont, hb_zero, hV_ab⟩ := hV_bounds
  obtain ⟨k, hk, hV_k⟩ := hV_lip
  obtain ⟨c, hc, hV_c⟩ := hV_dini
  obtain ⟨R₀, hR₀⟩ := hΩ_compact.isBounded.subset_closedBall 0
  let RΩ : ℝ := max R₀ 1
  have hRΩ_pos : 0 < RΩ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΩ_bdd : ∀ z ∈ Ω, ∀ i : Fin 4, |z i| ≤ RΩ := fun z hz i ↦ by
    have hnorm : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hz
    exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm z i).trans (hnorm.trans (le_max_left _ _))
  have hD_sub : U ∩ nonnegOrthant ⊆ U := Set.inter_subset_left
  have hD_inv : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → ∀ z : ℝ → State, IsSolutionOn P (Set.Icc t₁ t₂) z →
      z t₁ ∈ U ∩ nonnegOrthant → (∀ s ∈ Set.Icc t₁ t₂, z s ∈ U) →
      ∀ s ∈ Set.Icc t₁ t₂, z s ∈ U ∩ nonnegOrthant :=
    fun _ _ _ _ hz_sol hz₁ hU s hs ↦ ⟨hU s hs, P.nonnegOrthant_invariant_Icc hH1 hz₁.2 hz_sol s hs⟩
  obtain ⟨zStar, ⟨hsol, hmem, hap, hdec⟩, huniq, _⟩ := yoshizawa_core
    (S := Set.Ici (0 : ℝ)) (fun ha hab ↦ le_trans ha hab) Set.Subset.rfl hH1
    hΩ_compact hΩ_sub hRΩ_pos hΩ_bdd
    (fun t x₀ hx₀ ↦ exists_local_solution_in_open hH1 hD_sub hU_open hD_inv t (hΩ_sub hx₀))
    ht₀ hzRef_mem hzRef_sol V hV_cont ha_mono ha_zero hb_mono hb_zero hV_ab hk hV_k hc hV_c
  obtain ⟨hus, hua⟩ := open_stay_and_decay hD_sub hU_open hD_inv hΩ_compact
    hΩ_sub hmem hap.continuous ha_mono ha_zero hb_mono hb_cont hb_zero hc hdec
  exact ⟨zStar, ⟨hsol, hmem, hap, hus, hua⟩, huniq⟩

end YoshizawaBox

end Papers.arxiv_1303_4807

