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

/-!
# Yoshizawa Almost-Periodic Existence on an Invariant Positive Box

Specialization of Yoshizawa's existence, uniqueness, and uniform asymptotic stability theorem
(Lemma 2.3) to a positively invariant compact coordinate box `B : PositiveBox`:
- `CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_timeDep_on_box`: general
  time-dependent Lyapunov functional `V : ℝ → State → State → ℝ` on `[0, ∞) × B × B`, with
  uniqueness among almost periodic global solutions in `B`;
- `CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_on_box`: autonomous specialization
  `V : State → State → ℝ` used directly in Theorem 3.1, giving uniqueness among all global
  solutions in `B`.

## Main declarations

* `CompetitivePatchParams.yoshizawa_existsUnique_almostPeriodic_timeDep_on_box`,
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

private lemma continuousOn_lyapunov_comp_timeDep {S : Set ℝ}
    (hS_up : ∀ {a b : ℝ}, a ∈ S → a ≤ b → b ∈ S)
    {B : PositiveBox} {V : ℝ → State → State → ℝ}
    (hV_cont : ∀ u ∈ B.toSet, ∀ v ∈ B.toSet, ContinuousOn (fun t ↦ V t u v) S)
    {k : ℝ} (hk : 0 < k)
    (hV_lip : ∀ t ∈ S, ∀ u₁ ∈ B.toSet, ∀ v₁ ∈ B.toSet, ∀ u₂ ∈ B.toSet, ∀ v₂ ∈ B.toSet,
      |V t u₁ v₁ - V t u₂ v₂| ≤ k * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    {t₀ : ℝ} (ht₀ : t₀ ∈ S) {z₁ z₂ : ℝ → State}
    (hc1 : ContinuousOn z₁ (Set.Ici t₀)) (hc2 : ContinuousOn z₂ (Set.Ici t₀))
    (hb1 : ∀ s ≥ t₀, z₁ s ∈ B.toSet) (hb2 : ∀ s ≥ t₀, z₂ s ∈ B.toSet) :
    ContinuousOn (fun s ↦ V s (z₁ s) (z₂ s)) (Set.Ici t₀) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  have hsS : s ∈ S := hS_up ht₀ hs
  obtain ⟨δ₀, hδ₀, h0⟩ := Metric.continuousWithinAt_iff.mp
    (hV_cont (z₁ s) (hb1 s hs) (z₂ s) (hb2 s hs) s hsS) (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp (hc1 s hs) (ε / (4 * k)) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp (hc2 s hs) (ε / (4 * k)) (by positivity)
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun r hr hd ↦ ?_⟩
  rw [Real.dist_eq]
  have hrS : r ∈ S := hS_up ht₀ hr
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

private theorem exists_forward_solution_on_box {P : CompetitivePatchParams} (hH1 : P.H1)
    {B : PositiveBox} (hinv : P.IsPositivelyInvariantOn B.toSet)
    (t₀ : ℝ) {x₀ : State} (hx₀ : x₀ ∈ B.toSet) :
    ∃ w : ℝ → State, w t₀ = x₀ ∧ IsSolutionOn P (Set.Ici t₀) w ∧ ∀ s ≥ t₀, w s ∈ B.toSet := by
  obtain ⟨w, ⟨hw_init, hw_sol, _⟩, _⟩ := P.existsUnique_globalForwardSolution hH1 t₀
    (posOrthant_subset_nonnegOrthant (B.toSet_subset_posOrthant hx₀))
  exact ⟨w, hw_init, hw_sol, hinv t₀ x₀ hx₀ w hw_init hw_sol⟩

private theorem upperRightDini_lyapunov_shifted_le {S : Set ℝ}
    (hS_up : ∀ {a b : ℝ}, a ∈ S → a ≤ b → b ∈ S)
    {P : CompetitivePatchParams} (hH1 : P.H1)
    {B : PositiveBox} (hinv : P.IsPositivelyInvariantOn B.toSet)
    {V : ℝ → State → State → ℝ}
    (hV_cont : ∀ u ∈ B.toSet, ∀ v ∈ B.toSet, ContinuousOn (fun t ↦ V t u v) S)
    {k : ℝ} (hk : 0 < k)
    (hV_lip : ∀ t ∈ S, ∀ u₁ ∈ B.toSet, ∀ v₁ ∈ B.toSet, ∀ u₂ ∈ B.toSet, ∀ v₂ ∈ B.toSet,
      |V t u₁ v₁ - V t u₂ v₂| ≤ k * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    {c : ℝ}
    (hV_dini : ∀ t₀ ∈ S, ∀ w₁ w₂ : ℝ → State,
      IsSolutionOn P (Set.Ici t₀) w₁ → IsSolutionOn P (Set.Ici t₀) w₂ →
      (∀ s ≥ t₀, w₁ s ∈ B.toSet) → (∀ s ≥ t₀, w₂ s ∈ B.toSet) →
      ∀ t > t₀, Real.upperRightDini (fun s ↦ V s (w₁ s) (w₂ s)) t ≤
        ((-c * V t (w₁ t) (w₂ t) : ℝ) : EReal))
    {t₀ τ₁ τ₂ : ℝ} (ht₀ : t₀ ∈ S) {z₁ z₂ : ℝ → State}
    (hz₁_sol : ∀ s ≥ t₀, HasDerivWithinAt z₁ (patchField P (s + τ₁) (z₁ s)) (Set.Ici t₀) s)
    (hz₂_sol : ∀ s ≥ t₀, HasDerivWithinAt z₂ (patchField P (s + τ₂) (z₂ s)) (Set.Ici t₀) s)
    (hz₁_box : ∀ s ≥ t₀, z₁ s ∈ B.toSet) (hz₂_box : ∀ s ≥ t₀, z₂ s ∈ B.toSet)
    {t : ℝ} (ht : t₀ < t) :
    Real.upperRightDini (fun s ↦ V s (z₁ s) (z₂ s)) t ≤
      ((-c * V t (z₁ t) (z₂ t) +
        k * (‖patchField P (t + τ₁) (z₁ t) - patchField P t (z₁ t)‖ +
             ‖patchField P (t + τ₂) (z₂ t) - patchField P t (z₂ t)‖) : ℝ) : EReal) := by
  have htS : t ∈ S := hS_up ht₀ ht.le
  obtain ⟨w₁, hw₁_init, hw₁_sol, hw₁_box⟩ :=
    exists_forward_solution_on_box hH1 hinv t (hz₁_box t ht.le)
  obtain ⟨w₂, hw₂_init, hw₂_sol, hw₂_box⟩ :=
    exists_forward_solution_on_box hH1 hinv t (hz₂_box t ht.le)
  let φW : ℝ → ℝ := fun s ↦ V s (w₁ s) (w₂ s)
  have hφW_cont : ContinuousOn φW (Set.Ici t) :=
    continuousOn_lyapunov_comp_timeDep hS_up hV_cont hk hV_lip htS
      (fun s hs ↦ (hw₁_sol s hs).continuousWithinAt) (fun s hs ↦ (hw₂_sol s hs).continuousWithinAt)
      hw₁_box hw₂_box
  have hφW_exp : ∀ y ≥ t, φW y ≤ φW t * Real.exp (-c * (y - t)) :=
    exp_mul_le_of_upperRightDini_le hφW_cont
      (hV_dini t htS w₁ w₂ hw₁_sol hw₂_sol hw₁_box hw₂_box)
  have hφW_t_eq : φW t = V t (z₁ t) (z₂ t) := by simp [φW, hw₁_init, hw₂_init]
  let R_rhs : ℝ := -c * V t (z₁ t) (z₂ t) +
    k * (‖patchField P (t + τ₁) (z₁ t) - patchField P t (z₁ t)‖ +
         ‖patchField P (t + τ₂) (z₂ t) - patchField P t (z₂ t)‖)
  have hw₁_slope : Tendsto (slope w₁ t) (𝓝[>] t) (𝓝 (patchField P t (z₁ t))) := by
    have hd : HasDerivWithinAt w₁ (patchField P t (z₁ t)) (Set.Ioi t) t := by
      simpa [hw₁_init] using (hw₁_sol t le_rfl).mono Set.Ioi_subset_Ici_self
    have hst := hasDerivWithinAt_iff_tendsto_slope.mp hd
    rwa [show Set.Ioi t \ {t} = Set.Ioi t from
      Set.sdiff_singleton_eq_self (by simp : t ∉ Set.Ioi t)] at hst
  have hw₂_slope : Tendsto (slope w₂ t) (𝓝[>] t) (𝓝 (patchField P t (z₂ t))) := by
    have hd : HasDerivWithinAt w₂ (patchField P t (z₂ t)) (Set.Ioi t) t := by
      simpa [hw₂_init] using (hw₂_sol t le_rfl).mono Set.Ioi_subset_Ici_self
    have hst := hasDerivWithinAt_iff_tendsto_slope.mp hd
    rwa [show Set.Ioi t \ {t} = Set.Ioi t from
      Set.sdiff_singleton_eq_self (by simp : t ∉ Set.Ioi t)] at hst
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
    filter_upwards [self_mem_nhdsWithin, hev_rhs] with y (hy : t < y) hy_rhs
    refine EReal.coe_le_coe_iff.mpr ?_
    have hy_sub : 0 < y - t := sub_pos.mpr hy
    have hyS : y ∈ S := hS_up htS hy.le
    have hslope_split : slope (fun s ↦ V s (z₁ s) (z₂ s)) t y =
        (V y (z₁ y) (z₂ y) - V y (w₁ y) (w₂ y)) / (y - t) + slope φW t y := by
      simp only [slope_def_field, φW, hw₁_init, hw₂_init]; field_simp [hy_sub.ne']; ring
    have hV_diff : V y (z₁ y) (z₂ y) - V y (w₁ y) (w₂ y) ≤
        k * (‖z₁ y - w₁ y‖ + ‖z₂ y - w₂ y‖) :=
      (le_abs_self _).trans (hV_lip y hyS (z₁ y) (hz₁_box y (ht.le.trans hy.le))
        (z₂ y) (hz₂_box y (ht.le.trans hy.le)) (w₁ y) (hw₁_box y hy.le) (w₂ y) (hw₂_box y hy.le))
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
        div_le_div_of_nonneg_right (sub_le_sub_right (hφW_exp y hy.le) _) hy_sub.le
      linarith [show (φW t * Real.exp (-c * (y - t)) - φW t) / (y - t) =
        φW t * ((Real.exp (-c * (y - t)) - 1) / (y - t)) by ring]
    dsimp [rhsFn] at hy_rhs; linarith

private theorem yoshizawa_limit_isGlobalSolution {P : CompetitivePatchParams} (hH1 : P.H1)
    {B : PositiveBox} {τ : ℕ → ℝ} (hτ_ge : ∀ n : ℕ, (n : ℝ) ≤ τ n)
    (hτ_ap : ∀ n : ℕ, IsCommonAlmostPeriod P (1 / ((n : ℝ) + 1)) (τ n))
    {zSeq : ℕ → ℝ → State} {zStar : ℝ → State}
    (hzSeq_mem : ∀ n : ℕ, ∀ t ≥ -τ n, zSeq n t ∈ B.toSet)
    (hzSeq_sol : ∀ n : ℕ, ∀ t ≥ -τ n,
      HasDerivWithinAt (zSeq n) (patchField P (t + τ n) (zSeq n t)) (Set.Ici (-τ n)) t)
    (hzStar_unif : ∀ T : ℕ, TendstoUniformlyOn zSeq zStar atTop (Set.Ici (-(T : ℝ))))
    (hzStar_box : ∀ t : ℝ, zStar t ∈ B.toSet) (hzStar_cont : Continuous zStar) :
    IsGlobalSolution P zStar := by
  intro t
  obtain ⟨T, hT⟩ := exists_nat_ge (-t + 3)
  let RB : ℝ := boxMaxRadius B
  let LB : ℝ := 3 * RB + 2 * RB * RB
  have hLB_pos : 0 < LB := by dsimp [LB, RB]; have := boxMaxRadius_pos B; positivity
  obtain ⟨K, hK_nn, hK_lip⟩ := P.exists_lipschitz_on_box hH1 (boxMaxRadius_pos B).le
  have hcont_rhs : Continuous (fun s ↦ patchField P s (zStar s)) :=
    (P.continuous_uncurry_patchField hH1).comp (continuous_id.prodMk hzStar_cont)
  have hint_eq : ∀ r ∈ Set.Icc (t - 1) (t + 1),
      zStar r = zStar (t - 1) + ∫ s in (t - 1)..r, patchField P s (zStar s) := by
    intro r hr
    have hn_cont : ∀ n ≥ T, ContinuousOn (zSeq n) (Set.Icc (t - 1) r) := by
      intro n hn s hs
      have hsn : -(τ n) ≤ s := by
        have : (T : ℝ) ≤ τ n := (Nat.cast_le.mpr hn).trans (hτ_ge n); linarith [hs.1]
      exact (hzSeq_sol n s hsn).continuousWithinAt.mono fun x hx ↦ by
        simp only [Set.mem_Ici]
        have : (T : ℝ) ≤ τ n := (Nat.cast_le.mpr hn).trans (hτ_ge n); linarith [hx.1]
    have hlim_rhs : Tendsto (fun n ↦ zSeq n (t - 1) +
        ∫ s in (t - 1)..r, patchField P (s + τ n) (zSeq n s))
        atTop (𝓝 (zStar (t - 1) + ∫ s in (t - 1)..r, patchField P s (zStar s))) := by
      refine ((hzStar_unif T).tendsto_at (by simp only [Set.mem_Ici]; linarith)).add ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ_u : ℝ := (ε / 4) / (2 * (K + 1))
      obtain ⟨N₁, hN₁⟩ :=
        exists_nat_one_div_lt (by positivity : 0 < (ε / 4) / (2 * (LB + 1)))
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
          have hs_τn : -(τ n) ≤ s := by
            have : (T : ℝ) ≤ τ n := (Nat.cast_le.mpr hnT).trans (hτ_ge n); linarith [hs.1]
          have htri : ‖patchField P (s + τ n) (zSeq n s) - patchField P s (zStar s)‖ ≤
              ‖patchField P (s + τ n) (zSeq n s) - patchField P s (zSeq n s)‖ +
              ‖patchField P s (zSeq n s) - patchField P s (zStar s)‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le
              (patchField P (s + τ n) (zSeq n s) - patchField P s (zSeq n s))
              (patchField P s (zSeq n s) - patchField P s (zStar s))
          have hp1 := patchField_sub_add_norm_le_of_bound (boxMaxRadius_pos B).le
            (by positivity) (hτ_ap n) (abs_apply_le_boxMaxRadius (hzSeq_mem n s hs_τn)) (t := s)
          have hp2 := hK_lip s (zSeq n s) (zStar s)
            (abs_apply_le_boxMaxRadius (hzSeq_mem n s hs_τn))
            (abs_apply_le_boxMaxRadius (hzStar_box s))
          have hnorm_n : ‖zSeq n s - zStar s‖ < δ_u := by
            rw [← dist_eq_norm, dist_comm]; exact hunif_n s hs_T
          have h1_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity)
              (by have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN1; linarith)
          have hb1 : LB * (1 / ((n : ℝ) + 1)) ≤ ε / 8 := by
            have hmul := mul_le_mul_of_nonneg_left (h1_le.trans hN₁.le) hLB_pos.le
            have hbound := mul_div_two_mul_add_one_le hLB_pos.le (by positivity : 0 ≤ ε / 4)
            linarith
          have hb2 : K * ‖zSeq n s - zStar s‖ ≤ ε / 8 := by
            have hmul := mul_le_mul_of_nonneg_left hnorm_n.le hK_nn
            have hbound := mul_div_two_mul_add_one_le hK_nn (by positivity : 0 ≤ ε / 4)
            dsimp [δ_u] at hmul; linarith
          dsimp [LB, RB] at hb1 ⊢; linarith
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
        have hxn : -(τ n) < x := by
          have : (T : ℝ) ≤ τ n := (Nat.cast_le.mpr hn).trans (hτ_ge n); linarith [hx.1]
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
    {B : PositiveBox} (hinv : P.IsPositivelyInvariantOn B.toSet)
    {V : ℝ → State → State → ℝ}
    (hV_cont : ∀ u ∈ B.toSet, ∀ v ∈ B.toSet, ContinuousOn (fun t ↦ V t u v) S)
    {a : ℝ → ℝ} (ha_mono : StrictMono a) (ha_zero : a 0 = 0)
    (hV_low : ∀ t ∈ S, ∀ u ∈ B.toSet, ∀ v ∈ B.toSet, a ‖u - v‖ ≤ V t u v)
    {k : ℝ} (hk : 0 < k)
    (hV_lip : ∀ t ∈ S, ∀ u₁ ∈ B.toSet, ∀ v₁ ∈ B.toSet, ∀ u₂ ∈ B.toSet, ∀ v₂ ∈ B.toSet,
      |V t u₁ v₁ - V t u₂ v₂| ≤ k * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    {c : ℝ} (hc : 0 < c)
    (hV_dini : ∀ t₀ ∈ S, ∀ z₁ z₂ : ℝ → State,
      IsSolutionOn P (Set.Ici t₀) z₁ → IsSolutionOn P (Set.Ici t₀) z₂ →
      (∀ s ≥ t₀, z₁ s ∈ B.toSet) → (∀ s ≥ t₀, z₂ s ∈ B.toSet) →
      ∀ t > t₀, Real.upperRightDini (fun s ↦ V s (z₁ s) (z₂ s)) t ≤
        ((-c * V t (z₁ t) (z₂ t) : ℝ) : EReal))
    {MV : ℝ} (hMV_pos : 0 < MV)
    (hV_le_MV : ∀ t ∈ S, ∀ u ∈ B.toSet, ∀ v ∈ B.toSet, V t u v ≤ MV)
    {zRef : ℝ → State} (hzRef_mem : ∀ t ≥ 0, zRef t ∈ B.toSet)
    (hzRef_sol : IsSolutionOn P (Set.Ici 0) zRef)
    {τ : ℕ → ℝ} (hτ_ge : ∀ n : ℕ, (n : ℝ) ≤ τ n)
    {zSeq : ℕ → ℝ → State} (hzSeq_eq : ∀ n t, 0 ≤ t + τ n → zSeq n t = zRef (t + τ n))
    {zStar : ℝ → State}
    (hzStar_unif : ∀ T : ℕ, TendstoUniformlyOn zSeq zStar atTop (Set.Ici (-(T : ℝ))))
    (hzStar_cont : Continuous zStar)
    (hS_nonneg : Set.Ici (0 : ℝ) ⊆ S) :
    IsAlmostPeriodic zStar := by
  refine ⟨hzStar_cont, fun ε hε ↦ ?_⟩
  let RB : ℝ := boxMaxRadius B
  let CB : ℝ := k * (3 * RB + 2 * RB * RB)
  have hCB_pos : 0 < CB := by dsimp [CB, RB]; have := boxMaxRadius_pos B; positivity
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
    have hτn_ge : max (-t + L) (-(t + σ) + L) + 1 ≤ τ n :=
      (le_trans hN₀ (Nat.cast_le.mpr hn)).trans (hτ_ge n)
    let s₁ : ℝ := t + τ n
    let s₀ : ℝ := s₁ - L
    have hs₀_nn : 0 ≤ s₀ := by dsimp [s₀, s₁]; linarith [le_max_left (-t + L) (-(t + σ) + L)]
    have hs₀_σ_nn : 0 ≤ s₀ + σ := by
      dsimp [s₀, s₁]; linarith [le_max_right (-t + L) (-(t + σ) + L)]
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
      simpa only [add_zero] using (hzRef_sol s (hs₀_nn.trans hs)).mono
        (Set.Ici_subset_Ici.mpr hs₀_nn)
    have hdini_σ : ∀ s > s₀,
        Real.upperRightDini (fun r ↦ V r (u₁ r) (u₂ r)) s ≤
          ((-c * V s (u₁ s) (u₂ s) + CB * δP : ℝ) : EReal) := by
      intro s hs
      have hup := upperRightDini_lyapunov_shifted_le hS_up hH1 hinv hV_cont hk hV_lip hV_dini
        hs₀S (τ₁ := σ) (τ₂ := 0) (z₁ := u₁) (z₂ := u₂)
        hu₁_sol hu₂_sol (fun r hr ↦ hzRef_mem _ (by linarith))
        (fun r hr ↦ hzRef_mem _ (hs₀_nn.trans hr)) hs
      refine hup.trans (EReal.coe_le_coe_iff.mpr ?_)
      have hp1 := patchField_sub_add_norm_le_of_bound (boxMaxRadius_pos B).le hδP_pos.le hσ_ap
        (abs_apply_le_boxMaxRadius (hzRef_mem (s + σ) (by linarith))) (t := s)
      have hp2 : ‖patchField P (s + 0) (u₂ s) - patchField P s (u₂ s)‖ = 0 := by simp
      have hmul_k := mul_le_mul_of_nonneg_left (add_le_add hp1 hp2.le) hk.le
      dsimp [u₁, u₂, CB, RB] at hmul_k ⊢
      linarith [show k * ((3 * boxMaxRadius B + 2 * boxMaxRadius B * boxMaxRadius B) * δP + 0) =
        k * (3 * boxMaxRadius B + 2 * boxMaxRadius B * boxMaxRadius B) * δP by ring]
    have hs₁_ge : s₀ ≤ s₁ := by dsimp [s₀]; linarith [hL_nn]
    have hV_σ := exp_mul_le_of_upperRightDini_le_add hc (by positivity : 0 ≤ CB * δP)
      (continuousOn_lyapunov_comp_timeDep hS_up hV_cont hk hV_lip hs₀S
        (fun s hs ↦ (hu₁_sol s hs).continuousWithinAt)
        (fun s hs ↦ (hu₂_sol s hs).continuousWithinAt)
        (fun s hs ↦ hzRef_mem _ (by linarith)) (fun s hs ↦ hzRef_mem _ (hs₀_nn.trans hs)))
      hdini_σ s₁ hs₁_ge
    have hexp_le : Real.exp (-c * (s₁ - s₀)) ≤ (η / 2) / MV :=
      (exp_neg_mul_lt_of_ge_log_div hc (half_pos hη_pos) hMV_pos
        (by have := le_max_right 0 ((Real.log (MV / (η / 2)) + 1) / c); dsimp [s₀, L]; linarith)).le
    have hterm1 : V s₀ (u₁ s₀) (u₂ s₀) * Real.exp (-c * (s₁ - s₀)) ≤ η / 2 := by
      calc
        V s₀ (u₁ s₀) (u₂ s₀) * Real.exp (-c * (s₁ - s₀))
            ≤ MV * ((η / 2) / MV) :=
              mul_le_mul (hV_le_MV s₀ hs₀S _ (hzRef_mem _ hs₀_σ_nn) _ (hzRef_mem _ hs₀_nn))
                hexp_le (Real.exp_pos _).le hMV_pos.le
        _ = η / 2 := mul_div_cancel₀ _ hMV_pos.ne'
    have hterm2 : (CB * δP) / c ≤ η / 2 := by
      have h1 := mul_div_two_mul_add_one_le hCB_pos.le (mul_nonneg hc.le hη_pos.le)
      have heq : (CB * δP) / c = (CB * ((c * η) / (2 * (CB + 1)))) / c := rfl
      rw [heq, div_le_iff₀ hc]
      nlinarith [show η / 2 * c = (c * η) / 2 by ring]
    by_contra hgt; push Not at hgt
    have hs₁_nn : 0 ≤ s₁ := hs₀_nn.trans hs₁_ge
    have hle : a ε ≤ V s₁ (zRef (s₁ + σ)) (zRef s₁) :=
      (ha_mono.monotone hgt).trans
        (hV_low s₁ (hS_nonneg hs₁_nn) _ (hzRef_mem _ (by linarith)) _ (hzRef_mem _ hs₁_nn))
    have haε_pos : 0 < a ε := ha_zero ▸ ha_mono hε
    dsimp [u₁, u₂, s₁, η] at hV_σ hterm1 hterm2; linarith
  obtain ⟨T, hT⟩ := exists_nat_ge (max (-t) (-(t + σ)) + 1)
  have hlim1 : Tendsto (fun n ↦ zRef (t + τ n + σ)) atTop (𝓝 (zStar (t + σ))) := by
    have hev : ∀ᶠ n in atTop, zRef (t + τ n + σ) = zSeq n (t + σ) := by
      filter_upwards [eventually_ge_atTop T] with n hn
      have hge : 0 ≤ (t + σ) + τ n := by
        have := (le_trans hT (Nat.cast_le.mpr hn)).trans (hτ_ge n)
        linarith [le_max_right (-t) (-(t + σ))]
      rw [hzSeq_eq n (t + σ) hge, show t + τ n + σ = (t + σ) + τ n by ring]
    have htnd := (hzStar_unif T).tendsto_at
      (show t + σ ∈ Set.Ici (-(T : ℝ)) by
        simp only [Set.mem_Ici]; linarith [le_max_right (-t) (-(t + σ))])
    exact htnd.congr' (hev.mono fun _ h ↦ h.symm)
  have hlim2 : Tendsto (fun n ↦ zRef (t + τ n)) atTop (𝓝 (zStar t)) := by
    have hev : ∀ᶠ n in atTop, zRef (t + τ n) = zSeq n t := by
      filter_upwards [eventually_ge_atTop T] with n hn
      have hge : 0 ≤ t + τ n := by
        have := (le_trans hT (Nat.cast_le.mpr hn)).trans (hτ_ge n)
        linarith [le_max_left (-t) (-(t + σ))]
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
    {B : PositiveBox} (hinv : P.IsPositivelyInvariantOn B.toSet)
    {zRef : ℝ → State}
    (hzRef_mem : ∀ t ≥ 0, zRef t ∈ B.toSet)
    (hzRef_sol : IsSolutionOn P (Set.Ici 0) zRef)
    (V : ℝ → State → State → ℝ)
    (hV_cont : ∀ u ∈ B.toSet, ∀ v ∈ B.toSet, ContinuousOn (fun t ↦ V t u v) S)
    (hV_bounds : ∃ a b : ℝ → ℝ, StrictMono a ∧ Continuous a ∧ a 0 = 0 ∧
      StrictMono b ∧ Continuous b ∧ b 0 = 0 ∧
      ∀ t ∈ S, ∀ u ∈ B.toSet, ∀ v ∈ B.toSet, a ‖u - v‖ ≤ V t u v ∧ V t u v ≤ b ‖u - v‖)
    (hV_lip : ∃ k > 0, ∀ t ∈ S, ∀ u₁ ∈ B.toSet, ∀ v₁ ∈ B.toSet, ∀ u₂ ∈ B.toSet, ∀ v₂ ∈ B.toSet,
      |V t u₁ v₁ - V t u₂ v₂| ≤ k * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    (hV_dini : ∃ c > 0, ∀ t₀ ∈ S, ∀ z₁ z₂ : ℝ → State,
      IsSolutionOn P (Set.Ici t₀) z₁ → IsSolutionOn P (Set.Ici t₀) z₂ →
      (∀ s ≥ t₀, z₁ s ∈ B.toSet) → (∀ s ≥ t₀, z₂ s ∈ B.toSet) →
      ∀ t > t₀, Real.upperRightDini (fun s ↦ V s (z₁ s) (z₂ s)) t ≤
        ((-c * V t (z₁ t) (z₂ t) : ℝ) : EReal)) :
    ∃ zStar : ℝ → State,
      (IsGlobalSolution P zStar ∧
        (∀ t : ℝ, zStar t ∈ B.toSet) ∧
        IsAlmostPeriodic zStar ∧
        (∀ ε > 0, ∃ δ > 0, ∀ t₀ ∈ S, ∀ z : ℝ → State,
          IsSolutionOn P (Set.Ici t₀) z → (∀ s ≥ t₀, z s ∈ B.toSet) →
          ‖z t₀ - zStar t₀‖ < δ → ∀ t ≥ t₀, ‖z t - zStar t‖ < ε) ∧
        (∃ δ₀ > 0, ∀ ε > 0, ∃ T ≥ 0, ∀ t₀ ∈ S, ∀ z : ℝ → State,
          IsSolutionOn P (Set.Ici t₀) z → (∀ s ≥ t₀, z s ∈ B.toSet) →
          ‖z t₀ - zStar t₀‖ < δ₀ → ∀ t ≥ t₀ + T, ‖z t - zStar t‖ < ε)) ∧
      (∀ z₂ : ℝ → State,
        IsGlobalSolution P z₂ → (∀ t : ℝ, z₂ t ∈ B.toSet) → IsAlmostPeriodic z₂ → z₂ = zStar) ∧
      (∀ z₂ : ℝ → State,
        IsGlobalSolution P z₂ → (∀ t : ℝ, z₂ t ∈ B.toSet) → (∀ t L₀ : ℝ, ∃ L ≥ L₀, t - L ∈ S) →
        z₂ = zStar) := by
  obtain ⟨a, b, ha_mono, _, ha_zero, hb_mono, hb_cont, hb_zero, hV_ab⟩ := hV_bounds
  obtain ⟨k, hk, hV_k⟩ := hV_lip
  obtain ⟨c, hc, hV_c⟩ := hV_dini
  let RB : ℝ := boxMaxRadius B
  let CB : ℝ := k * (3 * RB + 2 * RB * RB)
  have hCB_pos : 0 < CB := by dsimp [CB, RB]; have := boxMaxRadius_pos B; positivity
  let MV : ℝ := max (b (2 * RB)) 1
  have hMV_pos : 0 < MV := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnorm_box_le : ∀ u ∈ B.toSet, ∀ v ∈ B.toSet, ‖u - v‖ ≤ 2 * RB := by
    intro u hu v hv
    rw [pi_norm_le_iff_of_nonneg (by dsimp [RB]; have := boxMaxRadius_pos B; positivity)]
    intro i; simpa [Real.norm_eq_abs, RB, two_mul] using (abs_sub (u i) (v i)).trans
      (add_le_add (abs_apply_le_boxMaxRadius hu i) (abs_apply_le_boxMaxRadius hv i))
  have hV_le_MV : ∀ t ∈ S, ∀ u ∈ B.toSet, ∀ v ∈ B.toSet, V t u v ≤ MV := fun t ht u hu v hv ↦
    (hV_ab t ht u hu v hv).2.trans
      ((hb_mono.monotone (hnorm_box_le u hu v hv)).trans (le_max_left _ _))
  choose τ hτ_ge hτ_ap using fun n : ℕ ↦
    exists_common_almostPeriods_params hH1 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) n
  let zSeq : ℕ → ℝ → State := fun n t ↦ if 0 ≤ t + τ n then zRef (t + τ n) else zRef 0
  have hzSeq_eq : ∀ n t, 0 ≤ t + τ n → zSeq n t = zRef (t + τ n) := fun n t ht ↦ by
    dsimp [zSeq]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  have hzSeq_mem : ∀ n : ℕ, ∀ t ≥ -τ n, zSeq n t ∈ B.toSet := fun n t ht ↦ by
    rw [hzSeq_eq n t (by linarith)]; exact hzRef_mem _ (by linarith)
  have hzSeq_sol : ∀ n : ℕ, ∀ t ≥ -τ n,
      HasDerivWithinAt (zSeq n) (patchField P (t + τ n) (zSeq n t)) (Set.Ici (-τ n)) t := by
    intro n t ht
    have hadd : HasDerivWithinAt (fun r ↦ r + τ n) 1 (Set.Ici (-τ n)) t := by
      simpa using ((hasDerivAt_id t).add_const (τ n)).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun r ↦ zRef (r + τ n))
        (patchField P (t + τ n) (zRef (t + τ n))) (Set.Ici (-τ n)) t := by
      have hsc := HasDerivWithinAt.scomp t
        (hzRef_sol (t + τ n) (by simp only [Set.mem_Ici]; linarith))
        hadd (fun s hs ↦ by simp only [Set.mem_Ici] at hs ⊢; linarith)
      simpa only [Function.comp_def, one_smul] using hsc
    have hcongr : EqOn (zSeq n) (fun s ↦ zRef (s + τ n)) (Set.Ici (-τ n)) := fun s hs ↦ by
      simp only [Set.mem_Ici] at hs; exact hzSeq_eq n s (by linarith)
    rw [hcongr ht]; exact hcomp.congr hcongr (hcongr ht)
  have hzSeq_cauchy : ∀ T : ℕ, UniformCauchySeqOn zSeq atTop (Set.Ici (-(T : ℝ))) := by
    intro T
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let η : ℝ := a ε / 2
    have hη_pos : 0 < η := half_pos (ha_zero ▸ ha_mono hε)
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (by positivity : 0 < (η / 2) / (4 * (CB / c + 1)))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((T : ℝ) + (Real.log (MV / (η / 2)) + 1) / c)
    refine ⟨max (max T N₁) N₂, fun n hn m hm t ht ↦ ?_⟩
    have hnT : (T : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr ((le_max_left T N₁).trans ((le_max_left _ N₂).trans hn))
    have hmT : (T : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr ((le_max_left T N₁).trans ((le_max_left _ N₂).trans hm))
    let μ : ℝ := min (τ n) (τ m)
    have hμ_ge_T : (T : ℝ) ≤ μ := le_min (hnT.trans (hτ_ge n)) (hmT.trans (hτ_ge m))
    have hμ_ge_N2 : (N₂ : ℝ) ≤ μ :=
      le_min ((Nat.cast_le.mpr ((le_max_right _ N₂).trans hn)).trans (hτ_ge n))
             ((Nat.cast_le.mpr ((le_max_right _ N₂).trans hm)).trans (hτ_ge m))
    have hτn_μ : 0 ≤ τ n - μ := sub_nonneg.mpr (min_le_left _ _)
    have hτm_μ : 0 ≤ τ m - μ := sub_nonneg.mpr (min_le_right _ _)
    let w₁ : ℝ → State := fun s ↦ zRef (s + (τ n - μ))
    let w₂ : ℝ → State := fun s ↦ zRef (s + (τ m - μ))
    have hw₁_mem : ∀ s ≥ (0 : ℝ), w₁ s ∈ B.toSet := fun s hs ↦ hzRef_mem _ (by linarith)
    have hw₂_mem : ∀ s ≥ (0 : ℝ), w₂ s ∈ B.toSet := fun s hs ↦ hzRef_mem _ (by linarith)
    have hw₁_sol : ∀ s ≥ (0 : ℝ),
        HasDerivWithinAt w₁ (patchField P (s + (τ n - μ)) (w₁ s)) (Set.Ici 0) s := by
      intro s hs
      have hadd : HasDerivWithinAt (fun r ↦ r + (τ n - μ)) 1 (Set.Ici 0) s := by
        simpa using ((hasDerivAt_id s).add_const (τ n - μ)).hasDerivWithinAt
      have hsc := HasDerivWithinAt.scomp s
        (hzRef_sol (s + (τ n - μ)) (by simp only [Set.mem_Ici]; linarith))
        hadd (fun r hr ↦ by simp only [Set.mem_Ici] at hr ⊢; linarith)
      simpa only [Function.comp_def, one_smul] using hsc
    have hw₂_sol : ∀ s ≥ (0 : ℝ),
        HasDerivWithinAt w₂ (patchField P (s + (τ m - μ)) (w₂ s)) (Set.Ici 0) s := by
      intro s hs
      have hadd : HasDerivWithinAt (fun r ↦ r + (τ m - μ)) 1 (Set.Ici 0) s := by
        simpa using ((hasDerivAt_id s).add_const (τ m - μ)).hasDerivWithinAt
      have hsc := HasDerivWithinAt.scomp s
        (hzRef_sol (s + (τ m - μ)) (by simp only [Set.mem_Ici]; linarith))
        hadd (fun r hr ↦ by simp only [Set.mem_Ici] at hr ⊢; linarith)
      simpa only [Function.comp_def, one_smul] using hsc
    have hshift_ap : IsCommonAlmostPeriod P (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) (τ n - μ) ∧
        IsCommonAlmostPeriod P (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) (τ m - μ) := by
      have hsub := isCommonAlmostPeriod_sub (hτ_ap n) (hτ_ap m)
      have hsub_neg := isCommonAlmostPeriod_neg hsub
      rcases le_total (τ n) (τ m) with hnm | hmn
      · have hμ : μ = τ n := min_eq_left hnm
        rw [hμ, sub_self]
        refine ⟨fun t ↦ ?_, ?_⟩
        · simp only [add_zero, sub_self, abs_zero]
          refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
            by positivity, by positivity, by positivity, by positivity, by positivity,
              by positivity,
            by positivity, by positivity, by positivity⟩
        · convert hsub_neg using 2; ring
      · have hμ : μ = τ m := min_eq_right hmn
        rw [hμ, sub_self]
        refine ⟨hsub, fun t ↦ ?_⟩
        simp only [add_zero, sub_self, abs_zero]
        refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
          by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
          by positivity, by positivity, by positivity⟩
    let M_nm : ℝ := CB * (2 * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)))
    have h0S : (0 : ℝ) ∈ S := hS_nonneg le_rfl
    have hdini_nm : ∀ s > (0 : ℝ),
        Real.upperRightDini (fun r ↦ V r (w₁ r) (w₂ r)) s ≤
          ((-c * V s (w₁ s) (w₂ s) + M_nm : ℝ) : EReal) := by
      intro s hs
      have hup := upperRightDini_lyapunov_shifted_le hS_up hH1 hinv hV_cont hk hV_k hV_c
        h0S (τ₁ := τ n - μ) (τ₂ := τ m - μ) (z₁ := w₁) (z₂ := w₂)
        hw₁_sol hw₂_sol hw₁_mem hw₂_mem hs
      refine hup.trans (EReal.coe_le_coe_iff.mpr ?_)
      have hp1 := patchField_sub_add_norm_le_of_bound (boxMaxRadius_pos B).le
        (by positivity) hshift_ap.1 (abs_apply_le_boxMaxRadius (hw₁_mem s hs.le)) (t := s)
      have hp2 := patchField_sub_add_norm_le_of_bound (boxMaxRadius_pos B).le
        (by positivity) hshift_ap.2 (abs_apply_le_boxMaxRadius (hw₂_mem s hs.le)) (t := s)
      dsimp [M_nm, CB, RB] at hp1 hp2 ⊢; nlinarith
    have htμ_nn : 0 ≤ t + μ := by have : -(T : ℝ) ≤ t := ht; linarith
    have hV_bound := exp_mul_le_of_upperRightDini_le_add hc (by dsimp [M_nm]; positivity)
      (continuousOn_lyapunov_comp_timeDep hS_up hV_cont hk hV_k h0S
        (fun s hs ↦ (hw₁_sol s hs).continuousWithinAt)
        (fun s hs ↦ (hw₂_sol s hs).continuousWithinAt) hw₁_mem hw₂_mem)
      hdini_nm (t + μ) htμ_nn
    have hexp_le : Real.exp (-c * (t + μ - 0)) ≤ (η / 2) / MV := by
      have ht' : -(T : ℝ) ≤ t := ht
      exact (exp_neg_mul_lt_of_ge_log_div hc (half_pos hη_pos) hMV_pos
        (by linarith [hN₂])).le
    have hterm1 : V 0 (w₁ 0) (w₂ 0) * Real.exp (-c * (t + μ - 0)) ≤ η / 2 := by
      calc
        V 0 (w₁ 0) (w₂ 0) * Real.exp (-c * (t + μ - 0))
            ≤ MV * ((η / 2) / MV) :=
              mul_le_mul (hV_le_MV 0 h0S _ (hw₁_mem 0 le_rfl) _ (hw₂_mem 0 le_rfl))
                hexp_le (Real.exp_pos _).le hMV_pos.le
        _ = η / 2 := mul_div_cancel₀ _ hMV_pos.ne'
    have hterm2 : M_nm / c ≤ η / 2 := by
      have hn1_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by have : (N₁ : ℝ) ≤ (n : ℝ) :=
                Nat.cast_le.mpr ((le_max_right T N₁).trans ((le_max_left _ N₂).trans hn))
              linarith)
      have hm1_le : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by have : (N₁ : ℝ) ≤ (m : ℝ) :=
                Nat.cast_le.mpr ((le_max_right T N₁).trans ((le_max_left _ N₂).trans hm))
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
      have hnt : 0 ≤ t + τ n := by linarith [htμ_nn, min_le_left (τ n) (τ m)]
      rw [hzSeq_eq n t hnt]
      dsimp [w₁]
      congr 1; ring
    have hw_zSeq_m : w₂ (t + μ) = zSeq m t := by
      have hmt : 0 ≤ t + τ m := by linarith [htμ_nn, min_le_right (τ n) (τ m)]
      rw [hzSeq_eq m t hmt]
      dsimp [w₂]
      congr 1; ring
    rw [dist_eq_norm]
    by_contra hgt; push Not at hgt
    have hV_low_nm : a ε ≤ V (t + μ) (w₁ (t + μ)) (w₂ (t + μ)) := by
      have h1 := hV_ab (t + μ) htμS _ (hw₁_mem (t + μ) htμ_nn) _ (hw₂_mem (t + μ) htμ_nn) |>.1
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
  have hzStar_box : ∀ t : ℝ, zStar t ∈ B.toSet := by
    intro t; obtain ⟨T, hT⟩ := exists_nat_ge (-t)
    refine B.isCompact_toSet.isClosed.mem_of_tendsto
      ((hzStar_unif T).tendsto_at (by simp only [Set.mem_Ici]; linarith)) ?_
    filter_upwards [eventually_ge_atTop T] with n hn
    exact hzSeq_mem n t
      (by have : (T : ℝ) ≤ τ n := (Nat.cast_le.mpr hn).trans (hτ_ge n); linarith)
  have hzStar_cont : Continuous zStar := by
    rw [continuous_iff_continuousAt]; intro t; obtain ⟨T, hT⟩ := exists_nat_ge (-t + 1)
    have hcont_on : ContinuousOn zStar (Set.Ici (-(T : ℝ))) := by
      refine (hzStar_unif T).continuousOn (Filter.Eventually.frequently ?_)
      filter_upwards [eventually_ge_atTop T] with n hn s hs
      simp only [Set.mem_Ici] at hs
      have hsn : -(τ n) ≤ s := by
        have : (T : ℝ) ≤ τ n := (Nat.cast_le.mpr hn).trans (hτ_ge n); linarith
      exact (hzSeq_sol n s hsn).continuousWithinAt.mono fun x hx ↦ by
        simp only [Set.mem_Ici] at hx ⊢
        have : (T : ℝ) ≤ τ n := (Nat.cast_le.mpr hn).trans (hτ_ge n); linarith
    exact (hcont_on t (by simp only [Set.mem_Ici]; linarith)).continuousAt
      (Ici_mem_nhds (by linarith))
  have hzStar_sol : IsGlobalSolution P zStar :=
    yoshizawa_limit_isGlobalSolution hH1 hτ_ge hτ_ap hzSeq_mem hzSeq_sol
      hzStar_unif hzStar_box hzStar_cont
  have hzStar_ap : IsAlmostPeriodic zStar :=
    yoshizawa_limit_isAlmostPeriodic hS_up hH1 hinv hV_cont ha_mono ha_zero
      (fun t ht u hu v hv ↦ (hV_ab t ht u hu v hv).1) hk hV_k hc hV_c hMV_pos hV_le_MV
      hzRef_mem hzRef_sol hτ_ge hzSeq_eq hzStar_unif hzStar_cont hS_nonneg
  have hV_decay_sol : ∀ {t₀ : ℝ}, t₀ ∈ S → ∀ {z : ℝ → State},
      IsSolutionOn P (Set.Ici t₀) z → (∀ s ≥ t₀, z s ∈ B.toSet) →
      ∀ t ≥ t₀, a ‖z t - zStar t‖ ≤ b ‖z t₀ - zStar t₀‖ * Real.exp (-c * (t - t₀)) := by
    intro t₀ ht₀ z hz_sol hz_box t ht
    have hexp := exp_mul_le_of_upperRightDini_le
      (continuousOn_lyapunov_comp_timeDep hS_up hV_cont hk hV_k ht₀
        (fun s hs ↦ (hz_sol s hs).continuousWithinAt)
        hzStar_cont.continuousOn hz_box (fun s _ ↦ hzStar_box s))
      (hV_c t₀ ht₀ z zStar hz_sol (hzStar_sol.isSolutionOn (Set.Ici t₀))
        hz_box (fun s _ ↦ hzStar_box s))
      t ht
    exact (hV_ab t (hS_up ht₀ ht) (z t) (hz_box t ht) (zStar t) (hzStar_box t)).1.trans
      (hexp.trans (mul_le_mul_of_nonneg_right
        (hV_ab t₀ ht₀ (z t₀) (hz_box t₀ le_rfl) (zStar t₀) (hzStar_box t₀)).2
        (Real.exp_pos _).le))
  have hzStar_us : ∀ ε > 0, ∃ δ > 0, ∀ t₀ ∈ S, ∀ z : ℝ → State,
      IsSolutionOn P (Set.Ici t₀) z → (∀ s ≥ t₀, z s ∈ B.toSet) →
      ‖z t₀ - zStar t₀‖ < δ → ∀ t ≥ t₀, ‖z t - zStar t‖ < ε := by
    intro ε hε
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
          hV_decay_sol ht₀ hz_sol hz_box t ht
        _ ≤ b ‖z t₀ - zStar t₀‖ * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sub_nonneg.mpr ht)))
          (hb_zero ▸ hb_mono.monotone (norm_nonneg _))
        _ < a ε := by linarith
    by_contra hge; push Not at hge; exact not_lt_of_ge (ha_mono.monotone hge) hlt_a
  have hzStar_ua : ∃ δ₀ > 0, ∀ ε > 0, ∃ T ≥ 0, ∀ t₀ ∈ S, ∀ z : ℝ → State,
      IsSolutionOn P (Set.Ici t₀) z → (∀ s ≥ t₀, z s ∈ B.toSet) →
      ‖z t₀ - zStar t₀‖ < δ₀ → ∀ t ≥ t₀ + T, ‖z t - zStar t‖ < ε := by
    refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
    have haε_pos : 0 < a ε := ha_zero ▸ ha_mono hε
    have hb1_pos : 0 < b 1 := hb_zero ▸ hb_mono zero_lt_one
    let T : ℝ := max 0 ((Real.log (b 1 / a ε) + 1) / c)
    refine ⟨T, le_max_left _ _, fun t₀ ht₀ z hz_sol hz_box hinit t ht ↦ ?_⟩
    have hexp_lt : Real.exp (-c * (t - t₀)) < a ε / b 1 :=
      (Real.exp_le_exp.mpr (by nlinarith [le_max_left 0 ((Real.log (b 1 / a ε) + 1) / c)])).trans_lt
        (exp_neg_mul_lt_of_ge_log_div hc haε_pos hb1_pos
          (le_max_right 0 ((Real.log (b 1 / a ε) + 1) / c)))
    have hlt_a : a ‖z t - zStar t‖ < a ε := by
      calc
        a ‖z t - zStar t‖ ≤ b ‖z t₀ - zStar t₀‖ * Real.exp (-c * (t - t₀)) :=
          hV_decay_sol ht₀ hz_sol hz_box t
            (by linarith [le_max_left 0 ((Real.log (b 1 / a ε) + 1) / c)])
        _ ≤ b 1 * Real.exp (-c * (t - t₀)) :=
          mul_le_mul_of_nonneg_right (hb_mono.monotone hinit.le) (Real.exp_pos _).le
        _ < b 1 * (a ε / b 1) := mul_lt_mul_of_pos_left hexp_lt hb1_pos
        _ = a ε := mul_div_cancel₀ _ hb1_pos.ne'
    by_contra hge; push Not at hge; exact not_lt_of_ge (ha_mono.monotone hge) hlt_a
  refine ⟨zStar, ⟨hzStar_sol, hzStar_box, hzStar_ap, hzStar_us, hzStar_ua⟩, ?_, ?_⟩
  · intro z₂ hz₂_sol hz₂_box hz₂_ap
    ext t i
    have hnorm_zero : ‖z₂ t - zStar t‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have ha_eps3 : 0 < a (ε / 3) := ha_zero ▸ ha_mono (by positivity)
      have hb_pos : 0 < b (2 * RB) + 1 := by
        have : 0 ≤ b (2 * RB) := hb_zero ▸ hb_mono.monotone
          (by dsimp [RB]; have := boxMaxRadius_pos B; positivity)
        linarith
      let L : ℝ := max 0 ((Real.log ((b (2 * RB) + 1) / a (ε / 3)) + 1) / c)
      let pair : ℝ → Fin 2 → Fin 4 → ℝ := fun s i ↦ if i = 0 then z₂ s else zStar s
      have hpair_ap : IsAlmostPeriodic pair := by
        refine ⟨continuous_pi fun j ↦ ?_, fun δ hδ ↦ ?_⟩
        · fin_cases j
          · simpa [pair] using hz₂_ap.continuous
          · simpa [pair] using hzStar_ap.continuous
        · have hz2_bdd : ∀ ε₀ > 0, IsRelativelyDense (almostPeriods z₂ ε₀) := hz₂_ap.2
          have hzS_bdd : ∀ ε₀ > 0, IsRelativelyDense (almostPeriods zStar ε₀) := hzStar_ap.2
          let pair' : ℝ → Fin 8 → ℝ := fun s k ↦
            if hk : k.1 < 4 then z₂ s ⟨k.1, hk⟩ else zStar s ⟨k.1 - 4, by omega⟩
          have hpair'_ap : IsAlmostPeriodic pair' := by
            refine isAlmostPeriodic_pi fun k ↦ ?_
            dsimp [pair']
            split_ifs with hk
            · have hcmp : IsAlmostPeriodic (fun t ↦ z₂ t ⟨k.1, hk⟩) := by
                refine ⟨(continuous_apply _).comp hz₂_ap.continuous, fun η hη ↦ ?_⟩
                exact (hz2_bdd η hη).mono fun τ hτ t ↦
                  (Real.norm_eq_abs _ ▸ norm_le_pi_norm (z₂ (t + τ) - z₂ t) ⟨k.1, hk⟩).trans
                    ((dist_eq_norm _ _).symm.trans_le (mem_almostPeriods_iff.mp hτ t))
              exact hcmp
            · have hcmp : IsAlmostPeriodic (fun t ↦ zStar t ⟨k.1 - 4, by omega⟩) := by
                refine ⟨(continuous_apply _).comp hzStar_ap.continuous, fun η hη ↦ ?_⟩
                exact (hzS_bdd η hη).mono fun τ hτ t ↦
                  (Real.norm_eq_abs _ ▸ norm_le_pi_norm (zStar (t + τ) - zStar t)
                    ⟨k.1 - 4, by omega⟩).trans
                    ((dist_eq_norm _ _).symm.trans_le (mem_almostPeriods_iff.mp hτ t))
              exact hcmp
          refine (hpair'_ap.2 δ hδ).mono fun τ hτ t ↦ ?_
          rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hδ.le]
          intro j
          rw [pi_norm_le_iff_of_nonneg hδ.le]
          intro r
          have hτp := (dist_eq_norm _ _).symm.trans_le (mem_almostPeriods_iff.mp hτ t)
          fin_cases j
          · have hnorm_r := norm_le_pi_norm (pair' (t + τ) - pair' t) ⟨r.1, by omega⟩
            simpa [pair, pair', r.isLt] using hnorm_r.trans hτp
          · have hnorm_r := norm_le_pi_norm (pair' (t + τ) - pair' t) ⟨r.1 + 4, by omega⟩
            have hnot : ¬ (r.1 + 4 < 4) := by omega
            simpa [pair, pair', hnot] using hnorm_r.trans hτp
      obtain ⟨τ, hτ_ge_L, hτ_mem⟩ :=
        hpair_ap.exists_mem_almostPeriods_ge (by positivity : (0 : ℝ) < ε / 3) (L - t)
      have htτL : 0 ≤ t + τ - L := by linarith
      have htτL_S : t + τ - L ∈ S := hS_nonneg htτL
      have hexp_lt : Real.exp (-c * (t + τ - (t + τ - L))) <
          a (ε / 3) / (b (2 * RB) + 1) := by
        rw [sub_sub_cancel]
        exact exp_neg_mul_lt_of_ge_log_div hc ha_eps3 hb_pos
          (le_max_right 0 ((Real.log ((b (2 * RB) + 1) / a (ε / 3)) + 1) / c))
      have hlt_a : a ‖z₂ (t + τ) - zStar (t + τ)‖ < a (ε / 3) := by
        calc
          a ‖z₂ (t + τ) - zStar (t + τ)‖
              ≤ b ‖z₂ (t + τ - L) - zStar (t + τ - L)‖ *
                  Real.exp (-c * (t + τ - (t + τ - L))) :=
                hV_decay_sol htτL_S (hz₂_sol.isSolutionOn (Set.Ici (t + τ - L)))
                  (fun s _ ↦ hz₂_box s) (t + τ)
                  (by linarith [le_max_left 0 ((Real.log ((b (2 * RB) + 1) / a (ε / 3)) + 1) / c)])
          _ ≤ (b (2 * RB) + 1) * Real.exp (-c * (t + τ - (t + τ - L))) :=
              mul_le_mul_of_nonneg_right
                ((hb_mono.monotone (hnorm_box_le _ (hz₂_box _) _ (hzStar_box _))).trans
                  (by linarith))
                (Real.exp_pos _).le
          _ < (b (2 * RB) + 1) * (a (ε / 3) / (b (2 * RB) + 1)) :=
              mul_lt_mul_of_pos_left hexp_lt hb_pos
          _ = a (ε / 3) := mul_div_cancel₀ _ hb_pos.ne'
      have hmid_lt : ‖z₂ (t + τ) - zStar (t + τ)‖ < ε / 3 := by
        by_contra hge; push Not at hge; exact not_lt_of_ge (ha_mono.monotone hge) hlt_a
      have hpair_dist : ‖pair (t + τ) - pair t‖ ≤ ε / 3 :=
        (dist_eq_norm _ _).symm.trans_le (mem_almostPeriods_iff.mp hτ_mem t)
      have hz₂_diff : ‖z₂ (t + τ) - z₂ t‖ ≤ ε / 3 := by
        have := norm_le_pi_norm (pair (t + τ) - pair t) 0
        simpa [pair] using this.trans hpair_dist
      have hzStar_diff : ‖zStar (t + τ) - zStar t‖ ≤ ε / 3 := by
        have := norm_le_pi_norm (pair (t + τ) - pair t) 1
        simpa [pair] using this.trans hpair_dist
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
  · intro z₂ hz₂_sol hz₂_box hS_shift
    ext t i
    have hnorm_zero : ‖z₂ t - zStar t‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have haε_pos : 0 < a ε := ha_zero ▸ ha_mono hε
      have hb1_pos : 0 < b (2 * RB) + 1 := by
        have : 0 ≤ b (2 * RB) := hb_zero ▸ hb_mono.monotone
          (by dsimp [RB]; have := boxMaxRadius_pos B; positivity)
        linarith
      let L₀ : ℝ := max 0 ((Real.log ((b (2 * RB) + 1) / a ε) + 1) / c)
      obtain ⟨L₁, hL₁_ge0, htL_S⟩ := hS_shift t L₀
      have hexp_lt : Real.exp (-c * (t - (t - L₁))) < a ε / (b (2 * RB) + 1) := by
        rw [sub_sub_cancel]
        exact (Real.exp_le_exp.mpr (by nlinarith [le_max_left 0 ((Real.log ((b (2 * RB) +
          1) / a ε) + 1) / c)])).trans_lt
          (exp_neg_mul_lt_of_ge_log_div hc haε_pos hb1_pos
            (le_max_right 0 ((Real.log ((b (2 * RB) + 1) / a ε) + 1) / c)))
      have hlt_a : a ‖z₂ t - zStar t‖ < a ε := by
        calc
          a ‖z₂ t - zStar t‖ ≤ b ‖z₂ (t - L₁) - zStar (t - L₁)‖ * Real.exp (-c * (t - (t - L₁))) :=
            hV_decay_sol htL_S (hz₂_sol.isSolutionOn (Set.Ici (t - L₁))) (fun s _ ↦ hz₂_box s) t
              (by linarith [le_max_left 0 ((Real.log ((b (2 * RB) + 1) / a ε) + 1) / c)])
          _ ≤ (b (2 * RB) + 1) * Real.exp (-c * (t - (t - L₁))) :=
              mul_le_mul_of_nonneg_right
                ((hb_mono.monotone (hnorm_box_le _ (hz₂_box _) _ (hzStar_box _))).trans
                  (by linarith))
                (Real.exp_pos _).le
          _ < (b (2 * RB) + 1) * (a ε / (b (2 * RB) + 1)) := mul_lt_mul_of_pos_left hexp_lt hb1_pos
          _ = a ε := mul_div_cancel₀ _ hb1_pos.ne'
      by_contra hgt; push Not at hgt; exact not_lt_of_ge (ha_mono.monotone hgt.le) hlt_a
    have hi_zero : |z₂ t i - zStar t i| ≤ 0 := by
      have := norm_le_pi_norm (z₂ t - zStar t) i
      rwa [hnorm_zero, Pi.sub_apply, Real.norm_eq_abs] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hi_zero)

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
  obtain ⟨zStar, hprops, huniq, _⟩ := yoshizawa_core
    (S := Set.Ici (0 : ℝ)) (fun ha hab ↦ le_trans ha hab) Set.Subset.rfl
    hH1 hinv hzRef_mem hzRef_sol V hV_cont hV_bounds hV_lip hV_dini
  exact ⟨zStar, hprops, huniq⟩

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
  obtain ⟨a, b, ha_mono, ha_cont, ha_zero, hb_mono, hb_cont, hb_zero, hV_ab⟩ := hV_bounds
  obtain ⟨k, hk, hV_k⟩ := hV_lip
  obtain ⟨c, hc, hV_c⟩ := hV_dini
  obtain ⟨zStar, ⟨hsol, hbox, hap, hus, hua⟩, _, huniq⟩ := yoshizawa_core
    (S := Set.univ) (fun _ _ ↦ Set.mem_univ _) (Set.subset_univ _)
    hH1 hinv hzRef_mem hzRef_sol (fun _ ↦ V)
    (fun _ _ _ _ ↦ continuousOn_const)
    ⟨a, b, ha_mono, ha_cont, ha_zero, hb_mono, hb_cont, hb_zero, fun _ _ ↦ hV_ab⟩
    ⟨k, hk, fun _ _ ↦ hV_k⟩
    ⟨c, hc, fun t₀ _ ↦ hV_c t₀⟩
  refine ⟨zStar, ⟨hsol, hbox, hap,
    fun ε hε ↦ let ⟨δ, hδ, H⟩ := hus ε hε; ⟨δ, hδ, fun t₀ ↦ H t₀ (Set.mem_univ _)⟩,
    let ⟨δ₀, hδ₀, H⟩ := hua; ⟨δ₀, hδ₀, fun ε hε ↦ let ⟨T, hT, HT⟩ := H ε hε
      ⟨T, hT, fun t₀ ↦ HT t₀ (Set.mem_univ _)⟩⟩⟩,
    fun z₂ hz₂_sol hz₂_box ↦ huniq z₂ hz₂_sol hz₂_box fun _ L₀ ↦ ⟨L₀, le_rfl, Set.mem_univ _⟩⟩

end YoshizawaBox

end Papers.arxiv_1303_4807

