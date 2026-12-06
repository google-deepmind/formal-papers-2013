module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo B. Kish, "Enhanced secure key
   exchange systems based on the Johnson-noise scheme", arXiv:1302.3901,
   https://arxiv.org/abs/1302.3901, DOI: https://doi.org/10.2478/mms-2013-0017. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1302_3901.GaussianSecurity

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.FunctionalLimit.Donsker
import TauCeti.Probability.Process.HittingTime

/-!
# Transient Protocol for Practically-Perfect Security

This module formalizes Section 8 and Eq. (22) of Laszlo B. Kish, *"Enhanced secure key exchange
systems based on the Johnson-noise scheme"* (`arXiv:1302.3901`, `paper.md:233–251`).

## Main definitions

* `transientInitResistance`: initial midpoint resistance `R_A(0) = R_B(0) = (R_L + R_H) / 2`
  (Eq. (22), `paper.md:241`).
* `reachedTarget`, `stopAtTarget`: continuous-time target-hitting predicate over `[0, t_r]` and
  stopped trajectory operator for a continuous-time resistance process (`paper.md:246–248`).
* `reflectMid`: reflection of a continuous-time resistance trajectory about `(R_L + R_H) / 2`.
* `adiabaticVarianceProfile`: continuous-time trajectory of instantaneous adiabatic channel voltage
  and current mean-square levels.

## Main results

* `transientInitResistance_pos`, `transientInitResistance_mem_Ioo`,
  `transientInitResistance_dist_eq`: positivity, interior midpoint property, and equal distance
  to `R_L` and `R_H` (Eq. (22)).
* `transientInit_channelMeanSq`, `adiabatic_path_equilibrium`: target-independent initial
  equilibration and instantaneous adiabatic thermal power balance + channel-law symmetry along
  every positive continuous-time resistance trajectory.
* `stopAtTarget_continuous`: stopping a continuous resistance trajectory upon hitting a target
  preserves path continuity.
* `transient_hitting_prob_eq_of_symmetric`: for any continuous-time resistance process whose law is
  symmetric under reflection about `(R_L + R_H) / 2`, the hitting probabilities for `R_L` and
  `R_H` within `[0, t_r]` are equal.
* `transient_accept_prob_LH_eq_HL`, `transient_observable_law_LH_eq_HL`,
  `transient_restricted_observable_law_LH_eq_HL`: for any independent identically distributed
  continuous-time resistance processes `(W_A, W_B)` with continuous sample paths, both the
  completion/cancellation probability and the continuous-time law of every symmetric adiabatic
  observable (both unconditional and restricted to non-cancelled runs) are identical under `LH` and
  `HL`.
* `transient_adiabaticVarianceProfile_klDiv_eq_zero`: zero KL divergence between the `LH` and `HL`
  non-cancelled continuous-time adiabatic channel variance profile laws (`paper.md:244–248`).
* `transient_alt_balanced_bits`, `transient_alt_observable_law_eq`,
  `transient_alt_adiabaticVarianceProfile_klDiv_eq_zero`: alternative endpoint-difference transient
  protocol (`paper.md:250`) with balanced key bits and zero `klDiv` for symmetric observables.
* `transient_randomWalk_nonvacuity_witness`: concrete continuous-time clamped Brownian resistance
  walk witness on Wiener space (`stdWienerInfinitePi.prod stdWienerInfinitePi`) starting at
  `(2 + 4) / 2 = 3`, everywhere strictly positive (`≥ 1`), symmetric about `3`, with strictly
  non-degenerate hitting and completion probabilities (`0 < p < 1`).
-/

public section

namespace Papers.arxiv_1302_3901

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

section MidpointAndAdiabaticEquilibrium

/-- Initial resistance `R_A(0) = R_B(0) = (R_L + R_H) / 2` shared by Alice and Bob at the start
of each KLJN clock period in the transient protocol (Eq. (22), `paper.md:241`). -/
@[expose, nolint defsWithUnderscore] noncomputable def transientInitResistance
    (R_L R_H : ℝ) : ℝ :=
  (R_L + R_H) / 2

/-- The initial midpoint resistance is positive whenever `R_L, R_H > 0`. -/
theorem transientInitResistance_pos {R_L R_H : ℝ} (hL : 0 < R_L) (hH : 0 < R_H) :
    0 < transientInitResistance R_L R_H := by
  unfold transientInitResistance
  linarith

/-- The initial midpoint resistance lies strictly between `R_L` and `R_H` whenever `R_L < R_H`. -/
theorem transientInitResistance_mem_Ioo {R_L R_H : ℝ} (hlt : R_L < R_H) :
    R_L < transientInitResistance R_L R_H ∧ transientInitResistance R_L R_H < R_H := by
  unfold transientInitResistance
  constructor <;> linarith

/-- The initial midpoint is equidistant from `R_L` and `R_H`. -/
theorem transientInitResistance_dist_eq {R_L R_H : ℝ} (hlt : R_L < R_H) :
    |transientInitResistance R_L R_H - R_L| = (R_H - R_L) / 2 ∧
      |transientInitResistance R_L R_H - R_H| = (R_H - R_L) / 2 := by
  unfold transientInitResistance
  have h1 : (R_L + R_H) / 2 - R_L = (R_H - R_L) / 2 := by ring
  have h2 : (R_L + R_H) / 2 - R_H = -((R_H - R_L) / 2) := by ring
  have hpos : 0 ≤ (R_H - R_L) / 2 := by linarith
  rw [h1, h2, abs_neg, abs_of_nonneg hpos]
  exact ⟨rfl, rfl⟩

/-- Initial equilibration channel moments and power balance at `R_A(0) = R_B(0) = (R_L + R_H) / 2`
(`paper.md:241–244`): both mean-square channel levels depend only on `R_L + R_H` (not on the
preselected bit targets), and net power flow is zero. -/
theorem transientInit_channelMeanSq {k T_eff Δf R_L R_H : ℝ} (hL : 0 < R_L) (hH : 0 < R_H) :
    channelVoltageMeanSq k T_eff Δf
        (transientInitResistance R_L R_H) (transientInitResistance R_L R_H) =
      k * T_eff * (R_L + R_H) * Δf ∧
    channelCurrentMeanSq k T_eff Δf
        (transientInitResistance R_L R_H) (transientInitResistance R_L R_H) =
      4 * k * T_eff / (R_L + R_H) * Δf ∧
    transferredPower k T_eff Δf
        (transientInitResistance R_L R_H) (transientInitResistance R_L R_H) =
      k * T_eff * Δf := by
  have hmid : transientInitResistance R_L R_H ≠ 0 := (transientInitResistance_pos hL hH).ne'
  have hsum : R_L + R_H ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [channelVoltageMeanSq_diag _ _ _ _ hmid]
    unfold transientInitResistance
    ring
  · rw [channelCurrentMeanSq_diag _ _ _ _ hmid]
    unfold transientInitResistance
    field_simp [hsum]
    ring
  · rw [transferredPower_eq _ _ _ _ _ hmid]
    unfold transientInitResistance
    field_simp [hsum]
    ring

/-- Adiabatic thermal equilibrium along arbitrary positive continuous-time resistance trajectories
`(R_A(t), R_B(t))` (`paper.md:244`): at every time `t`, power flow between Alice and Bob is
balanced and the instantaneous Gaussian channel law is symmetric under swapping
`R_A(t)` and `R_B(t)`. -/
theorem adiabatic_path_equilibrium {k T_eff Δf : ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf)
    (R_A R_B : ℝ → ℝ) (hA : ∀ t, 0 < R_A t) (hB : ∀ t, 0 < R_B t) (t : ℝ) :
    transferredPower k T_eff Δf (R_A t) (R_B t) =
        transferredPower k T_eff Δf (R_B t) (R_A t) ∧
      kljnChannelLaw k T_eff Δf (R_A t) (R_B t) =
        kljnChannelLaw k T_eff Δf (R_B t) (R_A t) :=
  ⟨transferredPower_comm k T_eff Δf (R_A t) (R_B t) (hA t).ne' (hB t).ne',
    kljnChannelLaw_comm hk hT hΔ (hA t) (hB t)⟩

end MidpointAndAdiabaticEquilibrium

section ContinuousTimeRandomWalk

/-- Predicate asserting that a continuous-time resistance trajectory `w : ℝ≥0 → ℝ` reaches `target`
within the pre-agreed time period `[0, t_r]` (`paper.md:246–248`). -/
@[expose, nolint defsWithUnderscore] def reachedTarget
    (t_r : ℝ≥0) (target : ℝ) (w : ℝ≥0 → ℝ) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ≥0) t_r, w t = target

/-- Stopped continuous-time resistance trajectory (`paper.md:246`): follows `w` until `target` is
first hit, and remains constant at `target` thereafter. -/
@[expose, nolint defsWithUnderscore] noncomputable def stopAtTarget
    (target : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := by
  classical
  exact if ∃ s ∈ Set.Icc (0 : ℝ≥0) t, w s = target then target else w t

/-- Once a continuous-time trajectory `w` reaches `target` at time `s`, the stopped trajectory
equals `target` for all `t ≥ s`. -/
theorem stopAtTarget_eq_of_reached_le {target : ℝ} {w : ℝ≥0 → ℝ}
    {s t : ℝ≥0} (hst : s ≤ t) (hs : w s = target) :
    stopAtTarget target w t = target := by
  classical
  unfold stopAtTarget
  split_ifs with h
  · rfl
  · exact absurd ⟨s, ⟨zero_le, hst⟩, hs⟩ h

/-- If `w` reaches `target` within `[0, t_r]`, the stopped trajectory equals `target` at `t_r`. -/
theorem stopAtTarget_last_of_reached {t_r : ℝ≥0} {target : ℝ} {w : ℝ≥0 → ℝ}
    (h : reachedTarget t_r target w) :
    stopAtTarget target w t_r = target := by
  obtain ⟨s, hs, hws⟩ := h
  exact stopAtTarget_eq_of_reached_le hs.2 hws

/-- Stopping a continuous resistance path `w` at `target` preserves path continuity. -/
theorem stopAtTarget_continuous {target : ℝ} {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Continuous (stopAtTarget target w) := by
  classical
  by_cases hne : ({s : ℝ≥0 | w s = target}).Nonempty
  · let S : Set ℝ≥0 := {s : ℝ≥0 | w s = target}
    let τ : ℝ≥0 := sInf S
    have hS_closed : IsClosed S := isClosed_singleton.preimage hw
    have hτ_mem : τ ∈ S := hS_closed.csInf_mem hne (OrderBot.bddBelow S)
    have hτ_val : w τ = target := hτ_mem
    have heq : stopAtTarget target w = fun t ↦ w (min t τ) := by
      ext t
      unfold stopAtTarget
      by_cases hle : τ ≤ t
      · split_ifs with h
        · rw [min_eq_right hle, hτ_val]
        · exact absurd ⟨τ, ⟨zero_le, hle⟩, hτ_val⟩ h
      · have hlt : t < τ := lt_of_not_ge hle
        have hno : ¬ ∃ s ∈ Set.Icc (0 : ℝ≥0) t, w s = target := by
          rintro ⟨s, hs, hws⟩
          have hτs : τ ≤ s := csInf_le (OrderBot.bddBelow S) hws
          exact not_le_of_gt hlt (hτs.trans hs.2)
        rw [min_eq_left hlt.le]
        split_ifs
        rfl
    rw [heq]
    exact hw.comp (continuous_id.min continuous_const)
  · have hno : ∀ t : ℝ≥0, ¬ ∃ s ∈ Set.Icc (0 : ℝ≥0) t, w s = target :=
      fun _ ⟨s, _, hws⟩ ↦ hne ⟨s, hws⟩
    have heq : stopAtTarget target w = w := by
      ext t
      unfold stopAtTarget
      have hnt := hno t
      split_ifs
      rfl
    rw [heq]
    exact hw

/-- Pointwise reflection of a continuous-time resistance trajectory about `(R_L + R_H) / 2`. -/
@[expose, nolint defsWithUnderscore] def reflectMid
    (R_L R_H : ℝ) (w : ℝ≥0 → ℝ) : ℝ≥0 → ℝ :=
  fun t ↦ R_L + R_H - w t

/-- Reflection about `(R_L + R_H) / 2` is an involution on continuous-time trajectories. -/
theorem reflectMid_involutive (R_L R_H : ℝ) :
    Function.Involutive (reflectMid R_L R_H) := by
  intro w
  ext t
  unfold reflectMid
  ring

/-- Reflection about `(R_L + R_H) / 2` exchanges the events of hitting `R_L` and `R_H` within
`[0, t_r]`. -/
theorem reachedTarget_reflectMid_iff (t_r : ℝ≥0) (R_L R_H : ℝ) (w : ℝ≥0 → ℝ) :
    reachedTarget t_r R_L (reflectMid R_L R_H w) ↔ reachedTarget t_r R_H w := by
  unfold reachedTarget reflectMid
  constructor <;> rintro ⟨t, ht, hwt⟩ <;> exact ⟨t, ht, by linarith⟩

/-- Measurability of `reflectMid` with respect to the product σ-algebra on `ℝ≥0 → ℝ`. -/
@[fun_prop]
theorem measurable_reflectMid (R_L R_H : ℝ) :
    Measurable (reflectMid R_L R_H) := by
  unfold reflectMid
  exact Measurable.of_eval fun t ↦ measurable_const.sub (measurable_pi_apply t)

/-- Countable rational-grid hitting characterization on `ℝ≥0 → ℝ`, yielding ambient
product-σ-algebra measurability of hitting events and stopped paths for continuous-time processes.
-/
private def denseReached (t_r : ℝ≥0) (target : ℝ) (w : ℝ≥0 → ℝ) : Prop :=
  ∀ n : ℕ, ∃ q : {q : ℚ // 0 ≤ q},
    |w (min ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩ t_r) - target| < ((n : ℝ) + 1)⁻¹

private lemma measurableSet_denseReached (t_r : ℝ≥0) (target : ℝ) :
    MeasurableSet {w : ℝ≥0 → ℝ | denseReached t_r target w} := by
  have heq : {w : ℝ≥0 → ℝ | denseReached t_r target w} =
      ⋂ n : ℕ, ⋃ q : {q : ℚ // 0 ≤ q},
        {w : ℝ≥0 → ℝ |
          |w (min ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩ t_r) - target| < ((n : ℝ) + 1)⁻¹} := by
    ext w
    simp [denseReached]
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun q ↦ ?_
  have hm : Measurable (fun w : ℝ≥0 → ℝ ↦
      |w (min ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩ t_r) - target|) :=
    continuous_abs.measurable.comp
      ((measurable_pi_apply (min ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩ t_r)).sub measurable_const)
  exact hm measurableSet_Iio

private lemma denseReached_reflectMid_iff (t_r : ℝ≥0) (R_L R_H : ℝ) (w : ℝ≥0 → ℝ) :
    denseReached t_r R_L (reflectMid R_L R_H w) ↔ denseReached t_r R_H w := by
  unfold denseReached reflectMid
  have habs : ∀ x : ℝ, |(R_L + R_H - x) - R_L| = |x - R_H| := by
    intro x
    rw [show (R_L + R_H - x) - R_L = -(x - R_H) by ring, abs_neg]
  simp_rw [habs]

private lemma denseReached_iff_reachedTarget (t_r : ℝ≥0) (target : ℝ) {w : ℝ≥0 → ℝ}
    (hw : Continuous w) :
    denseReached t_r target w ↔ reachedTarget t_r target w := by
  constructor
  · intro h
    choose q hq using h
    let s : ℕ → ℝ≥0 := fun n ↦ min ⟨((q n).1 : ℝ), Rat.cast_nonneg.mpr (q n).2⟩ t_r
    have hs_mem : ∀ n : ℕ, s n ∈ Set.Icc (0 : ℝ≥0) t_r :=
      fun n ↦ ⟨zero_le, min_le_right _ _⟩
    obtain ⟨t, ht_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hs_mem
    have hw_lim : Filter.Tendsto (fun n ↦ w (s (φ n))) Filter.atTop (𝓝 (w t)) :=
      (hw.continuousAt.tendsto).comp hφ_lim
    have herr_lim : Filter.Tendsto (fun n ↦ ((φ n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_inv_atTop_zero.comp h1).comp hφ_mono.tendsto_atTop
    have hdist_lim : Filter.Tendsto (fun n ↦ w (s (φ n))) Filter.atTop (𝓝 target) := by
      rw [Metric.tendsto_atTop] at herr_lim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := herr_lim ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt : |w (s (φ n)) - target| < ((φ n : ℝ) + 1)⁻¹ := hq (φ n)
      have hle : ((φ n : ℝ) + 1)⁻¹ < ε := by
        have hpos : 0 ≤ (φ n : ℝ) + 1 := by positivity
        simpa [Real.dist_eq, abs_of_nonneg hpos] using hN n hn
      exact lt_trans hlt hle
    exact ⟨t, ht_mem, tendsto_nhds_unique hw_lim hdist_lim⟩
  · rintro ⟨t, ht_mem, hwt⟩ n
    have hε : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hw.continuousAt (x := t)) _ hε
    have hlt_rat : max (0 : ℝ) ((t : ℝ) - δ) < (t : ℝ) + δ := by
      rw [max_lt_iff]
      exact ⟨by positivity, by linarith⟩
    obtain ⟨q₀, hq₀_lo, hq₀_hi⟩ := exists_rat_btwn hlt_rat
    have hq₀_nn : 0 ≤ q₀ := Rat.cast_nonneg.mp (le_trans (le_max_left _ _) hq₀_lo.le)
    let q : {q : ℚ // 0 ≤ q} := ⟨q₀, hq₀_nn⟩
    let qNN : ℝ≥0 := ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩
    have hq_dist : |(qNN : ℝ) - (t : ℝ)| < δ := by
      rw [abs_lt]
      have h1 : (t : ℝ) - δ < (qNN : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq₀_lo
      have h2 : (qNN : ℝ) < (t : ℝ) + δ := hq₀_hi
      exact ⟨by linarith, by linarith⟩
    have hmin_dist : dist (min qNN t_r) t < δ := by
      rcases le_or_gt qNN t_r with hle | hlt
      · simpa [min_eq_left hle, NNReal.dist_eq] using hq_dist
      · rw [min_eq_right hlt.le, NNReal.dist_eq]
        have ht_le_tr : (t : ℝ) ≤ (t_r : ℝ) := ht_mem.2
        have htr_lt_q : (t_r : ℝ) < (qNN : ℝ) := hlt
        have habs : |(t_r : ℝ) - (t : ℝ)| ≤ |(qNN : ℝ) - (t : ℝ)| := by
          rw [abs_of_nonneg (sub_nonneg.mpr ht_le_tr),
            abs_of_nonneg (sub_nonneg.mpr (le_trans ht_le_tr htr_lt_q.le))]
          linarith
        exact lt_of_le_of_lt habs hq_dist
    refine ⟨q, ?_⟩
    simpa [Real.dist_eq, hwt] using hδ hmin_dist

/-- Measurable stopped continuous-time trajectory operator, coinciding pointwise with `stopAtTarget`
on every continuous path. -/
private noncomputable def denseStopAtTarget (target : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := by
  classical
  exact if denseReached t target w then target else w t

private lemma measurable_denseStopAtTarget (target : ℝ) :
    Measurable (denseStopAtTarget target) := by
  classical
  refine Measurable.of_eval fun t ↦ ?_
  exact Measurable.ite (measurableSet_denseReached t target) measurable_const
    (measurable_pi_apply t)

private lemma denseStopAtTarget_eq_stopAtTarget {target : ℝ} {w : ℝ≥0 → ℝ}
    (hw : Continuous w) :
    denseStopAtTarget target w = stopAtTarget target w := by
  classical
  ext t
  unfold denseStopAtTarget stopAtTarget
  have hiff : denseReached t target w ↔ ∃ s ∈ Set.Icc (0 : ℝ≥0) t, w s = target :=
    denseReached_iff_reachedTarget t target hw
  simp [hiff]

/-- Measurability of the continuous-time hitting event `{ω | reachedTarget t_r target (W · ω)}`
for any process `W : ℝ≥0 → Ω → ℝ` with measurable coordinates and continuous sample paths. -/
theorem measurableSet_reachedTarget {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t))
    (hW_cont : ∀ ω, Continuous (W · ω)) (t_r : ℝ≥0) (target : ℝ) :
    MeasurableSet {ω | reachedTarget t_r target (W · ω)} := by
  have heq : {ω | reachedTarget t_r target (W · ω)} =
      (fun ω t ↦ W t ω) ⁻¹' {w : ℝ≥0 → ℝ | denseReached t_r target w} := by
    ext ω
    exact (denseReached_iff_reachedTarget t_r target (hW_cont ω)).symm
  rw [heq]
  exact (measurableSet_denseReached t_r target).preimage (Measurable.of_eval hW_meas)

/-- Measurability of the stopped continuous-time resistance process
`ω ↦ stopAtTarget target (W · ω)`. -/
@[fun_prop]
theorem measurable_stopAtTarget {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t))
    (hW_cont : ∀ ω, Continuous (W · ω)) (target : ℝ) :
    Measurable (fun ω ↦ stopAtTarget target (W · ω)) := by
  have heq : (fun ω ↦ stopAtTarget target (W · ω)) =
      denseStopAtTarget target ∘ (fun ω t ↦ W t ω) := by
    ext ω t
    exact congrFun (denseStopAtTarget_eq_stopAtTarget (hW_cont ω)).symm t
  rw [heq]
  exact (measurable_denseStopAtTarget target).comp (Measurable.of_eval hW_meas)

/-- Under any continuous-time stochastic process `W : ℝ≥0 → Ω → ℝ` whose path law is symmetric
under reflection about `(R_L + R_H) / 2`, the hitting probabilities of `R_L` and `R_H` within
horizon `t_r` are equal (`paper.md:246–248`). -/
theorem transient_hitting_prob_eq_of_symmetric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R_L R_H : ℝ} (t_r : ℝ≥0) {W : ℝ≥0 → Ω → ℝ}
    (hW_meas : ∀ t, Measurable (W t)) (hW_cont : ∀ ω, Continuous (W · ω))
    (hsym : P.map (fun ω t ↦ reflectMid R_L R_H (W · ω) t) = P.map (fun ω t ↦ W t ω)) :
    P {ω | reachedTarget t_r R_L (W · ω)} = P {ω | reachedTarget t_r R_H (W · ω)} := by
  have hW_pi : Measurable (fun ω t ↦ W t ω) := Measurable.of_eval hW_meas
  have hmL : MeasurableSet {w : ℝ≥0 → ℝ | denseReached t_r R_L w} :=
    measurableSet_denseReached t_r R_L
  have hmH : MeasurableSet {w : ℝ≥0 → ℝ | denseReached t_r R_H w} :=
    measurableSet_denseReached t_r R_H
  have hL : P {ω | reachedTarget t_r R_L (W · ω)} =
      (P.map (fun ω t ↦ W t ω)) {w | denseReached t_r R_L w} := by
    rw [Measure.map_apply hW_pi hmL]
    congr 1
    ext ω
    exact (denseReached_iff_reachedTarget t_r R_L (hW_cont ω)).symm
  have hH : P {ω | reachedTarget t_r R_H (W · ω)} =
      (P.map (fun ω t ↦ W t ω)) {w | denseReached t_r R_H w} := by
    rw [Measure.map_apply hW_pi hmH]
    congr 1
    ext ω
    exact (denseReached_iff_reachedTarget t_r R_H (hW_cont ω)).symm
  have hmap_ref : P.map (fun ω t ↦ reflectMid R_L R_H (W · ω) t) =
      (P.map (fun ω t ↦ W t ω)).map (reflectMid R_L R_H) := by
    rw [Measure.map_map (measurable_reflectMid R_L R_H) hW_pi]
    rfl
  have hpre : reflectMid R_L R_H ⁻¹' {w : ℝ≥0 → ℝ | denseReached t_r R_L w} =
      {w : ℝ≥0 → ℝ | denseReached t_r R_H w} := by
    ext w
    exact denseReached_reflectMid_iff t_r R_L R_H w
  rw [hL, ← hsym, hmap_ref, Measure.map_apply (measurable_reflectMid R_L R_H) hmL, hpre, ← hH]

private lemma measurable_jointProcess {Ω : Type*} [MeasurableSpace Ω]
    {W_A W_B : ℝ≥0 → Ω → ℝ}
    (hA_meas : ∀ t, Measurable (W_A t)) (hB_meas : ∀ t, Measurable (W_B t)) :
    Measurable (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) :=
  (Measurable.of_eval hA_meas).prodMk (Measurable.of_eval hB_meas)

private lemma joint_process_map_eq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W_A W_B : ℝ≥0 → Ω → ℝ}
    (hA_meas : ∀ t, Measurable (W_A t)) (hB_meas : ∀ t, Measurable (W_B t))
    (h_ident : P.map (fun ω t ↦ W_A t ω) = P.map (fun ω t ↦ W_B t ω))
    (h_indep : IndepFun (fun ω t ↦ W_A t ω) (fun ω t ↦ W_B t ω) P) :
    P.map (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) =
      (P.map (fun ω t ↦ W_A t ω)).prod (P.map (fun ω t ↦ W_A t ω)) := by
  have hA_pi : Measurable (fun ω t ↦ W_A t ω) := Measurable.of_eval hA_meas
  have hB_pi : Measurable (fun ω t ↦ W_B t ω) := Measurable.of_eval hB_meas
  rw [(indepFun_iff_map_prod_eq_prod_map_map hA_pi.aemeasurable hB_pi.aemeasurable).mp h_indep,
    ← h_ident]

/-- For independent identically distributed continuous-time processes `(W_A, W_B)` on `(Ω, P)`,
the probability that both Alice and Bob reach their targets within `[0, t_r]` is identical under
`LH` (`(R_L, R_H)`) and `HL` (`(R_H, R_L)`) — hence cancellation probabilities are identical
(`paper.md:246–248`). -/
theorem transient_accept_prob_LH_eq_HL {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (t_r : ℝ≥0) (R_L R_H : ℝ) {W_A W_B : ℝ≥0 → Ω → ℝ}
    (hA_meas : ∀ t, Measurable (W_A t)) (hB_meas : ∀ t, Measurable (W_B t))
    (hA_cont : ∀ ω, Continuous (W_A · ω)) (hB_cont : ∀ ω, Continuous (W_B · ω))
    (h_ident : P.map (fun ω t ↦ W_A t ω) = P.map (fun ω t ↦ W_B t ω))
    (h_indep : IndepFun (fun ω t ↦ W_A t ω) (fun ω t ↦ W_B t ω) P) :
    P {ω | reachedTarget t_r R_L (W_A · ω) ∧ reachedTarget t_r R_H (W_B · ω)} =
      P {ω | reachedTarget t_r R_H (W_A · ω) ∧ reachedTarget t_r R_L (W_B · ω)} := by
  have hJ_meas := measurable_jointProcess hA_meas hB_meas
  have hprod := joint_process_map_eq_prod hA_meas hB_meas h_ident h_indep
  let D_L : Set (ℝ≥0 → ℝ) := {w | denseReached t_r R_L w}
  let D_H : Set (ℝ≥0 → ℝ) := {w | denseReached t_r R_H w}
  have hmL : MeasurableSet D_L := measurableSet_denseReached t_r R_L
  have hmH : MeasurableSet D_H := measurableSet_denseReached t_r R_H
  let μ : Measure (ℝ≥0 → ℝ) := P.map (fun ω t ↦ W_A t ω)
  have hLH_pre : {ω | reachedTarget t_r R_L (W_A · ω) ∧ reachedTarget t_r R_H (W_B · ω)} =
      (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) ⁻¹' (D_L ×ˢ D_H) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, D_L, D_H]
    rw [denseReached_iff_reachedTarget t_r R_L (hA_cont ω),
      denseReached_iff_reachedTarget t_r R_H (hB_cont ω)]
  have hHL_pre : {ω | reachedTarget t_r R_H (W_A · ω) ∧ reachedTarget t_r R_L (W_B · ω)} =
      (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) ⁻¹' (D_H ×ˢ D_L) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, D_L, D_H]
    rw [denseReached_iff_reachedTarget t_r R_H (hA_cont ω),
      denseReached_iff_reachedTarget t_r R_L (hB_cont ω)]
  rw [hLH_pre, hHL_pre, ← Measure.map_apply hJ_meas (hmL.prod hmH),
    ← Measure.map_apply hJ_meas (hmH.prod hmL), hprod,
    Measure.prod_prod, Measure.prod_prod, mul_comm]

/-- Continuous-time `LH` vs `HL` indistinguishability of any party-symmetric trajectory observable
`Φ` (`∀ wA wB, Φ wA wB = Φ wB wA`) under i.i.d. continuous-time processes `(W_A, W_B)`
(`paper.md:244–248`). -/
theorem transient_observable_law_LH_eq_HL {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (R_L R_H : ℝ) {W_A W_B : ℝ≥0 → Ω → ℝ}
    (hA_meas : ∀ t, Measurable (W_A t)) (hB_meas : ∀ t, Measurable (W_B t))
    (hA_cont : ∀ ω, Continuous (W_A · ω)) (hB_cont : ∀ ω, Continuous (W_B · ω))
    (h_ident : P.map (fun ω t ↦ W_A t ω) = P.map (fun ω t ↦ W_B t ω))
    (h_indep : IndepFun (fun ω t ↦ W_A t ω) (fun ω t ↦ W_B t ω) P)
    (Φ : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) → β)
    (hΦ_sym : ∀ wA wB, Φ wA wB = Φ wB wA)
    (hΦ_meas : Measurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ Φ p.1 p.2)) :
    P.map (fun ω ↦ Φ (stopAtTarget R_L (W_A · ω)) (stopAtTarget R_H (W_B · ω))) =
      P.map (fun ω ↦ Φ (stopAtTarget R_H (W_A · ω)) (stopAtTarget R_L (W_B · ω))) := by
  have hJ_meas := measurable_jointProcess hA_meas hB_meas
  have hprod := joint_process_map_eq_prod hA_meas hB_meas h_ident h_indep
  let μ : Measure (ℝ≥0 → ℝ) := P.map (fun ω t ↦ W_A t ω)
  let F_LH : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → β :=
    fun p ↦ Φ (denseStopAtTarget R_L p.1) (denseStopAtTarget R_H p.2)
  let F_HL : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → β :=
    fun p ↦ Φ (denseStopAtTarget R_H p.1) (denseStopAtTarget R_L p.2)
  have hm_LH : Measurable F_LH :=
    hΦ_meas.comp (((measurable_denseStopAtTarget R_L).comp measurable_fst).prodMk
      ((measurable_denseStopAtTarget R_H).comp measurable_snd))
  have hm_HL : Measurable F_HL :=
    hΦ_meas.comp (((measurable_denseStopAtTarget R_H).comp measurable_fst).prodMk
      ((measurable_denseStopAtTarget R_L).comp measurable_snd))
  have heq_LH : (fun ω ↦ Φ (stopAtTarget R_L (W_A · ω)) (stopAtTarget R_H (W_B · ω))) =
      F_LH ∘ (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) := by
    ext ω
    simp only [Function.comp_apply, F_LH]
    rw [denseStopAtTarget_eq_stopAtTarget (hA_cont ω),
      denseStopAtTarget_eq_stopAtTarget (hB_cont ω)]
  have heq_HL : (fun ω ↦ Φ (stopAtTarget R_H (W_A · ω)) (stopAtTarget R_L (W_B · ω))) =
      F_HL ∘ (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) := by
    ext ω
    simp only [Function.comp_apply, F_HL]
    rw [denseStopAtTarget_eq_stopAtTarget (hA_cont ω),
      denseStopAtTarget_eq_stopAtTarget (hB_cont ω)]
  have hcomp : F_LH ∘ Prod.swap = F_HL := by
    ext ⟨wA, wB⟩
    exact hΦ_sym (denseStopAtTarget R_L wB) (denseStopAtTarget R_H wA)
  calc P.map (fun ω ↦ Φ (stopAtTarget R_L (W_A · ω)) (stopAtTarget R_H (W_B · ω)))
      = (P.map (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω))).map F_LH := by
        rw [heq_LH, Measure.map_map hm_LH hJ_meas]
    _ = (μ.prod μ).map F_LH := by rw [hprod]
    _ = ((μ.prod μ).map Prod.swap).map F_LH := by rw [Measure.prod_swap]
    _ = (μ.prod μ).map (F_LH ∘ Prod.swap) := Measure.map_map hm_LH measurable_swap
    _ = (μ.prod μ).map F_HL := by rw [hcomp]
    _ = (P.map (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω))).map F_HL := by rw [← hprod]
    _ = P.map (fun ω ↦ Φ (stopAtTarget R_H (W_A · ω)) (stopAtTarget R_L (W_B · ω))) := by
        rw [heq_HL, Measure.map_map hm_HL hJ_meas]

/-- Conditional (non-cancelled) continuous-time `LH` vs `HL` indistinguishability: restricting the
probability space `(Ω, P)` to the non-cancelled event (both continuous-time walks reach their
targets within `[0, t_r]`), every symmetric adiabatic trajectory observable has the exact same
law under `LH` and `HL` (`paper.md:246–248`). -/
theorem transient_restricted_observable_law_LH_eq_HL {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    (t_r : ℝ≥0) (R_L R_H : ℝ) {W_A W_B : ℝ≥0 → Ω → ℝ}
    (hA_meas : ∀ t, Measurable (W_A t)) (hB_meas : ∀ t, Measurable (W_B t))
    (hA_cont : ∀ ω, Continuous (W_A · ω)) (hB_cont : ∀ ω, Continuous (W_B · ω))
    (h_ident : P.map (fun ω t ↦ W_A t ω) = P.map (fun ω t ↦ W_B t ω))
    (h_indep : IndepFun (fun ω t ↦ W_A t ω) (fun ω t ↦ W_B t ω) P)
    (Φ : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) → β)
    (hΦ_sym : ∀ wA wB, Φ wA wB = Φ wB wA)
    (hΦ_meas : Measurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ Φ p.1 p.2)) :
    let S_LH : Set Ω :=
      {ω | reachedTarget t_r R_L (W_A · ω) ∧ reachedTarget t_r R_H (W_B · ω)}
    let S_HL : Set Ω :=
      {ω | reachedTarget t_r R_H (W_A · ω) ∧ reachedTarget t_r R_L (W_B · ω)}
    (P.restrict S_LH).map
        (fun ω ↦ Φ (stopAtTarget R_L (W_A · ω)) (stopAtTarget R_H (W_B · ω))) =
      (P.restrict S_HL).map
        (fun ω ↦ Φ (stopAtTarget R_H (W_A · ω)) (stopAtTarget R_L (W_B · ω))) := by
  intro S_LH S_HL
  have hJ_meas := measurable_jointProcess hA_meas hB_meas
  have hprod := joint_process_map_eq_prod hA_meas hB_meas h_ident h_indep
  let μ : Measure (ℝ≥0 → ℝ) := P.map (fun ω t ↦ W_A t ω)
  let D_LH : Set ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) :=
    {p | denseReached t_r R_L p.1 ∧ denseReached t_r R_H p.2}
  let D_HL : Set ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) :=
    {p | denseReached t_r R_H p.1 ∧ denseReached t_r R_L p.2}
  have hm_DLH : MeasurableSet D_LH :=
    (measurableSet_denseReached t_r R_L).prod (measurableSet_denseReached t_r R_H)
  have hm_DHL : MeasurableSet D_HL :=
    (measurableSet_denseReached t_r R_H).prod (measurableSet_denseReached t_r R_L)
  have hpre_LH : S_LH = (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) ⁻¹' D_LH := by
    ext ω
    simp only [S_LH, D_LH, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [denseReached_iff_reachedTarget t_r R_L (hA_cont ω),
      denseReached_iff_reachedTarget t_r R_H (hB_cont ω)]
  have hpre_HL : S_HL = (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) ⁻¹' D_HL := by
    ext ω
    simp only [S_HL, D_HL, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [denseReached_iff_reachedTarget t_r R_H (hA_cont ω),
      denseReached_iff_reachedTarget t_r R_L (hB_cont ω)]
  have hmap_restrict_LH : (P.restrict S_LH).map (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) =
      (μ.prod μ).restrict D_LH := by
    ext A hA
    rw [Measure.map_apply hJ_meas hA, Measure.restrict_apply (hJ_meas hA), hpre_LH,
      ← Set.preimage_inter, ← Measure.map_apply hJ_meas (hA.inter hm_DLH), hprod,
      Measure.restrict_apply hA]
  have hmap_restrict_HL : (P.restrict S_HL).map (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) =
      (μ.prod μ).restrict D_HL := by
    ext A hA
    rw [Measure.map_apply hJ_meas hA, Measure.restrict_apply (hJ_meas hA), hpre_HL,
      ← Set.preimage_inter, ← Measure.map_apply hJ_meas (hA.inter hm_DHL), hprod,
      Measure.restrict_apply hA]
  let F_LH : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → β :=
    fun p ↦ Φ (denseStopAtTarget R_L p.1) (denseStopAtTarget R_H p.2)
  let F_HL : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → β :=
    fun p ↦ Φ (denseStopAtTarget R_H p.1) (denseStopAtTarget R_L p.2)
  have hm_LH : Measurable F_LH :=
    hΦ_meas.comp (((measurable_denseStopAtTarget R_L).comp measurable_fst).prodMk
      ((measurable_denseStopAtTarget R_H).comp measurable_snd))
  have hm_HL : Measurable F_HL :=
    hΦ_meas.comp (((measurable_denseStopAtTarget R_H).comp measurable_fst).prodMk
      ((measurable_denseStopAtTarget R_L).comp measurable_snd))
  have heq_LH : (fun ω ↦ Φ (stopAtTarget R_L (W_A · ω)) (stopAtTarget R_H (W_B · ω))) =
      F_LH ∘ (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) := by
    ext ω
    simp only [Function.comp_apply, F_LH]
    rw [denseStopAtTarget_eq_stopAtTarget (hA_cont ω),
      denseStopAtTarget_eq_stopAtTarget (hB_cont ω)]
  have heq_HL : (fun ω ↦ Φ (stopAtTarget R_H (W_A · ω)) (stopAtTarget R_L (W_B · ω))) =
      F_HL ∘ (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) := by
    ext ω
    simp only [Function.comp_apply, F_HL]
    rw [denseStopAtTarget_eq_stopAtTarget (hA_cont ω),
      denseStopAtTarget_eq_stopAtTarget (hB_cont ω)]
  have hswap_restrict : ((μ.prod μ).restrict D_HL).map Prod.swap = (μ.prod μ).restrict D_LH := by
    ext A hA
    have hpre : Prod.swap ⁻¹' (A ∩ D_LH) = (Prod.swap ⁻¹' A) ∩ D_HL := by
      ext ⟨wA, wB⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, Prod.swap_prod_mk, D_LH, D_HL,
        Set.mem_ofPred_eq, and_comm]
    calc (((μ.prod μ).restrict D_HL).map Prod.swap) A
        = (μ.prod μ) ((Prod.swap ⁻¹' A) ∩ D_HL) := by
          rw [Measure.map_apply measurable_swap hA, Measure.restrict_apply (measurable_swap hA)]
      _ = (μ.prod μ) (Prod.swap ⁻¹' (A ∩ D_LH)) := by rw [hpre]
      _ = ((μ.prod μ).map Prod.swap) (A ∩ D_LH) :=
          (Measure.map_apply measurable_swap (hA.inter hm_DLH)).symm
      _ = (μ.prod μ) (A ∩ D_LH) := by rw [Measure.prod_swap]
      _ = ((μ.prod μ).restrict D_LH) A := (Measure.restrict_apply hA).symm
  have hcomp : F_LH ∘ Prod.swap = F_HL := by
    ext ⟨wA, wB⟩
    exact hΦ_sym (denseStopAtTarget R_L wB) (denseStopAtTarget R_H wA)
  calc (P.restrict S_LH).map
          (fun ω ↦ Φ (stopAtTarget R_L (W_A · ω)) (stopAtTarget R_H (W_B · ω)))
      = ((P.restrict S_LH).map (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω))).map F_LH := by
        rw [heq_LH, Measure.map_map hm_LH hJ_meas]
    _ = ((μ.prod μ).restrict D_LH).map F_LH := by rw [hmap_restrict_LH]
    _ = (((μ.prod μ).restrict D_HL).map Prod.swap).map F_LH := by rw [hswap_restrict]
    _ = ((μ.prod μ).restrict D_HL).map (F_LH ∘ Prod.swap) :=
        Measure.map_map hm_LH measurable_swap
    _ = ((μ.prod μ).restrict D_HL).map F_HL := by rw [hcomp]
    _ = ((P.restrict S_HL).map (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω))).map F_HL := by
        rw [← hmap_restrict_HL]
    _ = (P.restrict S_HL).map
          (fun ω ↦ Φ (stopAtTarget R_H (W_A · ω)) (stopAtTarget R_L (W_B · ω))) := by
        rw [heq_HL, Measure.map_map hm_HL hJ_meas]

/-- Continuous-time trajectory of instantaneous adiabatic channel voltage and current mean-square
levels along resistance paths `(wA, wB)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def adiabaticVarianceProfile
    (k T_eff Δf : ℝ) (wA wB : ℝ≥0 → ℝ) : ℝ≥0 → ℝ × ℝ :=
  fun t ↦ (channelVoltageMeanSq k T_eff Δf (wA t) (wB t),
    channelCurrentMeanSq k T_eff Δf (wA t) (wB t))

/-- The continuous-time adiabatic channel variance profile is party-symmetric at every time `t`. -/
theorem adiabaticVarianceProfile_symm (k T_eff Δf : ℝ) (wA wB : ℝ≥0 → ℝ) :
    adiabaticVarianceProfile k T_eff Δf wA wB = adiabaticVarianceProfile k T_eff Δf wB wA := by
  ext t
  · exact channelVoltageMeanSq_comm k T_eff Δf (wA t) (wB t)
  · exact channelCurrentMeanSq_comm k T_eff Δf (wA t) (wB t)

/-- Measurability of the continuous-time adiabatic channel variance profile. -/
@[fun_prop]
theorem measurable_adiabaticVarianceProfile (k T_eff Δf : ℝ) :
    Measurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦
      adiabaticVarianceProfile k T_eff Δf p.1 p.2) := by
  refine Measurable.of_eval fun t ↦ ?_
  unfold adiabaticVarianceProfile
  simp_rw [channelVoltageMeanSq_formula, channelCurrentMeanSq_formula]
  have h1 : Measurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ p.1 t) :=
    (measurable_pi_apply t).comp measurable_fst
  have h2 : Measurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ p.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  exact Measurable.prodMk
    (measurable_const.mul (measurable_const.mul ((h1.mul h2).div (h1.add h2))))
    (measurable_const.mul (measurable_const.div (h1.add h2)))

/-- Instantiation of continuous-time `LH` vs `HL` indistinguishability to the adiabatic channel
variance profile (`paper.md:244–248`): the entire continuous-time law of
`t ↦ (⟨U_c(t)²⟩, ⟨I_c(t)²⟩)` restricted to non-cancelled runs is identical under `LH` and `HL`,
with zero Kullback-Leibler divergence. -/
theorem transient_adiabaticVarianceProfile_klDiv_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (t_r : ℝ≥0) (k T_eff Δf R_L R_H : ℝ)
    {W_A W_B : ℝ≥0 → Ω → ℝ}
    (hA_meas : ∀ t, Measurable (W_A t)) (hB_meas : ∀ t, Measurable (W_B t))
    (hA_cont : ∀ ω, Continuous (W_A · ω)) (hB_cont : ∀ ω, Continuous (W_B · ω))
    (h_ident : P.map (fun ω t ↦ W_A t ω) = P.map (fun ω t ↦ W_B t ω))
    (h_indep : IndepFun (fun ω t ↦ W_A t ω) (fun ω t ↦ W_B t ω) P) :
    let S_LH : Set Ω :=
      {ω | reachedTarget t_r R_L (W_A · ω) ∧ reachedTarget t_r R_H (W_B · ω)}
    let S_HL : Set Ω :=
      {ω | reachedTarget t_r R_H (W_A · ω) ∧ reachedTarget t_r R_L (W_B · ω)}
    klDiv
      ((P.restrict S_LH).map
        (fun ω ↦ adiabaticVarianceProfile k T_eff Δf
          (stopAtTarget R_L (W_A · ω)) (stopAtTarget R_H (W_B · ω))))
      ((P.restrict S_HL).map
        (fun ω ↦ adiabaticVarianceProfile k T_eff Δf
          (stopAtTarget R_H (W_A · ω)) (stopAtTarget R_L (W_B · ω)))) = 0 := by
  intro S_LH S_HL
  have heq := transient_restricted_observable_law_LH_eq_HL t_r R_L R_H
    hA_meas hB_meas hA_cont hB_cont h_ident h_indep
    (adiabaticVarianceProfile k T_eff Δf)
    (adiabaticVarianceProfile_symm k T_eff Δf)
    (measurable_adiabaticVarianceProfile k T_eff Δf)
  rw [heq, klDiv_self]

end ContinuousTimeRandomWalk

section AlternativeEndpointProtocol

/-- Alternative transient protocol (`paper.md:250`): without preselecting `(R_A, R_B)`, Alice and
Bob keep the round if the endpoint resistance separation at `t_r` satisfies
`δ ≤ |W_A t_r - W_B t_r|`, and interpret `W_A t_r < W_B t_r` vs `W_B t_r < W_A t_r` as opposite
bits. Both bit outcomes occur with identical probability under i.i.d. continuous-time walks. -/
theorem transient_alt_balanced_bits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (t_r : ℝ≥0) (δ : ℝ) {W_A W_B : ℝ≥0 → Ω → ℝ}
    (hA_meas : ∀ t, Measurable (W_A t)) (hB_meas : ∀ t, Measurable (W_B t))
    (h_ident : P.map (fun ω t ↦ W_A t ω) = P.map (fun ω t ↦ W_B t ω))
    (h_indep : IndepFun (fun ω t ↦ W_A t ω) (fun ω t ↦ W_B t ω) P) :
    P {ω | δ ≤ |W_A t_r ω - W_B t_r ω| ∧ W_A t_r ω < W_B t_r ω} =
      P {ω | δ ≤ |W_A t_r ω - W_B t_r ω| ∧ W_B t_r ω < W_A t_r ω} := by
  have hJ_meas := measurable_jointProcess hA_meas hB_meas
  have hprod := joint_process_map_eq_prod hA_meas hB_meas h_ident h_indep
  let μ : Measure (ℝ≥0 → ℝ) := P.map (fun ω t ↦ W_A t ω)
  let E_LH : Set ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) := {p | δ ≤ |p.1 t_r - p.2 t_r| ∧ p.1 t_r < p.2 t_r}
  let E_HL : Set ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) := {p | δ ≤ |p.1 t_r - p.2 t_r| ∧ p.2 t_r < p.1 t_r}
  have hm1 : Measurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ p.1 t_r) :=
    (measurable_pi_apply t_r).comp measurable_fst
  have hm2 : Measurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ p.2 t_r) :=
    (measurable_pi_apply t_r).comp measurable_snd
  have hm_abs : Measurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ |p.1 t_r - p.2 t_r|) :=
    continuous_abs.measurable.comp (hm1.sub hm2)
  have hm_ELH : MeasurableSet E_LH :=
    (hm_abs measurableSet_Ici).inter (measurableSet_lt hm1 hm2)
  have hm_EHL : MeasurableSet E_HL :=
    (hm_abs measurableSet_Ici).inter (measurableSet_lt hm2 hm1)
  have hswap : Prod.swap ⁻¹' E_LH = E_HL := by
    ext ⟨wA, wB⟩
    simp [E_LH, E_HL, abs_sub_comm]
  calc P {ω | δ ≤ |W_A t_r ω - W_B t_r ω| ∧ W_A t_r ω < W_B t_r ω}
      = (P.map (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω))) E_LH :=
        (Measure.map_apply hJ_meas hm_ELH).symm
    _ = (μ.prod μ) E_LH := by rw [hprod]
    _ = ((μ.prod μ).map Prod.swap) E_LH := by rw [Measure.prod_swap]
    _ = (μ.prod μ) (Prod.swap ⁻¹' E_LH) := Measure.map_apply measurable_swap hm_ELH
    _ = (μ.prod μ) E_HL := by rw [hswap]
    _ = (P.map (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω))) E_HL := by rw [← hprod]
    _ = P {ω | δ ≤ |W_A t_r ω - W_B t_r ω| ∧ W_B t_r ω < W_A t_r ω} :=
        Measure.map_apply hJ_meas hm_EHL

/-- Alternative transient protocol (`paper.md:250`): conditioned on keeping the round with opposite
bit assignments (`W_A t_r < W_B t_r` vs `W_B t_r < W_A t_r`), every party-symmetric
continuous-time observable `Φ` has the identical distribution (hence zero KL divergence). -/
theorem transient_alt_observable_law_eq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (t_r : ℝ≥0) (δ : ℝ) {W_A W_B : ℝ≥0 → Ω → ℝ}
    (hA_meas : ∀ t, Measurable (W_A t)) (hB_meas : ∀ t, Measurable (W_B t))
    (h_ident : P.map (fun ω t ↦ W_A t ω) = P.map (fun ω t ↦ W_B t ω))
    (h_indep : IndepFun (fun ω t ↦ W_A t ω) (fun ω t ↦ W_B t ω) P)
    (Φ : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) → β)
    (hΦ_sym : ∀ wA wB, Φ wA wB = Φ wB wA)
    (hΦ_meas : Measurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ Φ p.1 p.2)) :
    let E_0 : Set Ω := {ω | δ ≤ |W_A t_r ω - W_B t_r ω| ∧ W_A t_r ω < W_B t_r ω}
    let E_1 : Set Ω := {ω | δ ≤ |W_A t_r ω - W_B t_r ω| ∧ W_B t_r ω < W_A t_r ω}
    (P.restrict E_0).map (fun ω ↦ Φ (W_A · ω) (W_B · ω)) =
      (P.restrict E_1).map (fun ω ↦ Φ (W_A · ω) (W_B · ω)) := by
  intro E_0 E_1
  have hJ_meas := measurable_jointProcess hA_meas hB_meas
  have hprod := joint_process_map_eq_prod hA_meas hB_meas h_ident h_indep
  let μ : Measure (ℝ≥0 → ℝ) := P.map (fun ω t ↦ W_A t ω)
  let D_0 : Set ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) := {p | δ ≤ |p.1 t_r - p.2 t_r| ∧ p.1 t_r < p.2 t_r}
  let D_1 : Set ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) := {p | δ ≤ |p.1 t_r - p.2 t_r| ∧ p.2 t_r < p.1 t_r}
  have hm1 : Measurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ p.1 t_r) :=
    (measurable_pi_apply t_r).comp measurable_fst
  have hm2 : Measurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ p.2 t_r) :=
    (measurable_pi_apply t_r).comp measurable_snd
  have hm_abs : Measurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ |p.1 t_r - p.2 t_r|) :=
    continuous_abs.measurable.comp (hm1.sub hm2)
  have hm_D0 : MeasurableSet D_0 :=
    (hm_abs measurableSet_Ici).inter (measurableSet_lt hm1 hm2)
  have hm_D1 : MeasurableSet D_1 :=
    (hm_abs measurableSet_Ici).inter (measurableSet_lt hm2 hm1)
  have hmap0 : (P.restrict E_0).map (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) =
      (μ.prod μ).restrict D_0 := by
    ext A hA
    rw [Measure.map_apply hJ_meas hA, Measure.restrict_apply (hJ_meas hA),
      show E_0 = (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) ⁻¹' D_0 from rfl,
      ← Set.preimage_inter, ← Measure.map_apply hJ_meas (hA.inter hm_D0), hprod,
      Measure.restrict_apply hA]
  have hmap1 : (P.restrict E_1).map (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) =
      (μ.prod μ).restrict D_1 := by
    ext A hA
    rw [Measure.map_apply hJ_meas hA, Measure.restrict_apply (hJ_meas hA),
      show E_1 = (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω)) ⁻¹' D_1 from rfl,
      ← Set.preimage_inter, ← Measure.map_apply hJ_meas (hA.inter hm_D1), hprod,
      Measure.restrict_apply hA]
  have hswap_restrict : ((μ.prod μ).restrict D_1).map Prod.swap = (μ.prod μ).restrict D_0 := by
    ext A hA
    have hpre : Prod.swap ⁻¹' (A ∩ D_0) = (Prod.swap ⁻¹' A) ∩ D_1 := by
      ext ⟨wA, wB⟩
      simp [D_0, D_1, abs_sub_comm, and_comm]
    calc (((μ.prod μ).restrict D_1).map Prod.swap) A
        = (μ.prod μ) ((Prod.swap ⁻¹' A) ∩ D_1) := by
          rw [Measure.map_apply measurable_swap hA, Measure.restrict_apply (measurable_swap hA)]
      _ = (μ.prod μ) (Prod.swap ⁻¹' (A ∩ D_0)) := by rw [hpre]
      _ = ((μ.prod μ).map Prod.swap) (A ∩ D_0) :=
          (Measure.map_apply measurable_swap (hA.inter hm_D0)).symm
      _ = (μ.prod μ) (A ∩ D_0) := by rw [Measure.prod_swap]
      _ = ((μ.prod μ).restrict D_0) A := (Measure.restrict_apply hA).symm
  have hcomp : (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ Φ p.1 p.2) ∘ Prod.swap =
      fun p ↦ Φ p.1 p.2 := by
    ext ⟨wA, wB⟩
    exact hΦ_sym wB wA
  calc (P.restrict E_0).map (fun ω ↦ Φ (W_A · ω) (W_B · ω))
      = ((P.restrict E_0).map (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω))).map
          (fun p ↦ Φ p.1 p.2) := by
        rw [Measure.map_map hΦ_meas hJ_meas]
        rfl
    _ = ((μ.prod μ).restrict D_0).map (fun p ↦ Φ p.1 p.2) := by rw [hmap0]
    _ = (((μ.prod μ).restrict D_1).map Prod.swap).map (fun p ↦ Φ p.1 p.2) := by
        rw [hswap_restrict]
    _ = ((μ.prod μ).restrict D_1).map ((fun p ↦ Φ p.1 p.2) ∘ Prod.swap) :=
        Measure.map_map hΦ_meas measurable_swap
    _ = ((μ.prod μ).restrict D_1).map (fun p ↦ Φ p.1 p.2) := by rw [hcomp]
    _ = ((P.restrict E_1).map (fun ω ↦ (fun t ↦ W_A t ω, fun t ↦ W_B t ω))).map
          (fun p ↦ Φ p.1 p.2) := by rw [← hmap1]
    _ = (P.restrict E_1).map (fun ω ↦ Φ (W_A · ω) (W_B · ω)) := by
        rw [Measure.map_map hΦ_meas hJ_meas]
        rfl

/-- Zero KL divergence of the continuous-time adiabatic channel variance profile between the `0`
and `1` bit outcomes of the alternative endpoint-difference protocol (`paper.md:250`). -/
theorem transient_alt_adiabaticVarianceProfile_klDiv_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (t_r : ℝ≥0) (k T_eff Δf δ : ℝ)
    {W_A W_B : ℝ≥0 → Ω → ℝ}
    (hA_meas : ∀ t, Measurable (W_A t)) (hB_meas : ∀ t, Measurable (W_B t))
    (h_ident : P.map (fun ω t ↦ W_A t ω) = P.map (fun ω t ↦ W_B t ω))
    (h_indep : IndepFun (fun ω t ↦ W_A t ω) (fun ω t ↦ W_B t ω) P) :
    let E_0 : Set Ω := {ω | δ ≤ |W_A t_r ω - W_B t_r ω| ∧ W_A t_r ω < W_B t_r ω}
    let E_1 : Set Ω := {ω | δ ≤ |W_A t_r ω - W_B t_r ω| ∧ W_B t_r ω < W_A t_r ω}
    klDiv
      ((P.restrict E_0).map (fun ω ↦ adiabaticVarianceProfile k T_eff Δf (W_A · ω) (W_B · ω)))
      ((P.restrict E_1).map (fun ω ↦ adiabaticVarianceProfile k T_eff Δf (W_A · ω) (W_B · ω))) =
        0 := by
  intro E_0 E_1
  have heq := transient_alt_observable_law_eq t_r δ hA_meas hB_meas h_ident h_indep
    (adiabaticVarianceProfile k T_eff Δf)
    (adiabaticVarianceProfile_symm k T_eff Δf)
    (measurable_adiabaticVarianceProfile k T_eff Δf)
  rw [heq, klDiv_self]

end AlternativeEndpointProtocol

section NonVacuityWitness

private noncomputable def clampInterval (a b x : ℝ) : ℝ := max a (min b x)

private lemma clampInterval_comm_reflect (x : ℝ) :
    6 - clampInterval 1 5 x = clampInterval 1 5 (6 - x) := by
  unfold clampInterval
  rcases le_total x 5 with h5 | h5
  · rcases le_total 1 x with h1 | h1
    · rw [min_eq_right h5, max_eq_right h1, min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_left h1, min_eq_left (by linarith),
        max_eq_right (by linarith)]
      norm_num
  · rw [min_eq_left h5, max_eq_right (by norm_num), min_eq_right (by linarith),
      max_eq_left (by linarith)]
    norm_num

private lemma gaussianReal_std_pos_on_nonempty_interval {s : Set ℝ}
    (hs : MeasurableSet s) (hvol : volume s ≠ 0) :
    0 < gaussianReal 0 1 s := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ hs, pos_iff_ne_zero]
  intro hzero
  rw [lintegral_eq_zero_iff (measurable_gaussianPDF 0 1)] at hzero
  have hfalse : ∀ᵐ x ∂(volume.restrict s), False := by
    filter_upwards [hzero] with x hx
    exact (gaussianPDF_pos 0 one_ne_zero x).ne' hx
  rw [ae_iff] at hfalse
  have hvol_zero : volume s = 0 := by
    simpa [Measure.restrict_apply .univ] using hfalse
  exact hvol hvol_zero

/-- Concrete continuous-time non-vacuity witness for Section 8 (`R_L = 2`, `R_H = 4`, midpoint
`3 = (2 + 4) / 2`, horizon `t_r = 1`): exhibits a product Wiener probability space carrying i.i.d.
continuous-time clamped Brownian resistance processes `(W_A, W_B)` starting at `3`, everywhere
strictly positive (`≥ 1`), symmetric under reflection about `3`, with strictly non-degenerate
hitting probability `0 < p < 1` and joint completion probability `0 < p² < 1`. -/
theorem transient_randomWalk_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W_A W_B : ℝ≥0 → Ω → ℝ),
      (∀ t, Measurable (W_A t)) ∧
      (∀ t, Measurable (W_B t)) ∧
      (∀ ω, Continuous (W_A · ω)) ∧
      (∀ ω, Continuous (W_B · ω)) ∧
      (∀ ω, W_A 0 ω = transientInitResistance 2 4 ∧
        W_B 0 ω = transientInitResistance 2 4) ∧
      (∀ t ω, 0 < W_A t ω ∧ 0 < W_B t ω) ∧
      P.map (fun ω t ↦ W_A t ω) = P.map (fun ω t ↦ W_B t ω) ∧
      IndepFun (fun ω t ↦ W_A t ω) (fun ω t ↦ W_B t ω) P ∧
      P.map (fun ω t ↦ reflectMid 2 4 (W_A · ω) t) = P.map (fun ω t ↦ W_A t ω) ∧
      0 < P {ω | reachedTarget 1 2 (W_A · ω)} ∧
      P {ω | reachedTarget 1 2 (W_A · ω)} < 1 ∧
      P {ω | reachedTarget 1 2 (W_A · ω)} = P {ω | reachedTarget 1 4 (W_A · ω)} ∧
      0 < P {ω | reachedTarget 1 2 (W_A · ω) ∧ reachedTarget 1 4 (W_B · ω)} ∧
      P {ω | reachedTarget 1 2 (W_A · ω) ∧ reachedTarget 1 4 (W_B · ω)} < 1 := by
  let Ω₀ := ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := stdWienerInfinitePi
  let B : ℝ≥0 → Ω₀ → ℝ := gluedWienerProcess
  let W₀ : ℝ≥0 → Ω₀ → ℝ := fun t ω ↦ clampInterval 1 5 (3 + B t ω)
  let Ω := Ω₀ × Ω₀
  let P : Measure Ω := P₀.prod P₀
  let W_A : ℝ≥0 → Ω → ℝ := fun t p ↦ W₀ t p.1
  let W_B : ℝ≥0 → Ω → ℝ := fun t p ↦ W₀ t p.2
  have hB_meas : ∀ t, Measurable (B t) := measurable_gluedWienerProcess
  have hB_cont : ∀ ω, Continuous (B · ω) := continuous_gluedWienerProcess
  have hB_zero : ∀ ω, B 0 ω = 0 := gluedWienerProcess_zero
  have hclamp_cont : Continuous (clampInterval 1 5) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_meas : Measurable (clampInterval 1 5) := hclamp_cont.measurable
  have hW₀_meas : ∀ t, Measurable (W₀ t) := fun t ↦
    hclamp_meas.comp ((measurable_const.add (hB_meas t)))
  have hW₀_cont : ∀ ω, Continuous (W₀ · ω) := fun ω ↦
    hclamp_cont.comp (continuous_const.add (hB_cont ω))
  have hA_meas : ∀ t, Measurable (W_A t) := fun t ↦ (hW₀_meas t).comp measurable_fst
  have hB_meas' : ∀ t, Measurable (W_B t) := fun t ↦ (hW₀_meas t).comp measurable_snd
  have hA_cont : ∀ p, Continuous (W_A · p) := fun p ↦ hW₀_cont p.1
  have hB_cont' : ∀ p, Continuous (W_B · p) := fun p ↦ hW₀_cont p.2
  have h_init : ∀ p, W_A 0 p = transientInitResistance 2 4 ∧
      W_B 0 p = transientInitResistance 2 4 := by
    intro p
    simp only [W_A, W_B, W₀, hB_zero, add_zero, transientInitResistance, clampInterval]
    norm_num
  have h_pos : ∀ t p, 0 < W_A t p ∧ 0 < W_B t p := by
    intro t p
    have h1 : ∀ x : ℝ, 0 < clampInterval 1 5 x :=
      fun x ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    exact ⟨h1 _, h1 _⟩
  have hW₀_pi : Measurable (fun ω t ↦ W₀ t ω) := Measurable.of_eval hW₀_meas
  have hA_map : P.map (fun p t ↦ W_A t p) = P₀.map (fun ω t ↦ W₀ t ω) := by
    change P.map ((fun ω t ↦ W₀ t ω) ∘ Prod.fst) = _
    rw [← Measure.map_map hW₀_pi measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hB_map : P.map (fun p t ↦ W_B t p) = P₀.map (fun ω t ↦ W₀ t ω) := by
    change P.map ((fun ω t ↦ W₀ t ω) ∘ Prod.snd) = _
    rw [← Measure.map_map hW₀_pi measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have h_ident : P.map (fun p t ↦ W_A t p) = P.map (fun p t ↦ W_B t p) := hA_map.trans hB_map.symm
  have h_indep : IndepFun (fun p t ↦ W_A t p) (fun p t ↦ W_B t p) P := by
    have hind_fst_snd : IndepFun (Prod.fst : Ω → Ω₀) Prod.snd P :=
      indepFun_prod₀ measurable_id.aemeasurable measurable_id.aemeasurable
    exact hind_fst_snd.comp hW₀_pi hW₀_pi
  have hnegB_law : P₀.map (fun ω t ↦ -B t ω) = P₀.map (fun ω t ↦ B t ω) := by
    have hB_pi : Measurable (fun ω t ↦ B t ω) := Measurable.of_eval hB_meas
    have hnegB_pi : Measurable (fun ω t ↦ -B t ω) :=
      Measurable.of_eval fun t ↦ (hB_meas t).neg
    rw [map_eq_iff_forall_finset_map_restrict_eq hnegB_pi.aemeasurable hB_pi.aemeasurable]
    intro I
    have h1 := isPreBrownianReal_gluedWienerProcess.neg.hasLaw I
    have h2 := isPreBrownianReal_gluedWienerProcess.hasLaw I
    exact h1.map_eq.trans h2.map_eq.symm
  have h_sym_W₀ : P₀.map (fun ω t ↦ reflectMid 2 4 (W₀ · ω) t) = P₀.map (fun ω t ↦ W₀ t ω) := by
    let G : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun b t ↦ clampInterval 1 5 (3 + b t)
    have hG_meas : Measurable G :=
      Measurable.of_eval fun t ↦ hclamp_meas.comp (measurable_const.add (measurable_pi_apply t))
    have hB_pi : Measurable (fun ω t ↦ B t ω) := Measurable.of_eval hB_meas
    have hnegB_pi : Measurable (fun ω t ↦ -B t ω) :=
      Measurable.of_eval fun t ↦ (hB_meas t).neg
    have h1 : (fun ω t ↦ reflectMid 2 4 (W₀ · ω) t) = G ∘ (fun ω t ↦ -B t ω) := by
      ext ω t
      simp only [reflectMid, W₀, G, Function.comp_apply]
      rw [show (2 : ℝ) + 4 - clampInterval 1 5 (3 + B t ω) = 6 - clampInterval 1 5 (3 + B t ω)
        by ring, clampInterval_comm_reflect]
      congr 1
      ring
    have h2 : (fun ω t ↦ W₀ t ω) = G ∘ (fun ω t ↦ B t ω) := rfl
    rw [h1, h2, ← Measure.map_map hG_meas hnegB_pi, ← Measure.map_map hG_meas hB_pi, hnegB_law]
  have h_sym : P.map (fun p t ↦ reflectMid 2 4 (W_A · p) t) = P.map (fun p t ↦ W_A t p) := by
    have hA_pi : Measurable (fun p t ↦ W_A t p) := Measurable.of_eval hA_meas
    have hrefA : (fun p t ↦ reflectMid 2 4 (W_A · p) t) =
        reflectMid 2 4 ∘ (fun p t ↦ W_A t p) := rfl
    have hrefW₀ : (fun ω t ↦ reflectMid 2 4 (W₀ · ω) t) =
        reflectMid 2 4 ∘ (fun ω t ↦ W₀ t ω) := rfl
    rw [hrefA, ← Measure.map_map (measurable_reflectMid 2 4) hA_pi, hA_map,
      Measure.map_map (measurable_reflectMid 2 4) hW₀_pi, ← hrefW₀, h_sym_W₀]
  have hhit_eq : P {p | reachedTarget 1 2 (W_A · p)} = P {p | reachedTarget 1 4 (W_A · p)} :=
    transient_hitting_prob_eq_of_symmetric 1 hA_meas hA_cont h_sym
  have hhit4_iff : ∀ ω : Ω₀,
      reachedTarget 1 4 (W₀ · ω) ↔ levelPassageTime B 1 ω ≤ 1 := by
    intro ω
    rw [levelPassageTime_def,
      show (1 : WithTop ℝ≥0) = ((1 : ℝ≥0) : WithTop ℝ≥0) from rfl,
      IsClosed.hittingAfter_le_iff isClosed_Ici (hB_cont ω)]
    constructor
    · rintro ⟨t, ht, hwt⟩
      have hB_eq : B t ω = 1 := by
        have hc : clampInterval 1 5 (3 + B t ω) = 4 := hwt
        unfold clampInterval at hc
        rcases le_total (3 + B t ω) 5 with h5 | h5
        · rw [min_eq_right h5] at hc
          rcases le_total 1 (3 + B t ω) with h1 | h1
          · rw [max_eq_right h1] at hc
            linarith
          · rw [max_eq_left h1] at hc
            norm_num at hc
        · rw [min_eq_left h5] at hc
          norm_num at hc
      exact ⟨t, ht, hB_eq.ge⟩
    · rintro ⟨u, hu, hBu⟩
      have h0le : B 0 ω ≤ 1 := by rw [hB_zero]; exact zero_le_one
      have h_ivt := intermediate_value_Icc hu.1 (hB_cont ω).continuousOn ⟨h0le, hBu⟩
      obtain ⟨t, ht_mem, hBt⟩ := h_ivt
      refine ⟨t, ⟨zero_le, ht_mem.2.trans hu.2⟩, ?_⟩
      simp only [W₀, hBt, clampInterval]
      norm_num
  have hhit4_val : P {p | reachedTarget 1 4 (W_A · p)} = 2 * gaussianReal 0 1 (Set.Ici 1) := by
    have hm4_W₀ : MeasurableSet {ω | reachedTarget 1 4 (W₀ · ω)} :=
      measurableSet_reachedTarget hW₀_meas hW₀_cont 1 4
    have hsetA : {p : Ω | reachedTarget 1 4 (W_A · p)} =
        Prod.fst ⁻¹' {ω : Ω₀ | reachedTarget 1 4 (W₀ · ω)} := rfl
    have hP_fst : P {p | reachedTarget 1 4 (W_A · p)} = P₀ {ω | reachedTarget 1 4 (W₀ · ω)} := by
      rw [hsetA, ← Measure.map_apply measurable_fst hm4_W₀, Measure.map_fst_prod, measure_univ,
        one_smul]
    have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      fun t ↦ (hB_meas t).stronglyMeasurable
    have hrefl : P₀ {ω | levelPassageTime B 1 ω ≤ 1} = 2 * P₀ {ω | 1 ≤ B 1 ω} :=
      hfilt.measure_levelPassageTime_le_eq_two_mul hB_cont hB_zero one_pos zero_lt_one
    have hlaw1 : P₀ {ω | 1 ≤ B 1 ω} = gaussianReal 0 1 (Set.Ici 1) := by
      have hev := (isPreBrownianReal_gluedWienerProcess.hasLaw_eval 1).map_eq
      rw [← hev, Measure.map_apply (hB_meas 1) measurableSet_Ici]
      rfl
    rw [hP_fst, show {ω : Ω₀ | reachedTarget 1 4 (W₀ · ω)} =
        {ω : Ω₀ | levelPassageTime B 1 ω ≤ 1} from Set.ext hhit4_iff, hrefl, hlaw1]
  have h_gauss_pos : 0 < gaussianReal 0 1 (Set.Ici (1 : ℝ)) := by
    refine lt_of_lt_of_le (gaussianReal_std_pos_on_nonempty_interval measurableSet_Ioi ?_)
      (measure_mono Set.Ioi_subset_Ici_self)
    rw [Real.volume_Ioi]
    exact ENNReal.top_ne_zero
  have h_two_gauss_lt_one : 2 * gaussianReal 0 1 (Set.Ici (1 : ℝ)) < 1 := by
    have hneg : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
      have h := gaussianReal_map_const_mul (-1 : ℝ) (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
      simpa using h
    have hsym_Iic : gaussianReal 0 1 (Set.Iic (-1 : ℝ)) = gaussianReal 0 1 (Set.Ici (1 : ℝ)) := by
      conv_lhs => rw [← hneg]
      rw [Measure.map_apply measurable_neg measurableSet_Iic]
      congr 1
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
      exact neg_le_neg_iff
    have h_mid_pos : 0 < gaussianReal 0 1 (Set.Ioo (-1 : ℝ) 1) := by
      refine gaussianReal_std_pos_on_nonempty_interval measurableSet_Ioo ?_
      rw [Real.volume_Ioo]
      norm_num
    have h_disj1 : Disjoint (Set.Iic (-1 : ℝ)) (Set.Ioo (-1 : ℝ) 1) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
    have h_disj2 : Disjoint (Set.Iic (-1 : ℝ) ∪ Set.Ioo (-1 : ℝ) 1) (Set.Ici (1 : ℝ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rcases hx1 with h | h
        · linarith [show x ≤ -1 from h, show 1 ≤ x from hx2]
        · exact not_le_of_gt h.2 hx2
    have hunion : (Set.Iic (-1 : ℝ) ∪ Set.Ioo (-1 : ℝ) 1) ∪ Set.Ici (1 : ℝ) = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ici, Set.mem_univ, iff_true]
      rcases le_or_gt x (-1) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases lt_or_ge x 1 with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    have hsum : gaussianReal 0 1 (Set.Iic (-1 : ℝ)) +
        gaussianReal 0 1 (Set.Ioo (-1 : ℝ) 1) + gaussianReal 0 1 (Set.Ici (1 : ℝ)) = 1 := by
      rw [← measure_union h_disj1 measurableSet_Ioo,
        ← measure_union h_disj2 measurableSet_Ici, hunion, measure_univ]
    rw [hsym_Iic] at hsum
    have hsum' : 2 * gaussianReal 0 1 (Set.Ici (1 : ℝ)) +
        gaussianReal 0 1 (Set.Ioo (-1 : ℝ) 1) = 1 := by
      calc 2 * gaussianReal 0 1 (Set.Ici (1 : ℝ)) + gaussianReal 0 1 (Set.Ioo (-1 : ℝ) 1)
          = gaussianReal 0 1 (Set.Ici (1 : ℝ)) + gaussianReal 0 1 (Set.Ioo (-1 : ℝ) 1) +
            gaussianReal 0 1 (Set.Ici (1 : ℝ)) := by ring
        _ = 1 := hsum
    have hle : 2 * gaussianReal 0 1 (Set.Ici (1 : ℝ)) + gaussianReal 0 1 (Set.Ioo (-1 : ℝ) 1) ≤ 1 :=
      hsum'.le
    by_contra hge
    rw [not_lt] at hge
    have h_gt : 1 < 2 * gaussianReal 0 1 (Set.Ici (1 : ℝ)) +
        gaussianReal 0 1 (Set.Ioo (-1 : ℝ) 1) := by
      calc (1 : ℝ≥0∞) = 1 + 0 := (add_zero 1).symm
        _ < 2 * gaussianReal 0 1 (Set.Ici (1 : ℝ)) + gaussianReal 0 1 (Set.Ioo (-1 : ℝ) 1) :=
          ENNReal.add_lt_add_of_le_of_lt ENNReal.one_ne_top hge h_mid_pos
    exact not_le_of_gt h_gt hle
  have hp_pos : 0 < P {p | reachedTarget 1 2 (W_A · p)} := by
    rw [hhit_eq, hhit4_val]
    exact ENNReal.mul_pos (by norm_num) h_gauss_pos.ne'
  have hp_lt_one : P {p | reachedTarget 1 2 (W_A · p)} < 1 := by
    rw [hhit_eq, hhit4_val]
    exact h_two_gauss_lt_one
  have hprod_eq : P {p | reachedTarget 1 2 (W_A · p) ∧ reachedTarget 1 4 (W_B · p)} =
      P {p | reachedTarget 1 2 (W_A · p)} * P {p | reachedTarget 1 4 (W_A · p)} := by
    have hset : {p : Ω | reachedTarget 1 2 (W_A · p) ∧ reachedTarget 1 4 (W_B · p)} =
        {ω | reachedTarget 1 2 (W₀ · ω)} ×ˢ {ω | reachedTarget 1 4 (W₀ · ω)} := rfl
    have hm2 : MeasurableSet {ω | reachedTarget 1 2 (W₀ · ω)} :=
      measurableSet_reachedTarget hW₀_meas hW₀_cont 1 2
    have hm4 : MeasurableSet {ω | reachedTarget 1 4 (W₀ · ω)} :=
      measurableSet_reachedTarget hW₀_meas hW₀_cont 1 4
    have hA2 : P {p | reachedTarget 1 2 (W_A · p)} = P₀ {ω | reachedTarget 1 2 (W₀ · ω)} := by
      change P (Prod.fst ⁻¹' {ω | reachedTarget 1 2 (W₀ · ω)}) = _
      rw [← Measure.map_apply measurable_fst hm2, Measure.map_fst_prod, measure_univ, one_smul]
    have hA4 : P {p | reachedTarget 1 4 (W_A · p)} = P₀ {ω | reachedTarget 1 4 (W₀ · ω)} := by
      change P (Prod.fst ⁻¹' {ω | reachedTarget 1 4 (W₀ · ω)}) = _
      rw [← Measure.map_apply measurable_fst hm4, Measure.map_fst_prod, measure_univ, one_smul]
    rw [hset, Measure.prod_prod, hA2, hA4]
  have hjoint_pos : 0 < P {p | reachedTarget 1 2 (W_A · p) ∧ reachedTarget 1 4 (W_B · p)} := by
    rw [hprod_eq, ← hhit_eq]
    exact ENNReal.mul_pos hp_pos.ne' hp_pos.ne'
  have hjoint_lt_one : P {p | reachedTarget 1 2 (W_A · p) ∧ reachedTarget 1 4 (W_B · p)} < 1 := by
    rw [hprod_eq, ← hhit_eq]
    have hle : P {p | reachedTarget 1 2 (W_A · p)} * P {p | reachedTarget 1 2 (W_A · p)} ≤
        1 * P {p | reachedTarget 1 2 (W_A · p)} :=
      mul_le_mul_of_nonneg_right hp_lt_one.le zero_le
    rw [one_mul] at hle
    exact lt_of_le_of_lt hle hp_lt_one
  exact ⟨Ω, inferInstance, P, inferInstance, W_A, W_B, hA_meas, hB_meas', hA_cont, hB_cont',
    h_init, h_pos, h_ident, h_indep, h_sym, hp_pos, hp_lt_one, hhit_eq, hjoint_pos, hjoint_lt_one⟩

end NonVacuityWitness

end Papers.arxiv_1302_3901
