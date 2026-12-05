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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transient Protocol for Practically-Perfect Security

This module formalizes Section 8 and Eq. (22) of Laszlo B. Kish, *"Enhanced secure key exchange
systems based on the Johnson-noise scheme"* (`arXiv:1302.3901`, `paper.md:233–251`).

## Main definitions

* `transientInitResistance`: initial midpoint resistance `R_A(0) = R_B(0) = (R_L + R_H) / 2`
  (Eq. (22), `paper.md:241`).
* `reachedTarget`, `stopAtTarget`: target-hitting predicate and stopped trajectory operator for
  a finite-horizon random walk on resistances (`paper.md:246–248`).
* `reflectMid`: reflection of a resistance trajectory about `(R_L + R_H) / 2`.
* `adiabaticVarianceProfile`: trajectory of instantaneous adiabatic channel voltage and current
  mean-square levels.

## Main results

* `transientInitResistance_pos`, `transientInitResistance_mem_Ioo`,
  `transientInitResistance_dist_eq`: positivity, interior midpoint property, and equal distance
  to `R_L` and `R_H` (Eq. (22)).
* `transientInit_channelMeanSq`, `adiabatic_path_equilibrium`: target-independent initial
  equilibration and instantaneous adiabatic thermal power balance + channel-law symmetry along
  every positive resistance trajectory.
* `transient_hitting_prob_eq_of_symmetric`: under any reflection-symmetric walk law centered at
  `(R_L + R_H) / 2`, the hitting probabilities for `R_L` and `R_H` are equal.
* `transient_accept_prob_LH_eq_HL`, `transient_observable_law_LH_eq_HL`,
  `transient_restricted_observable_law_LH_eq_HL`: for any independent identically distributed
  random walks executed by Alice and Bob, both the completion/cancellation probability and the
  full-horizon distribution of every symmetric adiabatic channel observable (both unconditional
  and restricted to non-cancelled runs) are identical under `LH` and `HL` (`klDiv = 0`).
* `transient_randomWalk_nonvacuity_witness`: concrete non-degenerate 2-step symmetric random walk
  centered at `(2 + 4) / 2 = 3` (all resistances strictly positive) with hitting probability
  `1 / 2` and joint completion probability `1 / 4`.
-/

public section

namespace Papers.arxiv_1302_3901

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

section MidpointAndAdiabaticEquilibrium

/-- Initial resistance `R_A(0) = R_B(0) = (R_L + R_H) / 2` shared by Alice and Bob at the start
of each KLJN clock period in the transient protocol (Eq. (22), `paper.md:241`). -/
@[expose] noncomputable def transientInitResistance (R_L R_H : ℝ) : ℝ :=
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

/-- Adiabatic thermal equilibrium along arbitrary positive resistance trajectories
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

section RandomWalkSymmetry

/-- Predicate asserting that a finite-horizon resistance walk `w : Fin (N + 1) → ℝ` reaches
`target` within the pre-agreed time period `N` (`paper.md:246–248`). -/
@[expose] def reachedTarget {N : ℕ} (target : ℝ) (w : Fin (N + 1) → ℝ) : Prop :=
  ∃ t : Fin (N + 1), w t = target

/-- Stopped resistance trajectory (`paper.md:246`): follows `w` until `target` is first hit,
and remains constant at `target` thereafter. -/
@[expose] noncomputable def stopAtTarget {N : ℕ} (target : ℝ) (w : Fin (N + 1) → ℝ)
    (t : Fin (N + 1)) : ℝ := by
  classical
  exact if ∃ s : Fin (N + 1), s ≤ t ∧ w s = target then target else w t

/-- Once `w` reaches `target` at time `s`, the stopped trajectory equals `target` for all
`t ≥ s`. -/
theorem stopAtTarget_eq_of_reached_le {N : ℕ} {target : ℝ} {w : Fin (N + 1) → ℝ}
    {s t : Fin (N + 1)} (hst : s ≤ t) (hs : w s = target) :
    stopAtTarget target w t = target := by
  unfold stopAtTarget
  have h : ∃ s' : Fin (N + 1), s' ≤ t ∧ w s' = target := ⟨s, hst, hs⟩
  simp [h]

/-- If `w` reaches `target` within horizon `N`, the stopped trajectory ends at `target`. -/
theorem stopAtTarget_last_of_reached {N : ℕ} {target : ℝ} {w : Fin (N + 1) → ℝ}
    (h : reachedTarget target w) :
    stopAtTarget target w (Fin.last N) = target := by
  obtain ⟨s, hs⟩ := h
  exact stopAtTarget_eq_of_reached_le (Fin.le_last s) hs

/-- Pointwise reflection of a resistance trajectory about the midpoint `(R_L + R_H) / 2`. -/
@[expose] def reflectMid {N : ℕ} (R_L R_H : ℝ) (w : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun t ↦ R_L + R_H - w t

/-- Reflection about `(R_L + R_H) / 2` is an involution on trajectories. -/
theorem reflectMid_involutive {N : ℕ} (R_L R_H : ℝ) :
    Function.Involutive (reflectMid (N := N) R_L R_H) := by
  intro w
  ext t
  unfold reflectMid
  ring

/-- Reflection about `(R_L + R_H) / 2` exchanges the events of hitting `R_L` and hitting `R_H`. -/
theorem reachedTarget_reflectMid_iff {N : ℕ} (R_L R_H : ℝ) (w : Fin (N + 1) → ℝ) :
    reachedTarget R_L (reflectMid R_L R_H w) ↔ reachedTarget R_H w := by
  unfold reachedTarget reflectMid
  constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by linarith⟩

/-- Measurability of `reflectMid`. -/
@[fun_prop]
theorem measurable_reflectMid {N : ℕ} (R_L R_H : ℝ) :
    Measurable (reflectMid (N := N) R_L R_H) := by
  unfold reflectMid
  exact Measurable.of_eval fun t ↦ measurable_const.sub (measurable_pi_apply t)

/-- Measurability of the target-hitting event `{w | reachedTarget target w}`. -/
theorem measurableSet_reachedTarget {N : ℕ} (target : ℝ) :
    MeasurableSet {w : Fin (N + 1) → ℝ | reachedTarget target w} := by
  have heq : {w : Fin (N + 1) → ℝ | reachedTarget target w} =
      ⋃ t : Fin (N + 1), {w : Fin (N + 1) → ℝ | w t = target} := by
    ext w
    simp [reachedTarget]
  rw [heq]
  exact MeasurableSet.iUnion fun t ↦
    measurableSet_eq_fun (measurable_pi_apply t) measurable_const

/-- Under any walk distribution `μ` symmetric under reflection about `(R_L + R_H) / 2`, the
probabilities of reaching `R_L` and reaching `R_H` within horizon `N` are identical. -/
theorem transient_hitting_prob_eq_of_symmetric {N : ℕ} {R_L R_H : ℝ}
    {μ : Measure (Fin (N + 1) → ℝ)} (hsym : μ.map (reflectMid R_L R_H) = μ) :
    μ {w | reachedTarget R_L w} = μ {w | reachedTarget R_H w} := by
  have hmeas := measurableSet_reachedTarget (N := N) R_L
  have hpre : reflectMid (N := N) R_L R_H ⁻¹' {w : Fin (N + 1) → ℝ | reachedTarget R_L w} =
      {w : Fin (N + 1) → ℝ | reachedTarget R_H w} := by
    ext w
    exact reachedTarget_reflectMid_iff R_L R_H w
  calc μ {w | reachedTarget R_L w}
      = (μ.map (reflectMid R_L R_H)) {w | reachedTarget R_L w} := by rw [hsym]
    _ = μ (reflectMid R_L R_H ⁻¹' {w | reachedTarget R_L w}) :=
        Measure.map_apply (measurable_reflectMid R_L R_H) hmeas
    _ = μ {w | reachedTarget R_H w} := by rw [hpre]

/-- For independent identically distributed walks `(W_A, W_B) ~ μ.prod μ`, the probability that
both Alice and Bob reach their targets within horizon `N` is identical under `LH` (`(R_L, R_H)`)
and `HL` (`(R_H, R_L)`) — hence cancellation probabilities are identical (`paper.md:246–248`). -/
theorem transient_accept_prob_LH_eq_HL {N : ℕ} (R_L R_H : ℝ)
    (μ : Measure (Fin (N + 1) → ℝ)) [SFinite μ] :
    (μ.prod μ) {p | reachedTarget R_L p.1 ∧ reachedTarget R_H p.2} =
      (μ.prod μ) {p | reachedTarget R_H p.1 ∧ reachedTarget R_L p.2} := by
  have hset : {p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) |
        reachedTarget R_L p.1 ∧ reachedTarget R_H p.2} =
      {w | reachedTarget R_L w} ×ˢ {w | reachedTarget R_H w} := rfl
  have hset' : {p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) |
        reachedTarget R_H p.1 ∧ reachedTarget R_L p.2} =
      {w | reachedTarget R_H w} ×ˢ {w | reachedTarget R_L w} := rfl
  rw [hset, hset', Measure.prod_prod, Measure.prod_prod, mul_comm]

/-- Full-horizon `LH` vs `HL` indistinguishability of any party-symmetric trajectory observable
`Φ` (`∀ wA wB, Φ wA wB = Φ wB wA`) under i.i.d. random walks `(W_A, W_B) ~ μ.prod μ`
(`paper.md:244–248`). -/
theorem transient_observable_law_LH_eq_HL {N : ℕ} {β : Type*} [MeasurableSpace β]
    (R_L R_H : ℝ) (μ : Measure (Fin (N + 1) → ℝ)) [SFinite μ]
    (Φ : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) → β)
    (hΦ_sym : ∀ wA wB, Φ wA wB = Φ wB wA)
    (hΦ_meas : Measurable (fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦
      Φ (stopAtTarget R_L p.1) (stopAtTarget R_H p.2))) :
    (μ.prod μ).map (fun p ↦ Φ (stopAtTarget R_L p.1) (stopAtTarget R_H p.2)) =
      (μ.prod μ).map (fun p ↦ Φ (stopAtTarget R_H p.1) (stopAtTarget R_L p.2)) := by
  have hcomp : (fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦
        Φ (stopAtTarget R_L p.1) (stopAtTarget R_H p.2)) ∘ Prod.swap =
      fun p ↦ Φ (stopAtTarget R_H p.1) (stopAtTarget R_L p.2) := by
    ext ⟨wA, wB⟩
    exact hΦ_sym (stopAtTarget R_L wB) (stopAtTarget R_H wA)
  calc (μ.prod μ).map (fun p ↦ Φ (stopAtTarget R_L p.1) (stopAtTarget R_H p.2))
      = ((μ.prod μ).map Prod.swap).map
          (fun p ↦ Φ (stopAtTarget R_L p.1) (stopAtTarget R_H p.2)) := by
        rw [Measure.prod_swap]
    _ = (μ.prod μ).map
          ((fun p ↦ Φ (stopAtTarget R_L p.1) (stopAtTarget R_H p.2)) ∘ Prod.swap) :=
        Measure.map_map hΦ_meas measurable_swap
    _ = (μ.prod μ).map (fun p ↦ Φ (stopAtTarget R_H p.1) (stopAtTarget R_L p.2)) := by
        rw [hcomp]

/-- Conditional (non-cancelled) full-horizon `LH` vs `HL` indistinguishability: restricting the
i.i.d. walk measure to the non-cancelled event (both parties reach their targets within horizon
`N`), every symmetric adiabatic trajectory observable has the exact same measure (hence zero KL
divergence) under `LH` and `HL` (`paper.md:246–248`). -/
theorem transient_restricted_observable_law_LH_eq_HL {N : ℕ} {β : Type*} [MeasurableSpace β]
    (R_L R_H : ℝ) (μ : Measure (Fin (N + 1) → ℝ)) [SFinite μ]
    (Φ : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) → β)
    (hΦ_sym : ∀ wA wB, Φ wA wB = Φ wB wA)
    (hΦ_meas : Measurable (fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦
      Φ (stopAtTarget R_L p.1) (stopAtTarget R_H p.2))) :
    let S_LH : Set ((Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      {p | reachedTarget R_L p.1 ∧ reachedTarget R_H p.2}
    let S_HL : Set ((Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      {p | reachedTarget R_H p.1 ∧ reachedTarget R_L p.2}
    ((μ.prod μ).restrict S_LH).map
        (fun p ↦ Φ (stopAtTarget R_L p.1) (stopAtTarget R_H p.2)) =
      ((μ.prod μ).restrict S_HL).map
        (fun p ↦ Φ (stopAtTarget R_H p.1) (stopAtTarget R_L p.2)) := by
  intro S_LH S_HL
  have hS_LH : MeasurableSet S_LH :=
    (measurableSet_reachedTarget R_L).prod (measurableSet_reachedTarget R_H)
  have hswap_restrict : ((μ.prod μ).restrict S_HL).map Prod.swap = (μ.prod μ).restrict S_LH := by
    ext A hA
    have hpre : Prod.swap ⁻¹' (A ∩ S_LH) = (Prod.swap ⁻¹' A) ∩ S_HL := by
      ext ⟨wA, wB⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, Prod.swap_prod_mk, S_LH, S_HL,
        Set.mem_ofPred_eq, and_comm]
    calc (((μ.prod μ).restrict S_HL).map Prod.swap) A
        = (μ.prod μ) ((Prod.swap ⁻¹' A) ∩ S_HL) := by
          rw [Measure.map_apply measurable_swap hA, Measure.restrict_apply (measurable_swap hA)]
      _ = (μ.prod μ) (Prod.swap ⁻¹' (A ∩ S_LH)) := by rw [hpre]
      _ = ((μ.prod μ).map Prod.swap) (A ∩ S_LH) :=
          (Measure.map_apply measurable_swap (hA.inter hS_LH)).symm
      _ = (μ.prod μ) (A ∩ S_LH) := by rw [Measure.prod_swap]
      _ = ((μ.prod μ).restrict S_LH) A := (Measure.restrict_apply hA).symm
  have hcomp : (fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦
        Φ (stopAtTarget R_L p.1) (stopAtTarget R_H p.2)) ∘ Prod.swap =
      fun p ↦ Φ (stopAtTarget R_H p.1) (stopAtTarget R_L p.2) := by
    ext ⟨wA, wB⟩
    exact hΦ_sym (stopAtTarget R_L wB) (stopAtTarget R_H wA)
  calc ((μ.prod μ).restrict S_LH).map
          (fun p ↦ Φ (stopAtTarget R_L p.1) (stopAtTarget R_H p.2))
      = (((μ.prod μ).restrict S_HL).map Prod.swap).map
          (fun p ↦ Φ (stopAtTarget R_L p.1) (stopAtTarget R_H p.2)) := by
        rw [hswap_restrict]
    _ = ((μ.prod μ).restrict S_HL).map
          ((fun p ↦ Φ (stopAtTarget R_L p.1) (stopAtTarget R_H p.2)) ∘ Prod.swap) :=
        Measure.map_map hΦ_meas measurable_swap
    _ = ((μ.prod μ).restrict S_HL).map
          (fun p ↦ Φ (stopAtTarget R_H p.1) (stopAtTarget R_L p.2)) := by
        rw [hcomp]

/-- Trajectory of instantaneous adiabatic channel voltage and current mean-square levels along
resistance paths `(wA, wB)`. -/
@[expose] noncomputable def adiabaticVarianceProfile {N : ℕ} (k T_eff Δf : ℝ)
    (wA wB : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ × ℝ :=
  fun t ↦ (channelVoltageMeanSq k T_eff Δf (wA t) (wB t),
    channelCurrentMeanSq k T_eff Δf (wA t) (wB t))

/-- The adiabatic channel variance profile is party-symmetric at every time step. -/
theorem adiabaticVarianceProfile_symm {N : ℕ} (k T_eff Δf : ℝ) (wA wB : Fin (N + 1) → ℝ) :
    adiabaticVarianceProfile k T_eff Δf wA wB = adiabaticVarianceProfile k T_eff Δf wB wA := by
  ext t
  · exact channelVoltageMeanSq_comm k T_eff Δf (wA t) (wB t)
  · exact channelCurrentMeanSq_comm k T_eff Δf (wA t) (wB t)

/-- Measurability of `stopAtTarget`. -/
@[fun_prop]
theorem measurable_stopAtTarget {N : ℕ} (target : ℝ) :
    Measurable (stopAtTarget (N := N) target) := by
  classical
  refine Measurable.of_eval fun t ↦ ?_
  have hset : MeasurableSet
      {w : Fin (N + 1) → ℝ | ∃ s : Fin (N + 1), s ≤ t ∧ w s = target} := by
    have heq : {w : Fin (N + 1) → ℝ | ∃ s : Fin (N + 1), s ≤ t ∧ w s = target} =
        ⋃ s : {s : Fin (N + 1) // s ≤ t}, {w : Fin (N + 1) → ℝ | w s.1 = target} := by
      ext w
      simp
    rw [heq]
    exact MeasurableSet.iUnion fun s ↦
      measurableSet_eq_fun (measurable_pi_apply s.1) measurable_const
  exact Measurable.ite hset measurable_const (measurable_pi_apply t)

/-- Measurability of the adiabatic channel variance profile. -/
@[fun_prop]
theorem measurable_adiabaticVarianceProfile {N : ℕ} (k T_eff Δf : ℝ) :
    Measurable (fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦
      adiabaticVarianceProfile k T_eff Δf p.1 p.2) := by
  refine Measurable.of_eval fun t ↦ ?_
  unfold adiabaticVarianceProfile
  simp_rw [channelVoltageMeanSq_formula, channelCurrentMeanSq_formula]
  have h1 : Measurable (fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦ p.1 t) :=
    (measurable_pi_apply t).comp measurable_fst
  have h2 : Measurable (fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦ p.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  exact Measurable.prodMk
    (measurable_const.mul (measurable_const.mul ((h1.mul h2).div (h1.add h2))))
    (measurable_const.mul (measurable_const.div (h1.add h2)))

/-- Instantiation of full-horizon `LH` vs `HL` indistinguishability to the adiabatic channel
variance profile (`paper.md:244–248`): the entire finite-horizon law of
`t ↦ (⟨U_c(t)²⟩, ⟨I_c(t)²⟩)` restricted to non-cancelled runs is identical under `LH` and `HL`,
with zero Kullback-Leibler divergence. -/
theorem transient_adiabaticVarianceProfile_klDiv_eq_zero {N : ℕ}
    (k T_eff Δf R_L R_H : ℝ) (μ : Measure (Fin (N + 1) → ℝ)) [IsProbabilityMeasure μ] :
    let S_LH : Set ((Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      {p | reachedTarget R_L p.1 ∧ reachedTarget R_H p.2}
    let S_HL : Set ((Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      {p | reachedTarget R_H p.1 ∧ reachedTarget R_L p.2}
    klDiv
      (((μ.prod μ).restrict S_LH).map
        (fun p ↦ adiabaticVarianceProfile k T_eff Δf
          (stopAtTarget R_L p.1) (stopAtTarget R_H p.2)))
      (((μ.prod μ).restrict S_HL).map
        (fun p ↦ adiabaticVarianceProfile k T_eff Δf
          (stopAtTarget R_H p.1) (stopAtTarget R_L p.2))) = 0 := by
  intro S_LH S_HL
  have hmeas : Measurable (fun p : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) ↦
      adiabaticVarianceProfile k T_eff Δf (stopAtTarget R_L p.1) (stopAtTarget R_H p.2)) :=
    (measurable_adiabaticVarianceProfile k T_eff Δf).comp
      (((measurable_stopAtTarget R_L).comp measurable_fst).prodMk
        ((measurable_stopAtTarget R_H).comp measurable_snd))
  have heq := transient_restricted_observable_law_LH_eq_HL R_L R_H μ
    (adiabaticVarianceProfile k T_eff Δf)
    (adiabaticVarianceProfile_symm k T_eff Δf) hmeas
  rw [heq, klDiv_self]

/-- Concrete non-degenerate symmetric 2-step random-walk witness for Section 8 (`R_L = 2`,
`R_H = 4`, midpoint `3`, all resistances strictly positive): exhibits a reflection-symmetric
probability measure `μ` on `Fin 3 → ℝ` supported on four `±1`-step trajectories starting at `3`,
with hitting probability `1 / 2` (strictly between `0` and `1`) and joint `LH`/`HL` completion
probability `1 / 4`. -/
theorem transient_randomWalk_nonvacuity_witness :
    ∃ (μ : Measure (Fin 3 → ℝ)),
      IsProbabilityMeasure μ ∧
      μ.map (reflectMid 2 4) = μ ∧
      μ {w | reachedTarget 2 w} = (2 : ℝ≥0∞)⁻¹ ∧
      μ {w | reachedTarget 4 w} = (2 : ℝ≥0∞)⁻¹ ∧
      (μ.prod μ) {p | reachedTarget 2 p.1 ∧ reachedTarget 4 p.2} = (4 : ℝ≥0∞)⁻¹ := by
  let wPP : Fin 3 → ℝ := ![3, 4, 5]
  let wPM : Fin 3 → ℝ := ![3, 4, 3]
  let wMP : Fin 3 → ℝ := ![3, 2, 3]
  let wMM : Fin 3 → ℝ := ![3, 2, 1]
  let q : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹
  let μ : Measure (Fin 3 → ℝ) :=
    q • Measure.dirac wPP + q • Measure.dirac wPM +
      q • Measure.dirac wMP + q • Measure.dirac wMM
  have hq4 : q + q + q + q = 1 := by
    have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
    have h4top : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
    calc q + q + q + q = 4 * (4 : ℝ≥0∞)⁻¹ := by ring
      _ = 1 := ENNReal.mul_inv_cancel h4 h4top
  have hq2 : q + q = (2 : ℝ≥0∞)⁻¹ := by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
    calc q + q = 2 * (4 : ℝ≥0∞)⁻¹ := by ring
      _ = 2 * (2 * 2 : ℝ≥0∞)⁻¹ := by rw [h4]
      _ = (2 * (2 : ℝ≥0∞)⁻¹) * (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl h2) (Or.inl h2top), mul_assoc]
      _ = (2 : ℝ≥0∞)⁻¹ := by rw [ENNReal.mul_inv_cancel h2 h2top, one_mul]
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp [μ, hq4]
  have hrefPP : reflectMid 2 4 wPP = wMM := by
    ext t
    fin_cases t <;> simp [reflectMid, wPP, wMM] <;> norm_num
  have hrefPM : reflectMid 2 4 wPM = wMP := by
    ext t
    fin_cases t <;> simp [reflectMid, wPM, wMP] <;> norm_num
  have hrefMP : reflectMid 2 4 wMP = wPM := by
    ext t
    fin_cases t <;> simp [reflectMid, wMP, wPM] <;> norm_num
  have hrefMM : reflectMid 2 4 wMM = wPP := by
    ext t
    fin_cases t <;> simp [reflectMid, wMM, wPP] <;> norm_num
  have hsym : μ.map (reflectMid 2 4) = μ := by
    have hm := measurable_reflectMid (N := 2) 2 4
    ext s hs
    rw [Measure.map_apply hm hs]
    have hind : ∀ w : Fin 3 → ℝ,
        (reflectMid 2 4 ⁻¹' s).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) w =
          s.indicator 1 (reflectMid 2 4 w) := by
      intro w
      by_cases hw : reflectMid 2 4 w ∈ s <;> simp [hw]
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (hm hs), Measure.dirac_apply' _ hs]
    rw [hind, hind, hind, hind, hrefPP, hrefPM, hrefMP, hrefMM]
    ring
  have h2PP : ¬ reachedTarget 2 wPP := by
    rintro ⟨t, ht⟩
    fin_cases t <;> simp [wPP] at ht
  have h2PM : ¬ reachedTarget 2 wPM := by
    rintro ⟨t, ht⟩
    fin_cases t <;> simp [wPM] at ht
  have h2MP : reachedTarget 2 wMP := ⟨1, by simp [wMP]⟩
  have h2MM : reachedTarget 2 wMM := ⟨1, by simp [wMM]⟩
  have hhit2 : μ {w | reachedTarget 2 w} = (2 : ℝ≥0∞)⁻¹ := by
    have hm2 := measurableSet_reachedTarget (N := 2) 2
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ hm2,
      Set.indicator_of_notMem (show wPP ∉ {w | reachedTarget 2 w} from h2PP),
      Set.indicator_of_notMem (show wPM ∉ {w | reachedTarget 2 w} from h2PM),
      Set.indicator_of_mem (show wMP ∈ {w | reachedTarget 2 w} from h2MP),
      Set.indicator_of_mem (show wMM ∈ {w | reachedTarget 2 w} from h2MM),
      Pi.one_apply, mul_zero, mul_one, zero_add]
    exact hq2
  have hhit4 : μ {w | reachedTarget 4 w} = (2 : ℝ≥0∞)⁻¹ := by
    rw [← transient_hitting_prob_eq_of_symmetric hsym, hhit2]
  have hprod : (μ.prod μ) {p | reachedTarget 2 p.1 ∧ reachedTarget 4 p.2} = (4 : ℝ≥0∞)⁻¹ := by
    have hset : {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | reachedTarget 2 p.1 ∧ reachedTarget 4 p.2} =
        {w | reachedTarget 2 w} ×ˢ {w | reachedTarget 4 w} := rfl
    rw [hset, Measure.prod_prod, hhit2, hhit4]
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
    rw [h4, ENNReal.mul_inv (Or.inl h2) (Or.inl h2top)]
  exact ⟨μ, hprob, hsym, hhit2, hhit4, hprod⟩

end RandomWalkSymmetry

end Papers.arxiv_1302_3901
