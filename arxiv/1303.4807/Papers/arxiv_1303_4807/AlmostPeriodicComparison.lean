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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dini Differential Comparison and Common Almost Periods

Establishes exponential differential comparison inequalities via upper-right Dini derivatives on
`[t₀, ∞)` and `[t₀, b]` as well as existence of arbitrarily large common `ε`-almost periods for
finite families of Bohr almost periodic functions and the 14 coefficient functions of system `(1.2)`
under `(H_1)`.

## Main declarations

* **Differential comparison**: `exp_mul_le_of_upperRightDini_le`,
  `exp_mul_le_of_upperRightDini_le_add`, `exp_mul_le_of_upperRightDini_le_Icc`,
  `exp_mul_le_of_upperRightDini_le_add_Icc`.
* **Common almost periods**: `isAlmostPeriodic_pi`, `IsCommonAlmostPeriod`,
  `isCommonAlmostPeriod_def`, `isCommonAlmostPeriod_neg`, `isCommonAlmostPeriod_sub`,
  `isRelativelyDense_isCommonAlmostPeriod`, `exists_common_almostPeriods_params`,
  `patchField_sub_add_norm_le_of_bound`.
-/

public section

open Filter Metric Set Topology

open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_1303_4807

/-! ### 1. Exponential Comparison via Upper-Right Dini Derivative -/

section DiniComparison

private lemma upperRightDini_exp_mul_nonpos {u : ℝ → ℝ} {t₀ c t : ℝ}
    (hdini : Real.upperRightDini u t ≤ ((-c * u t : ℝ) : EReal)) :
    Real.upperRightDini (fun s ↦ Real.exp (c * (s - t₀)) * u s) t ≤ 0 := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (c * (s - t₀))
  have hφ_pos : 0 < φ t := Real.exp_pos _
  have hφ_deriv : HasDerivAt φ (c * φ t) t := by
    simpa [φ, mul_comm] using (((hasDerivAt_id t).sub_const t₀).const_mul c).exp
  have hφ_slope : Tendsto (slope φ t) (𝓝[>] t) (𝓝 (c * φ t)) :=
    (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
      (nhdsWithin_mono t fun _ hy ↦ ne_of_gt hy)
  have hφ_cont : ContinuousAt φ t := hφ_deriv.continuousAt
  refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
  induction z using EReal.rec with
  | bot => exact absurd hz (not_lt_of_ge bot_le)
  | top => exact le_top
  | coe ε =>
    have hε : 0 < ε := EReal.coe_pos.mp hz
    let δ₁ : ℝ := (ε / 4) / (φ t + 1)
    have hδ₁ : 0 < δ₁ := div_pos (by positivity) (by positivity)
    have hlt_u : Real.upperRightDini u t < ((-c * u t + δ₁ : ℝ) : EReal) :=
      lt_of_le_of_lt hdini (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hev_u : ∀ᶠ y in 𝓝[>] t, slope u t y < -c * u t + δ₁ := by
      have h1 : Filter.limsup (fun y ↦ ((slope u t y : ℝ) : EReal)) (𝓝[>] t) <
          ((-c * u t + δ₁ : ℝ) : EReal) := by
        simpa [Real.upperRightDini_def] using hlt_u
      filter_upwards [Filter.eventually_lt_of_limsup_lt h1] with y hy
      exact EReal.coe_lt_coe_iff.mp hy
    have hφ_diff0 : Tendsto (fun y ↦ |φ y - φ t|) (𝓝[>] t) (𝓝 0) := by
      have hsub : Tendsto (fun y ↦ φ y - φ t) (𝓝 t) (𝓝 0) :=
        tendsto_sub_nhds_zero_iff.mpr hφ_cont.tendsto
      have habs : Tendsto (fun y ↦ |φ y - φ t|) (𝓝 t) (𝓝 |0|) :=
        (continuous_abs.continuousAt.tendsto).comp hsub
      rw [abs_zero] at habs
      exact habs.mono_left nhdsWithin_le_nhds
    have hev_φ1 : ∀ᶠ y in 𝓝[>] t, |φ y - φ t| < 1 :=
      hφ_diff0.eventually (Iio_mem_nhds zero_lt_one)
    have hev_φ2 : ∀ᶠ y in 𝓝[>] t, |φ y - φ t| * (|c| * |u t|) < ε / 4 := by
      have hlim : Tendsto (fun y ↦ |φ y - φ t| * (|c| * |u t|)) (𝓝[>] t) (𝓝 0) := by
        simpa using hφ_diff0.mul_const (|c| * |u t|)
      exact hlim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))
    have hev_φ3 : ∀ᶠ y in 𝓝[>] t, |slope φ t y - c * φ t| * |u t| < ε / 2 := by
      have h0 : Tendsto (fun y ↦ |slope φ t y - c * φ t|) (𝓝[>] t) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hφ_slope)
      have hlim : Tendsto (fun y ↦ |slope φ t y - c * φ t| * |u t|) (𝓝[>] t) (𝓝 0) := by
        simpa using h0.mul_const |u t|
      exact hlim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2))
    rw [Real.upperRightDini_def]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [self_mem_nhdsWithin, hev_u, hev_φ1, hev_φ2, hev_φ3] with
      y (hy : t < y) hyu hyφ1 hyφ2 hyφ3
    refine EReal.coe_le_coe_iff.mpr ?_
    have hslope_id : slope (fun s ↦ φ s * u s) t y = φ y * slope u t y + slope φ t y * u t := by
      simp only [slope_def_field]; field_simp [(sub_ne_zero.mpr hy.ne')]; ring
    have hφy_le : φ y ≤ φ t + 1 := by linarith [(abs_lt.mp hyφ1).2]
    have h1 : φ y * slope u t y ≤ φ y * (-c * u t + δ₁) :=
      mul_le_mul_of_nonneg_left hyu.le (Real.exp_pos _).le
    have h2 : φ y * (-c * u t) - φ t * (-c * u t) ≤ ε / 4 := by
      rw [show φ y * (-c * u t) - φ t * (-c * u t) = (φ y - φ t) * (-c * u t) by ring]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_neg]; exact hyφ2.le
    have h3 : φ y * δ₁ ≤ ε / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hφy_le hδ₁.le
      have hcancel : (φ t + 1) * δ₁ = ε / 4 := by
        dsimp [δ₁]; field_simp [(by positivity : φ t + 1 ≠ 0)]
      linarith
    have h4 : slope φ t y * u t - c * φ t * u t ≤ ε / 2 := by
      rw [show slope φ t y * u t - c * φ t * u t = (slope φ t y - c * φ t) * u t by ring]
      refine (le_abs_self _).trans ?_; rw [abs_mul]; exact hyφ3.le
    have hsum : φ y * (-c * u t + δ₁) + c * φ t * u t =
        (φ y * (-c * u t) - φ t * (-c * u t)) + φ y * δ₁ := by ring
    dsimp [φ] at hslope_id h2 h3 h4 hsum ⊢; linarith

private theorem exp_mul_le_of_upperRightDini_le_aux {u : ℝ → ℝ} {t₀ c : ℝ}
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hdini : ∀ t > t₀, Real.upperRightDini u t ≤ ((-c * u t : ℝ) : EReal)) :
    ∀ t ≥ t₀, u t ≤ u t₀ * Real.exp (-c * (t - t₀)) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (c * (t - t₀)) * u t
  have hg_cont : ContinuousOn g (Set.Ici t₀) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul hu_cont
  have hg_anti : AntitoneOn g (Set.Ici t₀) := by
    refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable
      (convex_Ici t₀) hg_cont (Set.countable_singleton t₀) fun t ht ↦ ?_
    exact (Real.lowerRightDini_le_upperRightDini g t).trans
      (upperRightDini_exp_mul_nonpos (hdini t (lt_of_le_of_ne ht.1 (Ne.symm ht.2))))
  intro t ht
  have hle : g t ≤ g t₀ := hg_anti le_rfl ht ht
  dsimp [g] at hle
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-c * (t - t₀))).le
  have hcancel : Real.exp (-c * (t - t₀)) * (Real.exp (c * (t - t₀)) * u t) = u t := by
    rw [← mul_assoc, ← Real.exp_add, show -c * (t - t₀) + c * (t - t₀) = 0 by ring,
      Real.exp_zero, one_mul]
  linarith

/-- **Differential comparison via upper-right Dini derivative on `[t₀, b]`**: if `u : ℝ → ℝ` is
continuous on `[t₀, b]` and satisfies `D⁺ u(t) ≤ -c u(t)` for all `t ∈ (t₀, b)`, then
`u(t) ≤ u(t₀) e^{-c(t - t₀)}` for all `t ∈ [t₀, b]`. -/
theorem exp_mul_le_of_upperRightDini_le_Icc {u : ℝ → ℝ} {t₀ b c : ℝ}
    (hu_cont : ContinuousOn u (Set.Icc t₀ b))
    (hdini : ∀ t ∈ Set.Ioo t₀ b, Real.upperRightDini u t ≤ ((-c * u t : ℝ) : EReal)) :
    ∀ t ∈ Set.Icc t₀ b, u t ≤ u t₀ * Real.exp (-c * (t - t₀)) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (c * (t - t₀)) * u t
  have hg_cont : ContinuousOn g (Set.Icc t₀ b) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul hu_cont
  have hE_count : ({t₀, b} : Set ℝ).Countable := (Set.countable_singleton b).insert t₀
  have hg_anti : AntitoneOn g (Set.Icc t₀ b) := by
    refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable
      (convex_Icc t₀ b) hg_cont hE_count fun t ht ↦ ?_
    have ht_Ioo : t ∈ Set.Ioo t₀ b := by
      refine ⟨lt_of_le_of_ne ht.1.1 (fun h ↦ ht.2 (by simp [h])),
        lt_of_le_of_ne ht.1.2 (fun h ↦ ht.2 (by simp [h]))⟩
    exact (Real.lowerRightDini_le_upperRightDini g t).trans
      (upperRightDini_exp_mul_nonpos (hdini t ht_Ioo))
  intro t ht
  have hle : g t ≤ g t₀ := hg_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp [g] at hle
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-c * (t - t₀))).le
  have hcancel : Real.exp (-c * (t - t₀)) * (Real.exp (c * (t - t₀)) * u t) = u t := by
    rw [← mul_assoc, ← Real.exp_add, show -c * (t - t₀) + c * (t - t₀) = 0 by ring,
      Real.exp_zero, one_mul]
  linarith

/-- **Differential comparison via upper-right Dini derivative**: if `u : ℝ → ℝ` is continuous on
`[t₀, ∞)` and satisfies `D⁺ u(t) ≤ -c u(t)` for all `t > t₀`, then
`u(t) ≤ u(t₀) e^{-c(t - t₀)}` for all `t ≥ t₀`. -/
theorem exp_mul_le_of_upperRightDini_le {u : ℝ → ℝ} {t₀ c : ℝ}
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hdini : ∀ t > t₀, Real.upperRightDini u t ≤ ((-c * u t : ℝ) : EReal)) :
    ∀ t ≥ t₀, u t ≤ u t₀ * Real.exp (-c * (t - t₀)) :=
  exp_mul_le_of_upperRightDini_le_aux hu_cont hdini

/-- **Inhomogeneous exponential comparison on `[t₀, b]`**: if `w : ℝ → ℝ` is continuous on
`[t₀, b]` and satisfies `D⁺ w(t) ≤ -c w(t) + M` for all `t ∈ (t₀, b)` with `c > 0` and `M ≥ 0`,
then `w(t) ≤ w(t₀) e^{-c(t - t₀)} + M / c` for all `t ∈ [t₀, b]`. -/
theorem exp_mul_le_of_upperRightDini_le_add_Icc {w : ℝ → ℝ} {t₀ b c M : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M)
    (hw_cont : ContinuousOn w (Set.Icc t₀ b))
    (hdini : ∀ t ∈ Set.Ioo t₀ b, Real.upperRightDini w t ≤ ((-c * w t + M : ℝ) : EReal)) :
    ∀ t ∈ Set.Icc t₀ b, w t ≤ w t₀ * Real.exp (-c * (t - t₀)) + M / c := by
  let u : ℝ → ℝ := fun t ↦ w t - M / c
  have hu_dini : ∀ t ∈ Set.Ioo t₀ b, Real.upperRightDini u t ≤ ((-c * u t : ℝ) : EReal) := by
    intro t ht
    rw [show u = fun s ↦ w s + (0 * s + (-M / c)) by ext s; dsimp [u]; ring,
      Real.upperRightDini_add_linear]
    simp only [EReal.coe_zero, add_zero]
    refine (hdini t ht).trans (EReal.coe_le_coe_iff.mpr ?_)
    have hcancel : -c * (w t - M / c) = -c * w t + M := by field_simp [hc.ne']; ring
    rw [show w t + (0 * t + -M / c) = w t - M / c by ring, hcancel]
  intro t ht
  have hle := exp_mul_le_of_upperRightDini_le_Icc (hw_cont.sub continuousOn_const) hu_dini t ht
  dsimp [u] at hle
  have hnonpos : -(M / c) * Real.exp (-c * (t - t₀)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hM hc.le)) (Real.exp_pos _).le
  linarith [show (w t₀ - M / c) * Real.exp (-c * (t - t₀)) =
    w t₀ * Real.exp (-c * (t - t₀)) + -(M / c) * Real.exp (-c * (t - t₀)) by ring]

/-- **Inhomogeneous exponential comparison**: if `w : ℝ → ℝ` is continuous on `[t₀, ∞)` and
satisfies `D⁺ w(t) ≤ -c w(t) + M` for all `t > t₀` with `c > 0` and `M ≥ 0`, then
`w(t) ≤ w(t₀) e^{-c(t - t₀)} + M / c` for all `t ≥ t₀`. -/
theorem exp_mul_le_of_upperRightDini_le_add {w : ℝ → ℝ} {t₀ c M : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M)
    (hw_cont : ContinuousOn w (Set.Ici t₀))
    (hdini : ∀ t > t₀, Real.upperRightDini w t ≤ ((-c * w t + M : ℝ) : EReal)) :
    ∀ t ≥ t₀, w t ≤ w t₀ * Real.exp (-c * (t - t₀)) + M / c := by
  let u : ℝ → ℝ := fun t ↦ w t - M / c
  have hu_dini : ∀ t > t₀, Real.upperRightDini u t ≤ ((-c * u t : ℝ) : EReal) := by
    intro t ht
    rw [show u = fun s ↦ w s + (0 * s + (-M / c)) by ext s; dsimp [u]; ring,
      Real.upperRightDini_add_linear]
    simp only [EReal.coe_zero, add_zero]
    refine (hdini t ht).trans (EReal.coe_le_coe_iff.mpr ?_)
    have hcancel : -c * (w t - M / c) = -c * w t + M := by field_simp [hc.ne']; ring
    rw [show w t + (0 * t + -M / c) = w t - M / c by ring, hcancel]
  intro t ht
  have hle := exp_mul_le_of_upperRightDini_le_aux (hw_cont.sub continuousOn_const) hu_dini t ht
  dsimp [u] at hle
  have hnonpos : -(M / c) * Real.exp (-c * (t - t₀)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hM hc.le)) (Real.exp_pos _).le
  linarith [show (w t₀ - M / c) * Real.exp (-c * (t - t₀)) =
    w t₀ * Real.exp (-c * (t - t₀)) + -(M / c) * Real.exp (-c * (t - t₀)) by ring]

end DiniComparison

/-! ### 2. Common Almost Periods of Finite Coefficient Families -/

section CommonAlmostPeriods

private lemma totallyBounded_range_shift_of_isAlmostPeriodic {u : ℝ → ℝ} (hu : IsAlmostPeriodic u) :
    TotallyBounded (Set.range (fun τ : ℝ ↦ BoundedContinuousFunction.shift τ
      hu.toBoundedContinuousFunction)) := by
  let f : ℝ →ᵇ ℝ := hu.toBoundedContinuousFunction
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨ℓ, _, hrel⟩ := hu.2 (ε / 3) (by positivity)
  have hshift_cont : Continuous (fun τ : ℝ ↦ BoundedContinuousFunction.shift τ f) :=
    BoundedContinuousFunction.continuous_shift_of_uniformContinuous hu.uniformContinuous
  obtain ⟨S, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.1
    ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) ℓ)).image hshift_cont).totallyBounded
      (ε / 3) (by positivity)
  refine ⟨S, hS_fin, ?_⟩
  rintro _ ⟨τ, rfl⟩
  obtain ⟨σ, hσ_ap, _, _⟩ := hrel (-τ)
  obtain ⟨c, hc_mem, hc_ball⟩ :=
    Set.mem_iUnion₂.1 (hS_cov ⟨τ + σ, ⟨by linarith, by linarith⟩, rfl⟩)
  refine Set.mem_iUnion₂.2 ⟨c, hc_mem, ?_⟩
  rw [Metric.mem_ball] at hc_ball ⊢
  have hd_shift : dist (BoundedContinuousFunction.shift τ f)
      (BoundedContinuousFunction.shift (τ + σ) f) ≤ ε / 3 := by
    rw [BoundedContinuousFunction.dist_shift, show τ - (τ + σ) = -σ by ring, dist_comm]
    have hneg := BoundedContinuousFunction.dist_shift_neg σ 0 f
    rw [dist_comm] at hneg
    have hneg' : dist f (BoundedContinuousFunction.shift (-σ) f) =
        dist (BoundedContinuousFunction.shift σ f) f := by simpa using hneg
    rw [hneg']
    exact (mem_almostPeriods_coe_iff f (by positivity) σ).mp hσ_ap
  calc
    dist (BoundedContinuousFunction.shift τ f) c
        ≤ dist (BoundedContinuousFunction.shift τ f)
            (BoundedContinuousFunction.shift (τ + σ) f) +
          dist (BoundedContinuousFunction.shift (τ + σ) f) c := dist_triangle _ _ _
    _ < ε / 3 + ε / 3 := add_lt_add_of_le_of_lt hd_shift hc_ball
    _ < ε := by linarith

/-- **Finite product of Bohr almost periodic functions**: if every coordinate `t ↦ Φ t i` (`i : ι`,
`[Fintype ι]`) is Bohr almost periodic, then `Φ : ℝ → ι → ℝ` is Bohr almost periodic. -/
theorem isAlmostPeriodic_pi {ι : Type*} [Fintype ι] {Φ : ℝ → ι → ℝ}
    (hΦ : ∀ i, IsAlmostPeriodic (fun t ↦ Φ t i)) :
    IsAlmostPeriodic Φ := by
  classical
  have hcont : Continuous Φ := continuous_pi fun i ↦ (hΦ i).continuous
  refine ⟨hcont, fun ε hε ↦ ?_⟩
  let f : ι → (ℝ →ᵇ ℝ) := fun i ↦ (hΦ i).toBoundedContinuousFunction
  have hcov_i : ∀ i : ι, ∃ S : Finset (ℝ →ᵇ ℝ),
      Set.range (fun τ : ℝ ↦ BoundedContinuousFunction.shift τ (f i)) ⊆
        ⋃ c ∈ (S : Set (ℝ →ᵇ ℝ)), Metric.ball c (ε / 3) := by
    intro i
    obtain ⟨S, hS_fin, hS⟩ := Metric.totallyBounded_iff.1
      (totallyBounded_range_shift_of_isAlmostPeriodic (hΦ i)) (ε / 3) (by positivity)
    exact ⟨hS_fin.toFinset, by simpa using hS⟩
  choose S hS using hcov_i
  let C_hit : Finset (ι → (ℝ →ᵇ ℝ)) :=
    (Fintype.piFinset S).filter
      (fun c ↦ ∃ τ : ℝ, ∀ i : ι, dist (BoundedContinuousFunction.shift τ (f i)) (c i) < ε / 3)
  have hC_hit_ne : C_hit.Nonempty := by
    have hex0 : ∀ i : ι, ∃ c ∈ S i,
        BoundedContinuousFunction.shift 0 (f i) ∈ Metric.ball c (ε / 3) := fun i ↦ by
      simpa using hS i ⟨0, rfl⟩
    choose c₀ hc₀_mem hc₀_ball using hex0
    exact ⟨c₀, Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr hc₀_mem, 0, fun i ↦ Metric.mem_ball.mp (hc₀_ball i)⟩⟩
  let hex_τ : ∀ c : C_hit, ∃ τ : ℝ,
      ∀ i : ι, dist (BoundedContinuousFunction.shift τ (f i)) (c.1 i) < ε / 3 :=
    fun c ↦ (Finset.mem_filter.mp c.2).2
  choose τ_rep hτ_rep using hex_τ
  have hC_att_ne : C_hit.attach.Nonempty := Finset.attach_nonempty_iff.mpr hC_hit_ne
  let L : ℝ := C_hit.attach.sup' hC_att_ne (fun c ↦ |τ_rep c|) + 1
  have hL_pos : 0 < L := by
    obtain ⟨c₀, hc₀⟩ := hC_hit_ne
    have h1 : |τ_rep ⟨c₀, hc₀⟩| ≤ C_hit.attach.sup' hC_att_ne (fun c ↦ |τ_rep c|) :=
      Finset.le_sup' (fun c ↦ |τ_rep c|) (Finset.mem_attach C_hit ⟨c₀, hc₀⟩)
    dsimp [L]; linarith [abs_nonneg (τ_rep ⟨c₀, hc₀⟩)]
  refine ⟨2 * L, by positivity, fun α ↦ ?_⟩
  let τ₀ : ℝ := -(α + L)
  have hex_τ₀ : ∀ i : ι, ∃ c ∈ S i,
      BoundedContinuousFunction.shift τ₀ (f i) ∈ Metric.ball c (ε / 3) := fun i ↦ by
    simpa using hS i ⟨τ₀, rfl⟩
  choose c₁ hc₁_mem hc₁_ball using hex_τ₀
  have hc₁_hit : c₁ ∈ C_hit := Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr hc₁_mem, τ₀, fun i ↦ Metric.mem_ball.mp (hc₁_ball i)⟩
  let τ : ℝ := τ_rep ⟨c₁, hc₁_hit⟩ - τ₀
  have hrep_abs := abs_le.mp (by
    have h1 : |τ_rep ⟨c₁, hc₁_hit⟩| ≤ C_hit.attach.sup' hC_att_ne (fun c ↦ |τ_rep c|) :=
      Finset.le_sup' (fun c ↦ |τ_rep c|) (Finset.mem_attach C_hit ⟨c₁, hc₁_hit⟩)
    dsimp [L]; linarith : |τ_rep ⟨c₁, hc₁_hit⟩| ≤ L)
  refine ⟨τ, fun t ↦ ?_, by dsimp [τ, τ₀]; linarith, by dsimp [τ, τ₀]; linarith⟩
  rw [dist_pi_le_iff hε.le]
  intro i
  have hdist_i : dist (BoundedContinuousFunction.shift (τ_rep ⟨c₁, hc₁_hit⟩) (f i))
      (BoundedContinuousFunction.shift τ₀ (f i)) ≤ ε := by
    calc
      dist (BoundedContinuousFunction.shift (τ_rep ⟨c₁, hc₁_hit⟩) (f i))
          (BoundedContinuousFunction.shift τ₀ (f i))
          ≤ dist (BoundedContinuousFunction.shift (τ_rep ⟨c₁, hc₁_hit⟩) (f i)) (c₁ i) +
            dist (c₁ i) (BoundedContinuousFunction.shift τ₀ (f i)) := dist_triangle _ _ _
      _ ≤ ε / 3 + ε / 3 := by
          rw [dist_comm (c₁ i)]
          exact add_le_add (hτ_rep ⟨c₁, hc₁_hit⟩ i).le
            (Metric.mem_ball.mp (hc₁_ball i)).le
      _ ≤ ε := by linarith
  have hshift_eq : dist (Φ (t + τ) i) (Φ t i) =
      dist (BoundedContinuousFunction.shift (τ_rep ⟨c₁, hc₁_hit⟩) (f i) (t - τ₀))
        (BoundedContinuousFunction.shift τ₀ (f i) (t - τ₀)) := by
    simp only [f, BoundedContinuousFunction.shift_apply,
      IsAlmostPeriodic.toBoundedContinuousFunction_apply]
    rw [show (t - τ₀) + τ_rep ⟨c₁, hc₁_hit⟩ = t + τ by dsimp [τ]; ring, sub_add_cancel]
  rw [hshift_eq]
  exact (BoundedContinuousFunction.dist_coe_le_dist (x := t - τ₀)).trans hdist_i

private noncomputable def paramsVec (P : CompetitivePatchParams) (t : ℝ) : Fin 14 → ℝ :=
  ![P.r₁ t, P.r₂ t, P.s₁ t, P.s₂ t,
    P.a₁₁ t, P.a₁₂ t, P.a₂₁ t, P.a₂₂ t,
    P.b₁₁ t, P.b₁₂ t, P.b₂₁ t, P.b₂₂ t,
    P.D₁ t, P.D₂ t]

private theorem isAlmostPeriodic_paramsVec {P : CompetitivePatchParams} (hH1 : P.H1) :
    IsAlmostPeriodic (paramsVec P) := by
  rcases hH1 with ⟨_, hr₁, _, hr₂, _, hs₁, _, hs₂, _, ha₁₁, _, ha₁₂, _, ha₂₁, _, ha₂₂,
    _, hb₁₁, _, hb₁₂, _, hb₂₁, _, hb₂₂, _, hD₁, _, hD₂⟩
  refine isAlmostPeriodic_pi fun i ↦ ?_
  fin_cases i <;> simpa [paramsVec]

/-- Simultaneous `ε`-almost period predicate for all 14 coefficient functions of `P`. -/
@[expose] def IsCommonAlmostPeriod (P : CompetitivePatchParams) (ε τ : ℝ) : Prop :=
  ∀ t : ℝ,
    |P.r₁ (t + τ) - P.r₁ t| ≤ ε ∧ |P.r₂ (t + τ) - P.r₂ t| ≤ ε ∧
    |P.s₁ (t + τ) - P.s₁ t| ≤ ε ∧ |P.s₂ (t + τ) - P.s₂ t| ≤ ε ∧
    |P.a₁₁ (t + τ) - P.a₁₁ t| ≤ ε ∧ |P.a₁₂ (t + τ) - P.a₁₂ t| ≤ ε ∧
    |P.a₂₁ (t + τ) - P.a₂₁ t| ≤ ε ∧ |P.a₂₂ (t + τ) - P.a₂₂ t| ≤ ε ∧
    |P.b₁₁ (t + τ) - P.b₁₁ t| ≤ ε ∧ |P.b₁₂ (t + τ) - P.b₁₂ t| ≤ ε ∧
    |P.b₂₁ (t + τ) - P.b₂₁ t| ≤ ε ∧ |P.b₂₂ (t + τ) - P.b₂₂ t| ≤ ε ∧
    |P.D₁ (t + τ) - P.D₁ t| ≤ ε ∧ |P.D₂ (t + τ) - P.D₂ t| ≤ ε

/-- Definitional unfolding of `IsCommonAlmostPeriod`. -/
theorem isCommonAlmostPeriod_def (P : CompetitivePatchParams) (ε τ : ℝ) :
    IsCommonAlmostPeriod P ε τ =
      (∀ t : ℝ,
        |P.r₁ (t + τ) - P.r₁ t| ≤ ε ∧ |P.r₂ (t + τ) - P.r₂ t| ≤ ε ∧
        |P.s₁ (t + τ) - P.s₁ t| ≤ ε ∧ |P.s₂ (t + τ) - P.s₂ t| ≤ ε ∧
        |P.a₁₁ (t + τ) - P.a₁₁ t| ≤ ε ∧ |P.a₁₂ (t + τ) - P.a₁₂ t| ≤ ε ∧
        |P.a₂₁ (t + τ) - P.a₂₁ t| ≤ ε ∧ |P.a₂₂ (t + τ) - P.a₂₂ t| ≤ ε ∧
        |P.b₁₁ (t + τ) - P.b₁₁ t| ≤ ε ∧ |P.b₁₂ (t + τ) - P.b₁₂ t| ≤ ε ∧
        |P.b₂₁ (t + τ) - P.b₂₁ t| ≤ ε ∧ |P.b₂₂ (t + τ) - P.b₂₂ t| ≤ ε ∧
        |P.D₁ (t + τ) - P.D₁ t| ≤ ε ∧ |P.D₂ (t + τ) - P.D₂ t| ≤ ε) :=
  rfl

private theorem isCommonAlmostPeriod_of_mem {P : CompetitivePatchParams} {ε τ : ℝ} (hε : 0 ≤ ε)
    (hτ : τ ∈ almostPeriods (paramsVec P) ε) : IsCommonAlmostPeriod P ε τ := by
  intro t
  have hpi := (dist_pi_le_iff hε).mp (hτ t)
  exact ⟨by simpa [paramsVec, Real.dist_eq] using hpi 0,
    by simpa [paramsVec, Real.dist_eq] using hpi 1,
    by simpa [paramsVec, Real.dist_eq] using hpi 2,
    by simpa [paramsVec, Real.dist_eq] using hpi 3,
    by simpa [paramsVec, Real.dist_eq] using hpi 4,
    by simpa [paramsVec, Real.dist_eq] using hpi 5,
    by simpa [paramsVec, Real.dist_eq] using hpi 6,
    by simpa [paramsVec, Real.dist_eq] using hpi 7,
    by simpa [paramsVec, Real.dist_eq] using hpi 8,
    by simpa [paramsVec, Real.dist_eq] using hpi 9,
    by simpa [paramsVec, Real.dist_eq] using hpi 10,
    by simpa [paramsVec, Real.dist_eq] using hpi 11,
    by simpa [paramsVec, Real.dist_eq] using hpi 12,
    by simpa [paramsVec, Real.dist_eq] using hpi 13⟩

/-- The negation of a common almost period is a common almost period with the same tolerance. -/
theorem isCommonAlmostPeriod_neg {P : CompetitivePatchParams} {ε τ : ℝ}
    (hτ : IsCommonAlmostPeriod P ε τ) :
    IsCommonAlmostPeriod P ε (-τ) := by
  intro t
  have a₁ := hτ (t - τ)
  have hneg : ∀ f : ℝ → ℝ, |f (t - τ + τ) - f (t - τ)| ≤ ε → |f (t + -τ) - f t| ≤ ε := by
    intro f hf
    have h1 : t - τ + τ = t := by ring
    have h2 : t + -τ = t - τ := by ring
    rwa [h1, abs_sub_comm, ← h2] at hf
  exact ⟨hneg P.r₁ a₁.1, hneg P.r₂ a₁.2.1,
    hneg P.s₁ a₁.2.2.1, hneg P.s₂ a₁.2.2.2.1,
    hneg P.a₁₁ a₁.2.2.2.2.1, hneg P.a₁₂ a₁.2.2.2.2.2.1,
    hneg P.a₂₁ a₁.2.2.2.2.2.2.1, hneg P.a₂₂ a₁.2.2.2.2.2.2.2.1,
    hneg P.b₁₁ a₁.2.2.2.2.2.2.2.2.1, hneg P.b₁₂ a₁.2.2.2.2.2.2.2.2.2.1,
    hneg P.b₂₁ a₁.2.2.2.2.2.2.2.2.2.2.1, hneg P.b₂₂ a₁.2.2.2.2.2.2.2.2.2.2.2.1,
    hneg P.D₁ a₁.2.2.2.2.2.2.2.2.2.2.2.2.1, hneg P.D₂ a₁.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- The difference of two common almost periods is a common almost period for the sum of their
tolerances. -/
theorem isCommonAlmostPeriod_sub {P : CompetitivePatchParams} {ε₁ ε₂ τ₁ τ₂ : ℝ}
    (h₁ : IsCommonAlmostPeriod P ε₁ τ₁) (h₂ : IsCommonAlmostPeriod P ε₂ τ₂) :
    IsCommonAlmostPeriod P (ε₁ + ε₂) (τ₁ - τ₂) := by
  intro t
  have a₁ := h₁ (t - τ₂)
  have a₂ := h₂ (t - τ₂)
  have htri : ∀ f : ℝ → ℝ, |f (t - τ₂ + τ₁) - f (t - τ₂)| ≤ ε₁ →
      |f (t - τ₂ + τ₂) - f (t - τ₂)| ≤ ε₂ → |f (t + (τ₁ - τ₂)) - f t| ≤ ε₁ + ε₂ := by
    intro f hf₁ hf₂
    have heq1 : t + (τ₁ - τ₂) = t - τ₂ + τ₁ := by ring
    have heq2 : t = t - τ₂ + τ₂ := by ring
    rw [heq1]; nth_rw 2 [heq2]
    have hsplit : f (t - τ₂ + τ₁) - f (t - τ₂ + τ₂) =
        (f (t - τ₂ + τ₁) - f (t - τ₂)) - (f (t - τ₂ + τ₂) - f (t - τ₂)) := by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (add_le_add hf₁ hf₂)
  exact ⟨htri P.r₁ a₁.1 a₂.1, htri P.r₂ a₁.2.1 a₂.2.1,
    htri P.s₁ a₁.2.2.1 a₂.2.2.1, htri P.s₂ a₁.2.2.2.1 a₂.2.2.2.1,
    htri P.a₁₁ a₁.2.2.2.2.1 a₂.2.2.2.2.1, htri P.a₁₂ a₁.2.2.2.2.2.1 a₂.2.2.2.2.2.1,
    htri P.a₂₁ a₁.2.2.2.2.2.2.1 a₂.2.2.2.2.2.2.1,
    htri P.a₂₂ a₁.2.2.2.2.2.2.2.1 a₂.2.2.2.2.2.2.2.1,
    htri P.b₁₁ a₁.2.2.2.2.2.2.2.2.1 a₂.2.2.2.2.2.2.2.2.1,
    htri P.b₁₂ a₁.2.2.2.2.2.2.2.2.2.1 a₂.2.2.2.2.2.2.2.2.2.1,
    htri P.b₂₁ a₁.2.2.2.2.2.2.2.2.2.2.1 a₂.2.2.2.2.2.2.2.2.2.2.1,
    htri P.b₂₂ a₁.2.2.2.2.2.2.2.2.2.2.2.1 a₂.2.2.2.2.2.2.2.2.2.2.2.1,
    htri P.D₁ a₁.2.2.2.2.2.2.2.2.2.2.2.2.1 a₂.2.2.2.2.2.2.2.2.2.2.2.2.1,
    htri P.D₂ a₁.2.2.2.2.2.2.2.2.2.2.2.2.2 a₂.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Under `(H_1)`, the set of simultaneous `ε`-almost periods for all 14 coefficient functions is
relatively dense in `ℝ` for every `ε > 0`. -/
theorem isRelativelyDense_isCommonAlmostPeriod {P : CompetitivePatchParams} (hH1 : P.H1)
    {ε : ℝ} (hε : 0 < ε) :
    IsRelativelyDense {τ : ℝ | IsCommonAlmostPeriod P ε τ} :=
  ((isAlmostPeriodic_paramsVec hH1).2 ε hε).mono fun _ hτ ↦
    isCommonAlmostPeriod_of_mem hε.le hτ

/-- **Common `ε`-almost periods for all 14 coefficient functions**: under `(H_1)`, for every
`ε > 0` and `M : ℝ`, there exists `τ ≥ M` such that `|f (t + τ) - f t| ≤ ε` simultaneously for
all `t : ℝ` and all 14 coefficient functions `f` of `P`. -/
theorem exists_common_almostPeriods_params {P : CompetitivePatchParams} (hH1 : P.H1)
    {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ τ ≥ M, IsCommonAlmostPeriod P ε τ := by
  obtain ⟨τ, hτ_ge, hτ_ap⟩ := (isAlmostPeriodic_paramsVec hH1).exists_mem_almostPeriods_ge hε M
  exact ⟨τ, hτ_ge, isCommonAlmostPeriod_of_mem hε.le hτ_ap⟩

private lemma bilinear_lotkaVolterra_time_pert_bound {RB ε r' a' b' D' r a b D u₀ u₁ u₂ : ℝ}
    (hRB : 0 ≤ RB) (hε : 0 ≤ ε)
    (hu₀ : |u₀| ≤ RB) (hu₁ : |u₁| ≤ RB) (hu₂ : |u₂| ≤ RB)
    (hr : |r' - r| ≤ ε) (ha : |a' - a| ≤ ε) (hb : |b' - b| ≤ ε) (hD : |D' - D| ≤ ε) :
    |(u₀ * (r' - a' * u₀ - b' * u₁) + D' * (u₂ - u₀)) -
     (u₀ * (r - a * u₀ - b * u₁) + D * (u₂ - u₀))| ≤
    (3 * RB + 2 * RB * RB) * ε := by
  rw [show (u₀ * (r' - a' * u₀ - b' * u₁) + D' * (u₂ - u₀)) -
      (u₀ * (r - a * u₀ - b * u₁) + D * (u₂ - u₀)) =
      u₀ * (r' - r) - (a' - a) * (u₀ * u₀) - (b' - b) * (u₀ * u₁) + (D' - D) * (u₂ - u₀) by ring]
  have hb1 : |u₀ * (r' - r)| ≤ RB * ε := by
    rw [abs_mul]; exact mul_le_mul hu₀ hr (abs_nonneg _) hRB
  have hb2 : |(a' - a) * (u₀ * u₀)| ≤ ε * (RB * RB) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul ha (mul_le_mul hu₀ hu₀ (abs_nonneg _) hRB) (by positivity) hε
  have hb3 : |(b' - b) * (u₀ * u₁)| ≤ ε * (RB * RB) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul hb (mul_le_mul hu₀ hu₁ (abs_nonneg _) hRB) (by positivity) hε
  have hb4 : |(D' - D) * (u₂ - u₀)| ≤ ε * (2 * RB) := by
    rw [abs_mul]; exact mul_le_mul hD ((abs_sub u₂ u₀).trans (by linarith)) (abs_nonneg _) hε
  have s1 := abs_add_le
    (u₀ * (r' - r) - (a' - a) * (u₀ * u₀) - (b' - b) * (u₀ * u₁)) ((D' - D) * (u₂ - u₀))
  have s2 := abs_sub (u₀ * (r' - r) - (a' - a) * (u₀ * u₀)) ((b' - b) * (u₀ * u₁))
  have s3 := abs_sub (u₀ * (r' - r)) ((a' - a) * (u₀ * u₀))
  linarith [show RB * ε + ε * (RB * RB) + ε * (RB * RB) + ε * (2 * RB) =
    (3 * RB + 2 * RB * RB) * ε by ring]

/-- Uniform time-shift bound on `patchField P (t + τ) z - patchField P t z` for states in the
cube `[-RB, RB]^4` under a simultaneous `ε`-almost period `τ`. -/
theorem patchField_sub_add_norm_le_of_bound {P : CompetitivePatchParams}
    {RB ε t τ : ℝ} (hRB : 0 ≤ RB) (hε : 0 ≤ ε) (hτ : IsCommonAlmostPeriod P ε τ)
    {z : State} (hz : ∀ i, |z i| ≤ RB) :
    ‖patchField P (t + τ) z - patchField P t z‖ ≤ (3 * RB + 2 * RB * RB) * ε := by
  obtain ⟨hr₁, hr₂, hs₁, hs₂, ha₁₁, ha₁₂, ha₂₁, ha₂₂, hb₁₁, hb₁₂, hb₂₁, hb₂₂, hD₁, hD₂⟩ := hτ t
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases i
  · change |patchField P (t + τ) z 0 - patchField P t z 0| ≤ _
    rw [patchField_zero, patchField_zero]
    exact bilinear_lotkaVolterra_time_pert_bound hRB hε (hz 0) (hz 1) (hz 2) hr₁ ha₁₁ ha₁₂ hD₁
  · change |patchField P (t + τ) z 1 - patchField P t z 1| ≤ _
    rw [patchField_one, patchField_one]
    convert bilinear_lotkaVolterra_time_pert_bound hRB hε (hz 1) (hz 0) (hz 3) hr₂ ha₂₂ ha₂₁ hD₂
      using 2; ring
  · change |patchField P (t + τ) z 2 - patchField P t z 2| ≤ _
    rw [patchField_two, patchField_two]
    exact bilinear_lotkaVolterra_time_pert_bound hRB hε (hz 2) (hz 3) (hz 0) hs₁ hb₁₁ hb₁₂ hD₁
  · change |patchField P (t + τ) z 3 - patchField P t z 3| ≤ _
    rw [patchField_three, patchField_three]
    convert bilinear_lotkaVolterra_time_pert_bound hRB hε (hz 3) (hz 2) (hz 1) hs₂ hb₂₂ hb₂₁ hD₂
      using 2; ring

end CommonAlmostPeriods

end Papers.arxiv_1303_4807
