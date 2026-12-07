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
public import Papers.arxiv_1303_4807.System
public import Papers.arxiv_1303_4807.Permanence
public import Papers.arxiv_1303_4807.PermanenceBox
public import Papers.arxiv_1303_4807.StabilityAttractivity
public import Papers.arxiv_1303_4807.AlmostPeriodicComparison
public import Papers.arxiv_1303_4807.AlmostPeriodicBox
public import Papers.arxiv_1303_4807.BarrierHelpers

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Repaired Main Theorems, Section 5 Example, and Joint Non-Vacuity

Establishes the complete repaired Theorem 3.1 + Theorem 4.1 (existence, uniqueness, uniform
asymptotic stability, and global attractivity of the almost periodic solution under `(H_1)`, an
invariant attracting box `B`, and `IsDiagonalDominantOn B`), proves the sharper combined version
directly from `IsPermanenceParams` and `IsDiagonalDominantOn`, formalizes the Section 5
quasiperiodic system `(5.1)` together with `(H_1)` and parameter obstructions, and provides a
concrete non-vacuity witness satisfying all repaired hypotheses jointly (including both
`IsPermanenceParams` and `IsDiagonalDominantOn`).

## Main declarations

* **Repaired Theorems 3.1 & 4.1**:
  `existsUnique_almostPeriodic_and_globallyAttractive_of_diagDominant`,
  `existsUnique_almostPeriodic_and_globallyAttractive_of_permanence_diagDominant`.
* **Section 5 Example `(5.1)`**: `example51Params`, `example51Params_H1`,
  `example51Params_not_isPermanenceParams`, `example51Params_not_isDiagonalDominantOn`,
  `example51Params_not_isPrintedConditionOn_of_small_lower`.
* **Non-vacuity witnesses**: `nonvacuityParams`, `nonvacuityBox`, `nonvacuityParams_H1`,
  `nonvacuityParams_isPermanenceParams`, `nonvacuityParams_isPositivelyInvariantOn`,
  `nonvacuityParams_isAttractingSet`, `nonvacuityParams_isDiagonalDominantOn`,
  `nonvacuityParams_const_isGlobalSolution`,
  `nonvacuity_ap_solution_existsUnique_globallyAttractive`,
  `permanenceDiagDominantParams`, `permanenceDiagDominantParams_H1`,
  `permanenceDiagDominantParams_isPermanenceParams`,
  `permanenceDiagDominantParams_isDiagonalDominantOn_permanenceBox`,
  `permanenceDiagDominantParams_const_isGlobalSolution`,
  `nonvacuity_permanence_diagDominant_witness`.

## Source correspondence

* Source file in `arXiv:1303.4807v1`:
  - Theorem 3.1 (Section 3, lines 219–228) and Theorem 4.1 (Section 4, lines 430–432):
    `existsUnique_almostPeriodic_and_globallyAttractive_of_diagDominant`,
    `existsUnique_almostPeriodic_and_globallyAttractive_of_permanence_diagDominant`.
  - Example `(5.1)` (Section 5, lines 496–525): `example51Params`, `example51Params_H1`,
    `example51Params_not_isPermanenceParams`, `example51Params_not_isDiagonalDominantOn`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full documentation of the
printed discrepancies in Lemma 2.2, Theorem 3.1, Theorem 4.1, and Example `(5.1)` (see
`Papers/arxiv_1303_4807/Counterexamples.lean` for the formal disproof theorems).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_1303_4807

/-! ### 1. Combined Repaired Theorem 3.1 and Theorem 4.1 -/

section RepairedMainTheorem

/-- **Repaired Theorems 3.1 & 4.1**: under `(H_1)`, if `B : PositiveBox` is positively invariant
and globally attracting on `posOrthant`, and `P.IsDiagonalDominantOn B` holds, then system `(1.2)`
admits a unique global almost periodic solution `zStar` remaining in `B.toSet`; furthermore `zStar`
is uniformly asymptotically stable on `B.toSet` and globally attractive for all forward solutions
starting in `posOrthant`. -/
theorem existsUnique_almostPeriodic_and_globallyAttractive_of_diagDominant
    {P : CompetitivePatchParams} (hH1 : P.H1) {B : PositiveBox}
    (hinv : P.IsPositivelyInvariantOn B.toSet)
    (hattr : P.IsAttractingSet B.toSet)
    (hdiag : P.IsDiagonalDominantOn B) :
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
        IsGlobalSolution P z₂ → (∀ t : ℝ, z₂ t ∈ B.toSet) → z₂ = zStar) ∧
      (∀ z₀ ∈ posOrthant, ∀ z : ℝ → State, z 0 = z₀ → IsSolutionOn P (Set.Ici 0) z →
        Filter.Tendsto (fun t ↦ z t - zStar t) Filter.atTop (𝓝 0)) := by
  let z₀ : State := ![B.x₁L, B.y₁L, B.x₂L, B.y₂L]
  have hz₀_box : z₀ ∈ B.toSet := B.lowerCorner_mem
  obtain ⟨zRef, ⟨hzRef_init, hzRef_sol, _⟩, _⟩ :=
    P.existsUnique_globalForwardSolution_posOrthant hH1 0 (B.toSet_subset_posOrthant hz₀_box)
  have hzRef_box : ∀ t ≥ 0, zRef t ∈ B.toSet := hinv 0 z₀ hz₀_box zRef hzRef_init hzRef_sol
  obtain ⟨α, β, hα_pos, hαβ, hV_ab⟩ := logLyapunov_bounds_on_box B
  have hβ_pos : 0 < β := hα_pos.trans_le hαβ
  have hV_bounds : ∃ a b : ℝ → ℝ, StrictMono a ∧ Continuous a ∧ a 0 = 0 ∧
      StrictMono b ∧ Continuous b ∧ b 0 = 0 ∧
      ∀ u ∈ B.toSet, ∀ v ∈ B.toSet, a ‖u - v‖ ≤ logLyapunov u v ∧ logLyapunov u v ≤ b ‖u - v‖ :=
    ⟨fun r ↦ α * r, fun r ↦ β * r, strictMono_mul_left_of_pos hα_pos,
      continuous_const.mul continuous_id, mul_zero α, strictMono_mul_left_of_pos hβ_pos,
      continuous_const.mul continuous_id, mul_zero β, hV_ab⟩
  let c : ℝ := B.minLower * diagDominantMargin P B
  have hc_pos : 0 < c := mul_pos B.minLower_pos hdiag.diagDominantMargin_pos
  have hV_dini : ∃ c₀ > 0, ∀ t₀ : ℝ, ∀ z₁ z₂ : ℝ → State,
      IsSolutionOn P (Set.Ici t₀) z₁ → IsSolutionOn P (Set.Ici t₀) z₂ →
      (∀ s ≥ t₀, z₁ s ∈ B.toSet) → (∀ s ≥ t₀, z₂ s ∈ B.toSet) →
      ∀ t > t₀, Real.upperRightDini (fun s ↦ logLyapunov (z₁ s) (z₂ s)) t ≤
        ((-c₀ * logLyapunov (z₁ t) (z₂ t) : ℝ) : EReal) :=
    ⟨c, hc_pos, fun _ _ _ hz₁ hz₂ hb₁ hb₂ _ ht ↦
      (upperRightDini_logLyapunov_le hH1 hdiag hz₁ hz₂ hb₁ hb₂ ht).2⟩
  obtain ⟨zStar, hzStar_props, _⟩ :=
    P.yoshizawa_existsUnique_almostPeriodic_on_box hH1 hinv hzRef_box hzRef_sol logLyapunov
      hV_bounds (logLyapunov_lipschitz_on_box B) hV_dini
  refine ⟨zStar, hzStar_props, ?_, ?_⟩
  · intro z₂ hz₂_sol hz₂_box
    ext t i
    have hnorm_zero : ‖z₂ t - zStar t‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hbox_norm : ∀ u ∈ B.toSet, ∀ v ∈ B.toSet, logLyapunov u v ≤ β * (2 * B.maxUpper) := by
        intro u hu v hv
        have hn : ‖u - v‖ ≤ 2 * B.maxUpper := (pi_norm_le_iff_of_nonneg
          (by have := B.maxUpper_pos; positivity)).mpr fun j ↦ by
            have hu_pos := B.toSet_subset_posOrthant hu j
            have hv_pos := B.toSet_subset_posOrthant hv j
            have hu_le := B.le_maxUpper_of_mem hu j
            have hv_le := B.le_maxUpper_of_mem hv j
            rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
            exact ⟨by linarith, by linarith⟩
        exact (hV_ab u hu v hv).2.trans (mul_le_mul_of_nonneg_left hn hβ_pos.le)
      let MV : ℝ := β * (2 * B.maxUpper) + 1
      have hMV_pos : 0 < MV := by have := B.maxUpper_pos; positivity
      have haε_pos : 0 < α * ε := mul_pos hα_pos hε
      let L : ℝ := max 0 ((Real.log (MV / (α * ε)) + 1) / c)
      have hz₂_cont : ContinuousOn z₂ (Set.Ici (t - L)) :=
        fun s hs ↦ (hz₂_sol.isSolutionOn (Set.Ici (t - L)) s hs).continuousWithinAt
      have hzStar_cont : ContinuousOn zStar (Set.Ici (t - L)) :=
        fun s hs ↦ (hzStar_props.1.isSolutionOn (Set.Ici (t - L)) s hs).continuousWithinAt
      have hV_cont : ContinuousOn (fun s ↦ logLyapunov (z₂ s) (zStar s)) (Set.Ici (t - L)) := by
        have hterm : ∀ j : Fin 4, ContinuousOn
            (fun s ↦ |Real.log (z₂ s j) - Real.log (zStar s j)|) (Set.Ici (t - L)) := fun j ↦
          ((Real.continuousOn_log.comp ((continuous_apply j).comp_continuousOn hz₂_cont)
            fun s _ ↦ (B.toSet_subset_posOrthant (hz₂_box s) j).ne').sub
           (Real.continuousOn_log.comp ((continuous_apply j).comp_continuousOn hzStar_cont)
            fun s _ ↦ (B.toSet_subset_posOrthant (hzStar_props.2.1 s) j).ne')).abs
        rw [show (fun s ↦ logLyapunov (z₂ s) (zStar s)) = fun s ↦
          (|Real.log (z₂ s 0) - Real.log (zStar s 0)| +
            |Real.log (z₂ s 1) - Real.log (zStar s 1)|) +
          (|Real.log (z₂ s 2) - Real.log (zStar s 2)| +
            |Real.log (z₂ s 3) - Real.log (zStar s 3)|) from
          funext fun s ↦ logLyapunov_def (z₂ s) (zStar s)]
        exact ((hterm 0).add (hterm 1)).add ((hterm 2).add (hterm 3))
      have hexp := exp_mul_le_of_upperRightDini_le hV_cont
        (fun s hs ↦ (upperRightDini_logLyapunov_le hH1 hdiag
          (hz₂_sol.isSolutionOn (Set.Ici (t - L)))
          (hzStar_props.1.isSolutionOn (Set.Ici (t - L)))
          (fun _ _ ↦ hz₂_box _) (fun _ _ ↦ hzStar_props.2.1 _) hs).2)
        t (by linarith [le_max_left 0 ((Real.log (MV / (α * ε)) + 1) / c)])
      have hexp_lt : Real.exp (-c * (t - (t - L))) < (α * ε) / MV := by
        have hge : (Real.log (MV / (α * ε)) + 1) / c ≤ L := le_max_right _ _
        have harg : -c * (t - (t - L)) ≤ -(Real.log (MV / (α * ε)) + 1) := by
          have : c * L ≥ Real.log (MV / (α * ε)) + 1 := (div_le_iff₀ hc_pos).mp hge |>.trans_eq
            (mul_comm L c)
          linarith
        refine (Real.exp_le_exp.mpr harg).trans_lt ?_
        rw [Real.exp_neg, Real.exp_add, Real.exp_log (div_pos hMV_pos haε_pos)]
        have hdiv : (MV / (α * ε) * Real.exp 1)⁻¹ = ((α * ε) / MV) * (Real.exp 1)⁻¹ := by
          field_simp [hMV_pos.ne', haε_pos.ne']
        rw [hdiv]
        exact mul_lt_of_lt_one_right (div_pos haε_pos hMV_pos)
          (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one))
      have hα_lt : α * ‖z₂ t - zStar t‖ < α * ε := by
        calc α * ‖z₂ t - zStar t‖
            ≤ logLyapunov (z₂ t) (zStar t) := (hV_ab _ (hz₂_box t) _ (hzStar_props.2.1 t)).1
          _ ≤ logLyapunov (z₂ (t - L)) (zStar (t - L)) * Real.exp (-c * (t - (t - L))) := hexp
          _ ≤ MV * Real.exp (-c * (t - (t - L))) := mul_le_mul_of_nonneg_right
              ((hbox_norm _ (hz₂_box _) _ (hzStar_props.2.1 _)).trans (by linarith))
              (Real.exp_pos _).le
          _ < MV * ((α * ε) / MV) := mul_lt_mul_of_pos_left hexp_lt hMV_pos
          _ = α * ε := mul_div_cancel₀ _ hMV_pos.ne'
      exact le_of_lt (lt_of_mul_lt_mul_left hα_lt hα_pos.le)
    have hi_zero : |z₂ t i - zStar t i| ≤ 0 := by
      have := norm_le_pi_norm (z₂ t - zStar t) i
      rwa [hnorm_zero, Pi.sub_apply, Real.norm_eq_abs] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hi_zero)
  · intro z₀ hz₀ z hz_init hz_sol
    exact globallyAttractive_of_attracting_box hH1 hdiag hattr hzStar_props.1 hzStar_props.2.1
      hz₀ hz_init hz_sol

/-- **Repaired Theorems 3.1 & 4.1 (permanence-derived box)**: under `(H_1)` and
`IsPermanenceParams`, repaired Lemma 2.2 yields the canonical invariant attracting `PositiveBox`
`P.permanenceBox hH1 hperm`; if the system satisfies `P.IsDiagonalDominantOn` on this canonical
permanence box, then system `(1.2)` admits a unique global almost periodic solution `zStar`
remaining in `(P.permanenceBox hH1 hperm).toSet`, which is uniformly asymptotically stable on
`(P.permanenceBox hH1 hperm).toSet` and globally attractive for all solutions starting in
`posOrthant`. -/
theorem existsUnique_almostPeriodic_and_globallyAttractive_of_permanence_diagDominant
    {P : CompetitivePatchParams} (hH1 : P.H1)
    (hperm : P.IsPermanenceParams)
    (hdiag : P.IsDiagonalDominantOn (P.permanenceBox hH1 hperm)) :
    ∃ B : PositiveBox, P.IsPositivelyInvariantOn B.toSet ∧ P.IsAttractingSet B.toSet ∧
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
          IsGlobalSolution P z₂ → (∀ t : ℝ, z₂ t ∈ B.toSet) → z₂ = zStar) ∧
        (∀ z₀ ∈ posOrthant, ∀ z : ℝ → State, z 0 = z₀ → IsSolutionOn P (Set.Ici 0) z →
          Filter.Tendsto (fun t ↦ z t - zStar t) Filter.atTop (𝓝 0)) :=
  ⟨P.permanenceBox hH1 hperm,
    P.permanenceBox_isPositivelyInvariantOn hH1 hperm,
    P.permanenceBox_isAttractingSet hH1 hperm,
    existsUnique_almostPeriodic_and_globallyAttractive_of_diagDominant hH1
      (P.permanenceBox_isPositivelyInvariantOn hH1 hperm)
      (P.permanenceBox_isAttractingSet hH1 hperm) hdiag⟩

end RepairedMainTheorem

/-! ### 2. Section 5 Quasiperiodic Example `(5.1)` -/

section Example51

private lemma isAlmostPeriodic_cos_mul {a : ℝ} (ha : 0 < a) :
    IsAlmostPeriodic (fun t : ℝ ↦ Real.cos (a * t)) := by
  have hper : Function.Periodic (fun t : ℝ ↦ Real.cos (a * t)) (2 * Real.pi / a) := fun t ↦ by
    dsimp only
    rw [show a * (t + 2 * Real.pi / a) = a * t + 2 * Real.pi by field_simp [ha.ne']]
    exact Real.cos_periodic (a * t)
  exact hper.isAlmostPeriodic (div_pos Real.two_pi_pos ha)
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))

private lemma isAlmostPeriodic_sin_mul {a : ℝ} (ha : 0 < a) :
    IsAlmostPeriodic (fun t : ℝ ↦ Real.sin (a * t)) := by
  have hper : Function.Periodic (fun t : ℝ ↦ Real.sin (a * t)) (2 * Real.pi / a) := fun t ↦ by
    dsimp only
    rw [show a * (t + 2 * Real.pi / a) = a * t + 2 * Real.pi by field_simp [ha.ne']]
    exact Real.sin_periodic (a * t)
  exact hper.isAlmostPeriodic (div_pos Real.two_pi_pos ha)
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))

private lemma isAlmostPeriodic_add_real {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsAlmostPeriodic f₁) (hf₂ : IsAlmostPeriodic f₂) :
    IsAlmostPeriodic (fun t : ℝ ↦ f₁ t + f₂ t) := by
  have hpi : IsAlmostPeriodic (fun t : ℝ ↦ ![f₁ t, f₂ t]) :=
    isAlmostPeriodic_pi (fun i ↦ by fin_cases i <;> assumption)
  refine ⟨hf₁.continuous.add hf₂.continuous, fun ε hε ↦ ?_⟩
  refine ((hpi.2 (ε / 2) (half_pos hε))).mono fun τ hτ t ↦ ?_
  have hd : ‖![f₁ (t + τ), f₂ (t + τ)] - ![f₁ t, f₂ t]‖ ≤ ε / 2 :=
    (dist_eq_norm _ _).symm.trans_le (mem_almostPeriods_iff.mp hτ t)
  have h1 : |f₁ (t + τ) - f₁ t| ≤ ε / 2 := by
    have hle := norm_le_pi_norm (![f₁ (t + τ), f₂ (t + τ)] - ![f₁ t, f₂ t]) 0
    simpa [Real.norm_eq_abs] using hle.trans hd
  have h2 : |f₂ (t + τ) - f₂ t| ≤ ε / 2 := by
    have hle := norm_le_pi_norm (![f₁ (t + τ), f₂ (t + τ)] - ![f₁ t, f₂ t]) 1
    simpa [Real.norm_eq_abs] using hle.trans hd
  rw [Real.dist_eq]
  have hid : (f₁ (t + τ) + f₂ (t + τ)) - (f₁ t + f₂ t) =
      (f₁ (t + τ) - f₁ t) + (f₂ (t + τ) - f₂ t) := by ring
  rw [hid]
  exact (abs_add_le _ _).trans (by linarith)

private lemma isAlmostPeriodic_const_add_mul {c₀ c₁ : ℝ} {f : ℝ → ℝ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (fun t : ℝ ↦ c₀ + c₁ * f t) := by
  refine ⟨continuous_const.add (continuous_const.mul hf.continuous), fun ε hε ↦ ?_⟩
  let M : ℝ := |c₁| + 1
  have hM_pos : 0 < M := by positivity
  refine (hf.2 (ε / M) (div_pos hε hM_pos)).mono fun τ hτ t ↦ ?_
  have hft : |f (t + τ) - f t| ≤ ε / M := by
    simpa [Real.dist_eq] using mem_almostPeriods_iff.mp hτ t
  rw [Real.dist_eq]
  have hid : (c₀ + c₁ * f (t + τ)) - (c₀ + c₁ * f t) = c₁ * (f (t + τ) - f t) := by ring
  rw [hid, abs_mul]
  calc |c₁| * |f (t + τ) - f t| ≤ |c₁| * (ε / M) := mul_le_mul_of_nonneg_left hft (abs_nonneg _)
    _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_right
        (by dsimp [M]; linarith) (div_nonneg hε.le hM_pos.le)
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

private lemma nonneg_affine_sin_sum {c₀ c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hle : 2 * c₁ ≤ c₀) (t : ℝ) :
    0 ≤ c₀ + c₁ * (Real.sin (Real.sqrt 2 * t) + Real.sin t) := by
  have hge : -2 ≤ Real.sin (Real.sqrt 2 * t) + Real.sin t := by
    linarith [Real.neg_one_le_sin (Real.sqrt 2 * t), Real.neg_one_le_sin t]
  nlinarith

private lemma nonneg_affine_cos_sum {c₀ c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hle : 2 * c₁ ≤ c₀) (t : ℝ) :
    0 ≤ c₀ + c₁ * (Real.cos (Real.sqrt 2 * t) + Real.cos t) := by
  have hge : -2 ≤ Real.cos (Real.sqrt 2 * t) + Real.cos t := by
    linarith [Real.neg_one_le_cos (Real.sqrt 2 * t), Real.neg_one_le_cos t]
  nlinarith

/-- Explicit parameter family for Example `(5.1)` of Section 5 (using the symmetric interpatch
diffusion terms `D₁(t)(x₂ - x₁)` and `D₁(t)(x₁ - x₂)` of system `(1.2)`). -/
@[expose] noncomputable def example51Params : CompetitivePatchParams where
  r₁ := fun t ↦ 5 + (1 / 2 : ℝ) * (Real.sin (Real.sqrt 2 * t) + Real.sin t)
  r₂ := fun t ↦ 5 + (2 / 5 : ℝ) * (Real.sin (Real.sqrt 2 * t) + Real.sin t)
  s₁ := fun t ↦ 4 + (1 / 2 : ℝ) * (Real.cos (Real.sqrt 2 * t) + Real.cos t)
  s₂ := fun t ↦ 4 + (3 / 10 : ℝ) * (Real.cos (Real.sqrt 2 * t) + Real.cos t)
  a₁₁ := fun t ↦ (5 / 2 : ℝ) + (1 / 2 : ℝ) * (Real.cos (Real.sqrt 2 * t) + Real.cos t)
  a₁₂ := fun t ↦ (11 / 5 : ℝ) + (3 / 10 : ℝ) * (Real.sin (Real.sqrt 2 * t) + Real.sin t)
  a₂₁ := fun t ↦ (9 / 4 : ℝ) + (3 / 5 : ℝ) * (Real.cos (Real.sqrt 2 * t) + Real.cos t)
  a₂₂ := fun t ↦ (12 / 5 : ℝ) + (2 / 5 : ℝ) * (Real.sin (Real.sqrt 2 * t) + Real.sin t)
  b₁₁ := fun t ↦ (12 / 5 : ℝ) + (7 / 10 : ℝ) * (Real.sin (Real.sqrt 2 * t) + Real.sin t)
  b₁₂ := fun t ↦ (23 / 10 : ℝ) + (1 / 2 : ℝ) * (Real.cos (Real.sqrt 2 * t) + Real.cos t)
  b₂₁ := fun t ↦ (23 / 10 : ℝ) + (1 / 2 : ℝ) * (Real.sin (Real.sqrt 2 * t) + Real.sin t)
  b₂₂ := fun t ↦ (5 / 2 : ℝ) + (3 / 10 : ℝ) * (Real.cos (Real.sqrt 2 * t) + Real.cos t)
  D₁ := fun t ↦ 1 + (1 / 10 : ℝ) * (Real.cos (Real.sqrt 2 * t) + Real.cos t)
  D₂ := fun t ↦ 1 + (1 / 5 : ℝ) * (Real.sin (Real.sqrt 2 * t) + Real.sin t)

/-- Example `(5.1)` satisfies standing assumption `(H_1)`. -/
theorem example51Params_H1 : example51Params.H1 := by
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsin : IsAlmostPeriodic (fun t : ℝ ↦ Real.sin (Real.sqrt 2 * t) + Real.sin t) :=
    isAlmostPeriodic_add_real (isAlmostPeriodic_sin_mul hsqrt2)
      (by simpa only [one_mul] using isAlmostPeriodic_sin_mul one_pos)
  have hcos : IsAlmostPeriodic (fun t : ℝ ↦ Real.cos (Real.sqrt 2 * t) + Real.cos t) :=
    isAlmostPeriodic_add_real (isAlmostPeriodic_cos_mul hsqrt2)
      (by simpa only [one_mul] using isAlmostPeriodic_cos_mul one_pos)
  refine ⟨fun t ↦ nonneg_affine_sin_sum (c₀ := 5) (c₁ := 1 / 2) (by norm_num) (by norm_num) t,
    isAlmostPeriodic_const_add_mul hsin,
    fun t ↦ nonneg_affine_sin_sum (c₀ := 5) (c₁ := 2 / 5) (by norm_num) (by norm_num) t,
    isAlmostPeriodic_const_add_mul hsin,
    fun t ↦ nonneg_affine_cos_sum (c₀ := 4) (c₁ := 1 / 2) (by norm_num) (by norm_num) t,
    isAlmostPeriodic_const_add_mul hcos,
    fun t ↦ nonneg_affine_cos_sum (c₀ := 4) (c₁ := 3 / 10) (by norm_num) (by norm_num) t,
    isAlmostPeriodic_const_add_mul hcos,
    fun t ↦ nonneg_affine_cos_sum (c₀ := 5 / 2) (c₁ := 1 / 2) (by norm_num) (by norm_num) t,
    isAlmostPeriodic_const_add_mul hcos,
    fun t ↦ nonneg_affine_sin_sum (c₀ := 11 / 5) (c₁ := 3 / 10) (by norm_num) (by norm_num) t,
    isAlmostPeriodic_const_add_mul hsin,
    fun t ↦ nonneg_affine_cos_sum (c₀ := 9 / 4) (c₁ := 3 / 5) (by norm_num) (by norm_num) t,
    isAlmostPeriodic_const_add_mul hcos,
    fun t ↦ nonneg_affine_sin_sum (c₀ := 12 / 5) (c₁ := 2 / 5) (by norm_num) (by norm_num) t,
    isAlmostPeriodic_const_add_mul hsin,
    fun t ↦ nonneg_affine_sin_sum (c₀ := 12 / 5) (c₁ := 7 / 10) (by norm_num) (by norm_num) t,
    isAlmostPeriodic_const_add_mul hsin,
    fun t ↦ nonneg_affine_cos_sum (c₀ := 23 / 10) (c₁ := 1 / 2) (by norm_num) (by norm_num) t,
    isAlmostPeriodic_const_add_mul hcos,
    fun t ↦ nonneg_affine_sin_sum (c₀ := 23 / 10) (c₁ := 1 / 2) (by norm_num) (by norm_num) t,
    isAlmostPeriodic_const_add_mul hsin,
    fun t ↦ nonneg_affine_cos_sum (c₀ := 5 / 2) (c₁ := 3 / 10) (by norm_num) (by norm_num) t,
    isAlmostPeriodic_const_add_mul hcos,
    fun t ↦ nonneg_affine_cos_sum (c₀ := 1) (c₁ := 1 / 10) (by norm_num) (by norm_num) t,
    isAlmostPeriodic_const_add_mul hcos,
    fun t ↦ nonneg_affine_sin_sum (c₀ := 1) (c₁ := 1 / 5) (by norm_num) (by norm_num) t,
    isAlmostPeriodic_const_add_mul hsin⟩

/-- Example `(5.1)` does **not** satisfy the repaired permanence condition `IsPermanenceParams`:
at `t = 0` vs `t = π`, `D₁^M + b₁₂^M (s₂^M / b₂₂^L) > 7 > 4 ≥ s₁^L`. -/
theorem example51Params_not_isPermanenceParams :
    ¬ example51Params.IsPermanenceParams := by
  rw [CompetitivePatchParams.IsPermanenceParams_iff]
  intro ⟨_, _, _, hb₂₂_pos, _, hp2, _, _⟩
  have hH1 := example51Params_H1
  rcases hH1 with ⟨_, _, _, _, _, hs₁_ap, _, hs₂_ap,
    _, _, _, _, _, _, _, _, _, _, _, hb₁₂_ap, _, _, _, hb₂₂_ap, _, hD₁_ap, _, _⟩
  have hcos_pi : Real.cos (Real.sqrt 2 * Real.pi) + Real.cos Real.pi ≤ 0 := by
    rw [Real.cos_pi]; linarith [Real.cos_le_one (Real.sqrt 2 * Real.pi)]
  have hs₁_le : infNonneg example51Params.s₁ ≤ 4 := by
    refine (infNonneg_le_of_isAlmostPeriodic hs₁_ap Real.pi_pos.le).trans ?_
    change 4 + (1 / 2 : ℝ) * (Real.cos (Real.sqrt 2 * Real.pi) + Real.cos Real.pi) ≤ 4
    linarith
  have hb₂₂_le : infNonneg example51Params.b₂₂ ≤ (5 / 2 : ℝ) := by
    refine (infNonneg_le_of_isAlmostPeriodic hb₂₂_ap Real.pi_pos.le).trans ?_
    change (5 / 2 : ℝ) +
      (3 / 10 : ℝ) * (Real.cos (Real.sqrt 2 * Real.pi) + Real.cos Real.pi) ≤ 5 / 2
    linarith
  have hD₁_ge : (6 / 5 : ℝ) ≤ supNonneg example51Params.D₁ := by
    refine le_trans ?_ (le_supNonneg_of_isAlmostPeriodic hD₁_ap le_rfl)
    change (6 / 5 : ℝ) ≤ 1 + (1 / 10 : ℝ) * (Real.cos (Real.sqrt 2 * 0) + Real.cos 0)
    norm_num [Real.cos_zero]
  have hb₁₂_ge : (33 / 10 : ℝ) ≤ supNonneg example51Params.b₁₂ := by
    refine le_trans ?_ (le_supNonneg_of_isAlmostPeriodic hb₁₂_ap le_rfl)
    change (33 / 10 : ℝ) ≤
      (23 / 10 : ℝ) + (1 / 2 : ℝ) * (Real.cos (Real.sqrt 2 * 0) + Real.cos 0)
    norm_num [Real.cos_zero]
  have hs₂_ge : (23 / 5 : ℝ) ≤ supNonneg example51Params.s₂ := by
    refine le_trans ?_ (le_supNonneg_of_isAlmostPeriodic hs₂_ap le_rfl)
    change (23 / 5 : ℝ) ≤ 4 + (3 / 10 : ℝ) * (Real.cos (Real.sqrt 2 * 0) + Real.cos 0)
    norm_num [Real.cos_zero]
  have hratio : (23 / 5 : ℝ) / (5 / 2 : ℝ) ≤
      supNonneg example51Params.s₂ / infNonneg example51Params.b₂₂ :=
    div_le_div₀ (by linarith) hs₂_ge hb₂₂_pos hb₂₂_le
  have hmax := hratio.trans
    (le_max_right (supNonneg example51Params.r₂ / infNonneg example51Params.a₂₂) _)
  nlinarith

/-- Example `(5.1)` fails the repaired diagonal-dominance condition `IsDiagonalDominantOn B` on
every `PositiveBox B`, since `a₁₁^L ≤ 2.5 < 3.45 ≤ a₂₁^M`. -/
theorem example51Params_not_isDiagonalDominantOn (B : PositiveBox) :
    ¬ example51Params.IsDiagonalDominantOn B := by
  rw [CompetitivePatchParams.IsDiagonalDominantOn_iff]
  intro ⟨hdiag1, _, _, _⟩
  have hH1 := example51Params_H1
  rcases hH1 with ⟨_, _, _, _, _, _, _, _,
    _, ha₁₁_ap, _, _, _, ha₂₁_ap, _, _, _, _, _, _, _, _, _, _, hD₁_nn, hD₁_ap, _, _⟩
  have ha₁₁_le : infNonneg example51Params.a₁₁ ≤ (5 / 2 : ℝ) := by
    refine (infNonneg_le_of_isAlmostPeriodic ha₁₁_ap Real.pi_pos.le).trans ?_
    change (5 / 2 : ℝ) + (1 / 2 : ℝ) * (Real.cos (Real.sqrt 2 * Real.pi) + Real.cos Real.pi) ≤ 5 / 2
    rw [Real.cos_pi]; linarith [Real.cos_le_one (Real.sqrt 2 * Real.pi)]
  have ha₂₁_ge : (69 / 20 : ℝ) ≤ supNonneg example51Params.a₂₁ := by
    refine le_trans ?_ (le_supNonneg_of_isAlmostPeriodic ha₂₁_ap le_rfl)
    change (69 / 20 : ℝ) ≤ (9 / 4 : ℝ) + (3 / 5 : ℝ) * (Real.cos (Real.sqrt 2 * 0) + Real.cos 0)
    norm_num [Real.cos_zero]
  have hD₁_nn_sup : 0 ≤ supNonneg example51Params.D₁ / B.x₂L :=
    div_nonneg (supNonneg_nonneg_of_isAlmostPeriodic hD₁_ap (fun t _ ↦ hD₁_nn t)) B.x₂L_pos.le
  linarith

/-- For any positively invariant box `B` with small lower bound `B.x₂L ≤ 1 / 4`, even the
printed condition `IsPrintedConditionOn B` fails for `example51Params`, since
`a₁₁^L + a₂₁^L ≤ 5/2 + 9/4 = 19/4 < 24/5 ≤ D₁^M / x₂^L`. -/
theorem example51Params_not_isPrintedConditionOn_of_small_lower {B : PositiveBox}
    (hx₂ : B.x₂L ≤ (1 / 4 : ℝ)) :
    ¬ example51Params.IsPrintedConditionOn B := by
  rw [CompetitivePatchParams.IsPrintedConditionOn_iff]
  intro ⟨hp1, _, _, _⟩
  have hH1 := example51Params_H1
  rcases hH1 with ⟨_, _, _, _, _, _, _, _,
    _, ha₁₁_ap, _, _, _, ha₂₁_ap, _, _, _, _, _, _, _, _, _, _, hD₁_nn, hD₁_ap, _, _⟩
  have ha₁₁_le : infNonneg example51Params.a₁₁ ≤ (5 / 2 : ℝ) := by
    refine (infNonneg_le_of_isAlmostPeriodic ha₁₁_ap Real.pi_pos.le).trans ?_
    change (5 / 2 : ℝ) + (1 / 2 : ℝ) * (Real.cos (Real.sqrt 2 * Real.pi) + Real.cos Real.pi) ≤ 5 / 2
    rw [Real.cos_pi]; linarith [Real.cos_le_one (Real.sqrt 2 * Real.pi)]
  have ha₂₁_le : infNonneg example51Params.a₂₁ ≤ (9 / 4 : ℝ) := by
    refine (infNonneg_le_of_isAlmostPeriodic ha₂₁_ap Real.pi_pos.le).trans ?_
    change (9 / 4 : ℝ) + (3 / 5 : ℝ) * (Real.cos (Real.sqrt 2 * Real.pi) + Real.cos Real.pi) ≤ 9 / 4
    rw [Real.cos_pi]; linarith [Real.cos_le_one (Real.sqrt 2 * Real.pi)]
  have hD₁_ge : (6 / 5 : ℝ) ≤ supNonneg example51Params.D₁ := by
    refine le_trans ?_ (le_supNonneg_of_isAlmostPeriodic hD₁_ap le_rfl)
    change (6 / 5 : ℝ) ≤ 1 + (1 / 10 : ℝ) * (Real.cos (Real.sqrt 2 * 0) + Real.cos 0)
    norm_num [Real.cos_zero]
  have hdiv : (24 / 5 : ℝ) ≤ supNonneg example51Params.D₁ / B.x₂L := by
    rw [le_div_iff₀ B.x₂L_pos]
    linarith
  linarith

end Example51

/-! ### 4. Concrete Non-Vacuity Witness Satisfying All Repaired Hypotheses Jointly -/

section NonVacuity

private lemma nonneg_infNonneg_const (c : ℝ) : infNonneg (fun _ : ℝ ↦ c) = c := by
  have himg : (fun _ : ℝ ↦ c) '' Set.Ici 0 = {c} := Set.Nonempty.image_const ⟨0, le_rfl⟩ _
  rw [infNonneg_def, himg, csInf_singleton]

private lemma nonneg_supNonneg_const (c : ℝ) : supNonneg (fun _ : ℝ ↦ c) = c := by
  have himg : (fun _ : ℝ ↦ c) '' Set.Ici 0 = {c} := Set.Nonempty.image_const ⟨0, le_rfl⟩ _
  rw [supNonneg_def, himg, csSup_singleton]

private lemma const_params_H1 (r₁ r₂ s₁ s₂ a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ D₁ D₂ : ℝ)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hb₁₁ : 0 ≤ b₁₁) (hb₁₂ : 0 ≤ b₁₂) (hb₂₁ : 0 ≤ b₂₁) (hb₂₂ : 0 ≤ b₂₂)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    CompetitivePatchParams.H1
      ⟨fun _ ↦ r₁, fun _ ↦ r₂, fun _ ↦ s₁, fun _ ↦ s₂,
       fun _ ↦ a₁₁, fun _ ↦ a₁₂, fun _ ↦ a₂₁, fun _ ↦ a₂₂,
       fun _ ↦ b₁₁, fun _ ↦ b₁₂, fun _ ↦ b₂₁, fun _ ↦ b₂₂,
       fun _ ↦ D₁, fun _ ↦ D₂⟩ :=
  ⟨fun _ ↦ hr₁, isAlmostPeriodic_const r₁, fun _ ↦ hr₂, isAlmostPeriodic_const r₂,
   fun _ ↦ hs₁, isAlmostPeriodic_const s₁, fun _ ↦ hs₂, isAlmostPeriodic_const s₂,
   fun _ ↦ ha₁₁, isAlmostPeriodic_const a₁₁, fun _ ↦ ha₁₂, isAlmostPeriodic_const a₁₂,
   fun _ ↦ ha₂₁, isAlmostPeriodic_const a₂₁, fun _ ↦ ha₂₂, isAlmostPeriodic_const a₂₂,
   fun _ ↦ hb₁₁, isAlmostPeriodic_const b₁₁, fun _ ↦ hb₁₂, isAlmostPeriodic_const b₁₂,
   fun _ ↦ hb₂₁, isAlmostPeriodic_const b₂₁, fun _ ↦ hb₂₂, isAlmostPeriodic_const b₂₂,
   fun _ ↦ hD₁, isAlmostPeriodic_const D₁, fun _ ↦ hD₂, isAlmostPeriodic_const D₂⟩

/-- Concrete symmetric diagonally dominant parameter family (`r = 10`, intraspecific `4`,
interspecific `1`, diffusion `1/4`). -/
@[expose] noncomputable def nonvacuityParams : CompetitivePatchParams where
  r₁ := fun _ ↦ 10
  r₂ := fun _ ↦ 10
  s₁ := fun _ ↦ 10
  s₂ := fun _ ↦ 10
  a₁₁ := fun _ ↦ 4
  a₁₂ := fun _ ↦ 1
  a₂₁ := fun _ ↦ 1
  a₂₂ := fun _ ↦ 4
  b₁₁ := fun _ ↦ 4
  b₁₂ := fun _ ↦ 1
  b₂₁ := fun _ ↦ 1
  b₂₂ := fun _ ↦ 4
  D₁ := fun _ ↦ 1 / 4
  D₂ := fun _ ↦ 1 / 4

/-- Explicit compact positive coordinate box `[1, 3]^4` for `nonvacuityParams`. -/
@[expose] def nonvacuityBox : PositiveBox where
  x₁L := 1
  x₁M := 3
  y₁L := 1
  y₁M := 3
  x₂L := 1
  x₂M := 3
  y₂L := 1
  y₂M := 3
  x₁L_pos := zero_lt_one
  x₁L_le := by norm_num
  y₁L_pos := zero_lt_one
  y₁L_le := by norm_num
  x₂L_pos := zero_lt_one
  x₂L_le := by norm_num
  y₂L_pos := zero_lt_one
  y₂L_le := by norm_num

/-- `nonvacuityParams` satisfies `(H_1)`. -/
theorem nonvacuityParams_H1 : nonvacuityParams.H1 :=
  const_params_H1 10 10 10 10 4 1 1 4 4 1 1 4 (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `nonvacuityParams` satisfies the repaired permanence parameter condition
`IsPermanenceParams`. -/
theorem nonvacuityParams_isPermanenceParams : nonvacuityParams.IsPermanenceParams := by
  rw [CompetitivePatchParams.IsPermanenceParams_iff]
  dsimp [nonvacuityParams]
  simp only [nonneg_infNonneg_const, nonneg_supNonneg_const]
  norm_num

/-- `nonvacuityParams` satisfies the sharp diagonal-dominance condition on `nonvacuityBox`. -/
theorem nonvacuityParams_isDiagonalDominantOn :
    nonvacuityParams.IsDiagonalDominantOn nonvacuityBox := by
  rw [CompetitivePatchParams.IsDiagonalDominantOn_iff]
  dsimp [nonvacuityParams, nonvacuityBox]
  simp only [nonneg_infNonneg_const, nonneg_supNonneg_const]
  norm_num

private lemma nonvacuity_sum_upper_bound {t₀ : ℝ} {z : ℝ → State}
    (hz_sol : IsSolutionOn nonvacuityParams (Set.Ici t₀) z)
    (hz_nn : ∀ t ≥ t₀, z t ∈ nonnegOrthant) :
    ∃ T₁ ≥ t₀, ∀ t ≥ T₁, z t 0 + z t 2 ≤ 6 ∧ z t 1 + z t 3 ≤ 6 := by
  let Sx : ℝ → ℝ := fun t ↦ z t 0 + z t 2
  let Sy : ℝ → ℝ := fun t ↦ z t 1 + z t 3
  let Tx : ℝ := t₀ + max (Sx t₀ - 6) 0 / 12 + 1
  let Ty : ℝ := t₀ + max (Sy t₀ - 6) 0 / 12 + 1
  let T₁ : ℝ := max Tx Ty
  have hT₁_ge : t₀ ≤ T₁ := by
    have hnn : 0 ≤ max (Sx t₀ - 6) 0 / 12 := by positivity
    have htx : t₀ ≤ Tx := by dsimp [Tx]; linarith
    exact htx.trans (le_max_left _ _)
  refine ⟨T₁, hT₁_ge, fun t ht ↦ ?_⟩
  have hSx_cont : ContinuousOn Sx (Set.Icc t₀ t) :=
    (sol_coord_cont_Icc hz_sol le_rfl 0).add (sol_coord_cont_Icc hz_sol le_rfl 2)
  have hSy_cont : ContinuousOn Sy (Set.Icc t₀ t) :=
    (sol_coord_cont_Icc hz_sol le_rfl 1).add (sol_coord_cont_Icc hz_sol le_rfl 3)
  have hSx_d : ∀ s ∈ Set.Ioo t₀ t,
      HasDerivAt Sx (patchField nonvacuityParams s (z s) 0 +
        patchField nonvacuityParams s (z s) 2) s :=
    fun s hs ↦ (sol_coord_hasDerivAt hz_sol hs.1 0).add (sol_coord_hasDerivAt hz_sol hs.1 2)
  have hSy_d : ∀ s ∈ Set.Ioo t₀ t,
      HasDerivAt Sy (patchField nonvacuityParams s (z s) 1 +
        patchField nonvacuityParams s (z s) 3) s :=
    fun s hs ↦ (sol_coord_hasDerivAt hz_sol hs.1 1).add (sol_coord_hasDerivAt hz_sol hs.1 3)
  have hSx_dec : ∀ s ∈ Set.Ioo t₀ t, 6 ≤ Sx s →
      patchField nonvacuityParams s (z s) 0 + patchField nonvacuityParams s (z s) 2 ≤ -12 := by
    intro s hs hge
    have hnn := hz_nn s hs.1.le
    have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3
    simp only [patchField_zero, patchField_two, nonvacuityParams]
    have hsq : (z s 0 + z s 2) ^ 2 ≤ 2 * (z s 0 ^ 2 + z s 2 ^ 2) := by
      nlinarith [sq_nonneg (z s 0 - z s 2)]
    dsimp [Sx] at hge
    nlinarith [mul_nonneg h0 h1, mul_nonneg h2 h3]
  have hSy_dec : ∀ s ∈ Set.Ioo t₀ t, 6 ≤ Sy s →
      patchField nonvacuityParams s (z s) 1 + patchField nonvacuityParams s (z s) 3 ≤ -12 := by
    intro s hs hge
    have hnn := hz_nn s hs.1.le
    have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3
    simp only [patchField_one, patchField_three, nonvacuityParams]
    have hsq : (z s 1 + z s 3) ^ 2 ≤ 2 * (z s 1 ^ 2 + z s 3 ^ 2) := by
      nlinarith [sq_nonneg (z s 1 - z s 3)]
    dsimp [Sy] at hge
    nlinarith [mul_nonneg h0 h1, mul_nonneg h2 h3]
  have hx_le := upper_coord_entry_Icc (by norm_num : (0 : ℝ) < 12) hSx_cont hSx_d hSx_dec
    ((le_max_left Tx Ty).trans ht)
  have hy_le := upper_coord_entry_Icc (by norm_num : (0 : ℝ) < 12) hSy_cont hSy_d hSy_dec
    ((le_max_right Tx Ty).trans ht)
  exact ⟨hx_le, hy_le⟩

private lemma nonvacuity_coord_upper_dec (i : Fin 4) {z : State} (hz : z ∈ nonnegOrthant)
    (hsumx : z 0 + z 2 ≤ 6) (hsumy : z 1 + z 3 ≤ 6) (hzi : 3 ≤ z i) (t : ℝ) :
    patchField nonvacuityParams t z i ≤ -(21 / 4 : ℝ) := by
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 from by fin_cases i <;> simp) with
    rfl | rfl | rfl | rfl
  · rw [patchField_zero]; simp only [nonvacuityParams]; nlinarith [mul_nonneg h0 h1]
  · rw [patchField_one]; simp only [nonvacuityParams]; nlinarith [mul_nonneg h1 h0]
  · rw [patchField_two]; simp only [nonvacuityParams]; nlinarith [mul_nonneg h2 h3]
  · rw [patchField_three]; simp only [nonvacuityParams]; nlinarith [mul_nonneg h3 h2]

private lemma nonvacuity_coord_lower_inc (i : Fin 4) {z : State} (hz : z ∈ nonnegOrthant)
    (hle : ∀ j : Fin 4, z j ≤ 3) (t : ℝ) :
    z i * ((27 / 4 : ℝ) - 4 * z i) ≤ patchField nonvacuityParams t z i := by
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
  have hb0 := hle 0; have hb1 := hle 1; have hb2 := hle 2; have hb3 := hle 3
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 from by fin_cases i <;> simp) with
    rfl | rfl | rfl | rfl
  · rw [patchField_zero]; simp only [nonvacuityParams]; nlinarith
  · rw [patchField_one]; simp only [nonvacuityParams]; nlinarith
  · rw [patchField_two]; simp only [nonvacuityParams]; nlinarith
  · rw [patchField_three]; simp only [nonvacuityParams]; nlinarith

/-- `nonvacuityBox.toSet = [1, 3]^4` is positively invariant under `nonvacuityParams`. -/
theorem nonvacuityParams_isPositivelyInvariantOn :
    nonvacuityParams.IsPositivelyInvariantOn nonvacuityBox.toSet := by
  intro t₀ z₀ hz₀ z hz_init hz_sol T hT
  have hz_nn := nonvacuityParams.nonnegOrthant_invariant nonvacuityParams_H1
    (hz_init ▸ posOrthant_subset_nonnegOrthant (nonvacuityBox.toSet_subset_posOrthant hz₀)) hz_sol
  rw [PositiveBox.mem_toSet_iff] at hz₀ ⊢
  dsimp [nonvacuityBox] at hz₀ ⊢
  have hinit_i : ∀ i : Fin 4, 1 ≤ z t₀ i ∧ z t₀ i ≤ 3 := fun i ↦ by
    rw [hz_init]; rcases hz₀ with ⟨h0, h1, h2, h3⟩; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hsum_le : ∀ t ∈ Set.Icc t₀ T, z t 0 + z t 2 ≤ 6 ∧ z t 1 + z t 3 ≤ 6 := fun t ht ↦ by
    have hSx_le := upper_coord_invariant_Icc
      (u := fun s ↦ z s 0 + z s 2) (u' := fun s ↦
        patchField nonvacuityParams s (z s) 0 + patchField nonvacuityParams s (z s) 2)
      (M := 6) (by norm_num : (0 : ℝ) < 12)
      ((sol_coord_cont_Icc hz_sol le_rfl 0).add (sol_coord_cont_Icc hz_sol le_rfl 2))
      (fun s hs ↦ (sol_coord_hasDerivAt hz_sol hs.1 0).add (sol_coord_hasDerivAt hz_sol hs.1 2))
      (fun s hs hge ↦ by
        have hnn := hz_nn s hs.1.le
        simp only [patchField_zero, patchField_two, nonvacuityParams]
        have hsq : (z s 0 + z s 2) ^ 2 ≤ 2 * (z s 0 ^ 2 + z s 2 ^ 2) := by
          nlinarith [sq_nonneg (z s 0 - z s 2)]
        nlinarith [hnn 0, hnn 1, hnn 2, hnn 3, mul_nonneg (hnn 0) (hnn 1),
          mul_nonneg (hnn 2) (hnn 3)])
      (by linarith [(hinit_i 0).2, (hinit_i 2).2]) ht
    have hSy_le := upper_coord_invariant_Icc
      (u := fun s ↦ z s 1 + z s 3) (u' := fun s ↦
        patchField nonvacuityParams s (z s) 1 + patchField nonvacuityParams s (z s) 3)
      (M := 6) (by norm_num : (0 : ℝ) < 12)
      ((sol_coord_cont_Icc hz_sol le_rfl 1).add (sol_coord_cont_Icc hz_sol le_rfl 3))
      (fun s hs ↦ (sol_coord_hasDerivAt hz_sol hs.1 1).add (sol_coord_hasDerivAt hz_sol hs.1 3))
      (fun s hs hge ↦ by
        have hnn := hz_nn s hs.1.le
        simp only [patchField_one, patchField_three, nonvacuityParams]
        have hsq : (z s 1 + z s 3) ^ 2 ≤ 2 * (z s 1 ^ 2 + z s 3 ^ 2) := by
          nlinarith [sq_nonneg (z s 1 - z s 3)]
        nlinarith [hnn 0, hnn 1, hnn 2, hnn 3, mul_nonneg (hnn 0) (hnn 1),
          mul_nonneg (hnn 2) (hnn 3)])
      (by linarith [(hinit_i 1).2, (hinit_i 3).2]) ht
    exact ⟨hSx_le, hSy_le⟩
  have hup_all : ∀ i : Fin 4, ∀ t ∈ Set.Icc t₀ T, z t i ≤ 3 := fun i t ht ↦
    upper_coord_invariant_Icc (by norm_num : (0 : ℝ) < 21 / 4) (sol_coord_cont_Icc hz_sol le_rfl i)
      (fun s hs ↦ sol_coord_hasDerivAt hz_sol hs.1 i)
      (fun s hs hge ↦ by
        have hs_pair := hsum_le s (Set.Ioo_subset_Icc_self hs)
        exact nonvacuity_coord_upper_dec i (hz_nn s hs.1.le) hs_pair.1 hs_pair.2 hge s)
      (hinit_i i).2 ht
  have hlow_all : ∀ i : Fin 4, 1 ≤ z T i := fun i ↦
    lower_coord_lv_invariant_Icc (by norm_num : (0 : ℝ) < 4)
      (by norm_num : (4 : ℝ) * 1 < 27 / 4)
      (fun s hs ↦ hz_nn s hs.1 i) (sol_coord_cont_Icc hz_sol le_rfl i)
      (fun s hs ↦ sol_coord_hasDerivAt hz_sol hs.1 i)
      (fun s hs ↦ nonvacuity_coord_lower_inc i (hz_nn s hs.1.le)
        (fun j ↦ hup_all j s (Set.Ioo_subset_Icc_self hs)) s)
      (hinit_i i).1 ⟨hT, le_rfl⟩
  exact ⟨⟨hlow_all 0, hup_all 0 T ⟨hT, le_rfl⟩⟩, ⟨hlow_all 1, hup_all 1 T ⟨hT, le_rfl⟩⟩,
    ⟨hlow_all 2, hup_all 2 T ⟨hT, le_rfl⟩⟩, ⟨hlow_all 3, hup_all 3 T ⟨hT, le_rfl⟩⟩⟩

/-- `nonvacuityBox.toSet = [1, 3]^4` attracts all solutions starting in `posOrthant`. -/
theorem nonvacuityParams_isAttractingSet :
    nonvacuityParams.IsAttractingSet nonvacuityBox.toSet := by
  intro z₀ hz₀ z hz_init hz_sol
  have hz_pos := nonvacuityParams.posOrthant_invariant nonvacuityParams_H1 (hz_init ▸ hz₀) hz_sol
  have hz_nn : ∀ t ≥ 0, z t ∈ nonnegOrthant :=
    fun t ht ↦ posOrthant_subset_nonnegOrthant (hz_pos t ht)
  obtain ⟨T₁, hT₁_nn, hsum_le⟩ := nonvacuity_sum_upper_bound hz_sol hz_nn
  let Tu : Fin 4 → ℝ := fun i ↦ T₁ + max (z T₁ i - 3) 0 / (21 / 4) + 1
  let T₂ : ℝ := max (max (Tu 0) (Tu 1)) (max (Tu 2) (Tu 3))
  have hTu_ge : ∀ i, T₁ ≤ Tu i := fun i ↦ by
    have : 0 ≤ max (z T₁ i - 3) 0 / (21 / 4) := by positivity
    dsimp [Tu]; linarith
  have hT₁_T₂ : T₁ ≤ T₂ := (hTu_ge 0).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hup : ∀ t ≥ T₂, ∀ i : Fin 4, z t i ≤ 3 := fun t ht i ↦ by
    have hTi_le : Tu i ≤ t := by
      have : Tu i ≤ T₂ := by
        fin_cases i
        exacts [(le_max_left _ _).trans (le_max_left _ _),
          (le_max_right _ _).trans (le_max_left _ _),
          (le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)]
      exact this.trans ht
    exact upper_coord_entry_Icc (by norm_num : (0 : ℝ) < 21 / 4)
      (sol_coord_cont_Icc hz_sol hT₁_nn i)
      (fun s hs ↦ sol_coord_hasDerivAt hz_sol (hT₁_nn.trans_lt hs.1) i)
      (fun s hs hge ↦ by
        have hs_pair := hsum_le s hs.1.le
        exact nonvacuity_coord_upper_dec i (hz_nn s (hT₁_nn.trans hs.1.le))
          hs_pair.1 hs_pair.2 hge s)
      hTi_le
  let Tl : Fin 4 → ℝ := fun i ↦ T₂ + 1 / ((11 / 4 : ℝ) * z T₂ i)
  let T₃ : ℝ := max (max (Tl 0) (Tl 1)) (max (Tl 2) (Tl 3))
  have hT₂_nn : 0 ≤ T₂ := hT₁_nn.trans hT₁_T₂
  have hTl_ge : ∀ i, T₂ ≤ Tl i := fun i ↦ by
    have := div_pos one_pos
      (mul_pos (by norm_num : (0 : ℝ) < 11 / 4) (hz_pos T₂ hT₂_nn i))
    dsimp [Tl]; linarith
  have hT₂_T₃ : T₂ ≤ T₃ := (hTl_ge 0).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨T₃, hT₂_nn.trans hT₂_T₃, fun t ht ↦ ?_⟩
  have hlow : ∀ i : Fin 4, 1 ≤ z t i := fun i ↦ by
    have hTi_le : Tl i ≤ t := by
      have : Tl i ≤ T₃ := by
        fin_cases i
        exacts [(le_max_left _ _).trans (le_max_left _ _),
          (le_max_right _ _).trans (le_max_left _ _),
          (le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)]
      exact this.trans ht
    exact lower_coord_lv_entry_Icc (γ := 27 / 4) (by norm_num : (0 : ℝ) < 4)
      zero_lt_one (by norm_num : (4 : ℝ) * 1 < 27 / 4)
      (fun s hs ↦ hz_nn s (hT₂_nn.trans hs.1) i) (sol_coord_cont_Icc hz_sol hT₂_nn i)
      (fun s hs ↦ sol_coord_hasDerivAt hz_sol (hT₂_nn.trans_lt hs.1) i)
      (fun s hs ↦ nonvacuity_coord_lower_inc i (hz_nn s (hT₂_nn.trans hs.1.le))
        (hup s hs.1.le) s)
      (hz_pos T₂ hT₂_nn i) (by dsimp [Tl] at hTi_le; norm_num at hTi_le ⊢; exact hTi_le)
  rw [PositiveBox.mem_toSet_iff]
  dsimp [nonvacuityBox]
  exact ⟨⟨hlow 0, hup t (hT₂_T₃.trans ht) 0⟩, ⟨hlow 1, hup t (hT₂_T₃.trans ht) 1⟩,
    ⟨hlow 2, hup t (hT₂_T₃.trans ht) 2⟩, ⟨hlow 3, hup t (hT₂_T₃.trans ht) 3⟩⟩

/-- The constant equilibrium `fun _ ↦ ![2, 2, 2, 2]` is a global solution of `nonvacuityParams`. -/
theorem nonvacuityParams_const_isGlobalSolution :
    IsGlobalSolution nonvacuityParams (fun _ : ℝ ↦ ![2, 2, 2, 2]) := fun t ↦ by
  have hzero : patchField nonvacuityParams t ![2, 2, 2, 2] = 0 := by
    ext i; fin_cases i <;> simp [patchField_zero, patchField_one, patchField_two,
      patchField_three, nonvacuityParams] <;> norm_num
  rw [hzero]; exact hasDerivAt_const t (![2, 2, 2, 2] : State)

/-- **Joint non-vacuity witness**: applying repaired Theorems 3.1 & 4.1 to `nonvacuityParams`
and `nonvacuityBox` exhibits the unique globally attractive, uniformly asymptotically stable
almost periodic global solution `fun _ ↦ ![2, 2, 2, 2]`, while verifying `(H_1)`,
`IsPermanenceParams`, `IsPositivelyInvariantOn`, `IsAttractingSet`, and `IsDiagonalDominantOn`
simultaneously. -/
theorem nonvacuity_ap_solution_existsUnique_globallyAttractive :
    nonvacuityParams.H1 ∧
    nonvacuityParams.IsPermanenceParams ∧
    nonvacuityParams.IsPositivelyInvariantOn nonvacuityBox.toSet ∧
    nonvacuityParams.IsAttractingSet nonvacuityBox.toSet ∧
    nonvacuityParams.IsDiagonalDominantOn nonvacuityBox ∧
    IsGlobalSolution nonvacuityParams (fun _ : ℝ ↦ ![2, 2, 2, 2]) ∧
    (∀ z₀ ∈ posOrthant, ∀ z : ℝ → State, z 0 = z₀ → IsSolutionOn nonvacuityParams (Set.Ici 0) z →
      Filter.Tendsto (fun t ↦ z t - ![2, 2, 2, 2]) Filter.atTop (𝓝 0)) := by
  obtain ⟨zStar, ⟨hzStar_sol, hzStar_box, _⟩, hzStar_uniq, hzStar_attr⟩ :=
    existsUnique_almostPeriodic_and_globallyAttractive_of_diagDominant
      nonvacuityParams_H1 nonvacuityParams_isPositivelyInvariantOn
      nonvacuityParams_isAttractingSet nonvacuityParams_isDiagonalDominantOn
  have heq_box : ∀ t : ℝ, (![2, 2, 2, 2] : State) ∈ nonvacuityBox.toSet := fun _ ↦ by
    rw [PositiveBox.mem_toSet_iff]; dsimp [nonvacuityBox]; norm_num
  have heq : (fun _ : ℝ ↦ ![2, 2, 2, 2]) = zStar :=
    hzStar_uniq _ nonvacuityParams_const_isGlobalSolution heq_box
  refine ⟨nonvacuityParams_H1, nonvacuityParams_isPermanenceParams,
    nonvacuityParams_isPositivelyInvariantOn, nonvacuityParams_isAttractingSet,
    nonvacuityParams_isDiagonalDominantOn, nonvacuityParams_const_isGlobalSolution, ?_⟩
  intro z₀ hz₀ z hz_init hz_sol
  have := hzStar_attr z₀ hz₀ z hz_init hz_sol
  rwa [← heq] at this

/-- Concrete coupled-diffusion parameter family (`r = 10`, intraspecific `10`, interspecific `1`,
positive diffusion `D₁ = D₂ = 1 / 10`) satisfying both `IsPermanenceParams` and
`IsDiagonalDominantOn` on its canonical `permanenceBox`. -/
@[expose] noncomputable def permanenceDiagDominantParams : CompetitivePatchParams where
  r₁ := fun _ ↦ 10
  r₂ := fun _ ↦ 10
  s₁ := fun _ ↦ 10
  s₂ := fun _ ↦ 10
  a₁₁ := fun _ ↦ 10
  a₁₂ := fun _ ↦ 1
  a₂₁ := fun _ ↦ 1
  a₂₂ := fun _ ↦ 10
  b₁₁ := fun _ ↦ 10
  b₁₂ := fun _ ↦ 1
  b₂₁ := fun _ ↦ 1
  b₂₂ := fun _ ↦ 10
  D₁ := fun _ ↦ 1 / 10
  D₂ := fun _ ↦ 1 / 10

/-- `permanenceDiagDominantParams` satisfies `(H_1)`. -/
theorem permanenceDiagDominantParams_H1 : permanenceDiagDominantParams.H1 :=
  const_params_H1 10 10 10 10 10 1 1 10 10 1 1 10 (1 / 10) (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `permanenceDiagDominantParams` satisfies the repaired permanence parameter condition
`IsPermanenceParams`. -/
theorem permanenceDiagDominantParams_isPermanenceParams :
    permanenceDiagDominantParams.IsPermanenceParams := by
  rw [CompetitivePatchParams.IsPermanenceParams_iff]
  dsimp [permanenceDiagDominantParams]
  simp only [nonneg_infNonneg_const, nonneg_supNonneg_const]
  norm_num

private theorem permanenceDiagDominantParams_box_vals :
    let B := permanenceDiagDominantParams.permanenceBox
      permanenceDiagDominantParams_H1 permanenceDiagDominantParams_isPermanenceParams
    B.x₁L = 267 / 880 ∧ B.x₁M = 129 / 40 ∧
      B.y₁L = 267 / 880 ∧ B.y₁M = 129 / 40 ∧
      B.x₂L = 267 / 880 ∧ B.x₂M = 129 / 40 ∧
      B.y₂L = 267 / 880 ∧ B.y₂M = 129 / 40 := by
  have hb := permanenceDiagDominantParams.permanenceBox_bounds
    permanenceDiagDominantParams_H1 permanenceDiagDominantParams_isPermanenceParams
  dsimp [permanenceDiagDominantParams] at hb
  simp only [nonneg_infNonneg_const, nonneg_supNonneg_const] at hb
  norm_num at hb
  exact hb

/-- `permanenceDiagDominantParams` satisfies diagonal dominance on its canonical
`permanenceBox` (`x₁L = y₁L = x₂L = y₂L = 267 / 880`, so `1 + (1/10)/(267/880) = 355/267 < 10`).
-/
theorem permanenceDiagDominantParams_isDiagonalDominantOn_permanenceBox :
    permanenceDiagDominantParams.IsDiagonalDominantOn
      (permanenceDiagDominantParams.permanenceBox
        permanenceDiagDominantParams_H1
        permanenceDiagDominantParams_isPermanenceParams) := by
  rcases permanenceDiagDominantParams_box_vals with
    ⟨hx₁L, _, hy₁L, _, hx₂L, _, hy₂L, _⟩
  rw [CompetitivePatchParams.IsDiagonalDominantOn_iff, hx₁L, hy₁L, hx₂L, hy₂L]
  dsimp [permanenceDiagDominantParams]
  simp only [nonneg_infNonneg_const, nonneg_supNonneg_const]
  norm_num

/-- The constant equilibrium `fun _ ↦ ![10 / 11, 10 / 11, 10 / 11, 10 / 11]` is a global
solution of `permanenceDiagDominantParams`. -/
theorem permanenceDiagDominantParams_const_isGlobalSolution :
    IsGlobalSolution permanenceDiagDominantParams
      (fun _ : ℝ ↦ ![10 / 11, 10 / 11, 10 / 11, 10 / 11]) := fun t ↦ by
  have hzero : patchField permanenceDiagDominantParams t
      ![10 / 11, 10 / 11, 10 / 11, 10 / 11] = 0 := by
    ext i; fin_cases i <;> simp [patchField_zero, patchField_one, patchField_two,
      patchField_three, permanenceDiagDominantParams] <;> norm_num
  rw [hzero]
  exact hasDerivAt_const t (![10 / 11, 10 / 11, 10 / 11, 10 / 11] : State)

/-- **Coupled-diffusion joint non-vacuity witness**: verifies `(H_1)`, `IsPermanenceParams`, and
`IsDiagonalDominantOn (permanenceBox ...)` simultaneously for `permanenceDiagDominantParams` with
`D₁ = D₂ = 1 / 10 > 0`, and applies
`existsUnique_almostPeriodic_and_globallyAttractive_of_permanence_diagDominant`
to show that `fun _ ↦ ![10 / 11, 10 / 11, 10 / 11, 10 / 11]` lies in `(permanenceBox ...).toSet`
and globally attracts every forward solution starting in `posOrthant`. -/
theorem nonvacuity_permanence_diagDominant_witness :
    permanenceDiagDominantParams.H1 ∧
    permanenceDiagDominantParams.IsPermanenceParams ∧
    permanenceDiagDominantParams.IsDiagonalDominantOn
      (permanenceDiagDominantParams.permanenceBox
        permanenceDiagDominantParams_H1
        permanenceDiagDominantParams_isPermanenceParams) ∧
    IsGlobalSolution permanenceDiagDominantParams
      (fun _ : ℝ ↦ ![10 / 11, 10 / 11, 10 / 11, 10 / 11]) ∧
    (∀ _t : ℝ, (![10 / 11, 10 / 11, 10 / 11, 10 / 11] : State) ∈
      (permanenceDiagDominantParams.permanenceBox
        permanenceDiagDominantParams_H1
        permanenceDiagDominantParams_isPermanenceParams).toSet) ∧
    (∀ z₀ ∈ posOrthant, ∀ z : ℝ → State, z 0 = z₀ →
      IsSolutionOn permanenceDiagDominantParams (Set.Ici 0) z →
      Filter.Tendsto (fun t ↦ z t - ![10 / 11, 10 / 11, 10 / 11, 10 / 11])
        Filter.atTop (𝓝 0)) := by
  obtain ⟨B, _, hattr, zStar, _, hzStar_uniq, hzStar_attr⟩ :=
    existsUnique_almostPeriodic_and_globallyAttractive_of_permanence_diagDominant
      permanenceDiagDominantParams_H1
      permanenceDiagDominantParams_isPermanenceParams
      permanenceDiagDominantParams_isDiagonalDominantOn_permanenceBox
  let zEq : State := ![10 / 11, 10 / 11, 10 / 11, 10 / 11]
  have hzEq_pos : zEq ∈ posOrthant := by
    intro i; fin_cases i <;> dsimp [zEq] <;> norm_num
  obtain ⟨T, _, hT⟩ := hattr zEq hzEq_pos (fun _ ↦ zEq) rfl
    (permanenceDiagDominantParams_const_isGlobalSolution.isSolutionOn (Set.Ici 0))
  have hzEq_in_B : ∀ t : ℝ, zEq ∈ B.toSet := fun _ ↦ hT T le_rfl
  have heq : (fun _ : ℝ ↦ zEq) = zStar :=
    hzStar_uniq _ permanenceDiagDominantParams_const_isGlobalSolution hzEq_in_B
  have hzEq_in_perm : ∀ t : ℝ, zEq ∈
      (permanenceDiagDominantParams.permanenceBox
        permanenceDiagDominantParams_H1
        permanenceDiagDominantParams_isPermanenceParams).toSet := fun _ ↦ by
    rcases permanenceDiagDominantParams_box_vals with
      ⟨hx₁L, hx₁M, hy₁L, hy₁M, hx₂L, hx₂M, hy₂L, hy₂M⟩
    rw [PositiveBox.mem_toSet_iff, hx₁L, hx₁M, hy₁L, hy₁M, hx₂L, hx₂M, hy₂L, hy₂M]
    dsimp [zEq]
    norm_num
  refine ⟨permanenceDiagDominantParams_H1,
    permanenceDiagDominantParams_isPermanenceParams,
    permanenceDiagDominantParams_isDiagonalDominantOn_permanenceBox,
    permanenceDiagDominantParams_const_isGlobalSolution, hzEq_in_perm, ?_⟩
  intro z₀ hz₀ z hz_init hz_sol
  have := hzStar_attr z₀ hz₀ z hz_init hz_sol
  rwa [← heq] at this

end NonVacuity

end Papers.arxiv_1303_4807
