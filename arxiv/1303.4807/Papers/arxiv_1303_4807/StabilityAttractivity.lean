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

public import PaperLib.Analysis.ODE.BarbalatSplit
public import PaperLib.Analysis.Real.DiniDeriv
public import Papers.arxiv_1303_4807.System
public import Papers.arxiv_1303_4807.Permanence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Barbalat's Lemma, Logarithmic Lyapunov Function, and Global Attractivity

Formalizes Barbalat's vanishing lemma (Lemma 2.4), the logarithmic Lyapunov functional on the
compact coordinate box `Ω`, the upper-right Dini derivative decay estimate `(3.1)` under the
repaired diagonal-dominance condition `CompetitivePatchParams.IsDiagonalDominantOn`, and global
attractivity on `(0, ∞)^4` via Barbalat's lemma (Section 4, Theorem 4.1).

## Main declarations

* **Lemma 2.4 (Barbalat's lemma)**: `barbalat_tendsto_zero`.
* **Logarithmic Lyapunov functional**: `PositiveBox.maxUpper`, `logLyapunov`, `logLyapunov_nonneg`,
  `logLyapunov_self`, `logLyapunov_comm`, `logLyapunov_bounds_on_box`,
  `logLyapunov_lipschitz_on_box`.
* **Dini derivative estimate `(3.1)`**: `diagDominantMargin`,
  `CompetitivePatchParams.IsDiagonalDominantOn.diagDominantMargin_pos`,
  `upperRightDini_logLyapunov_le`.
* **Global attractivity (Theorem 4.1)**: `lyapunov_integral_le_initial`,
  `tendsto_sub_zero_on_box`, `globallyAttractive_of_attracting_box`.

## Source correspondence

* Source file in `arXiv:1303.4807`:
  - Lemma 2.4 (Section 2, lines 178–181): `barbalat_tendsto_zero`.
  - Logarithmic Lyapunov function `V` and Lemma 2.3(i)–(ii) bounds (Section 3, lines 243–267):
    `logLyapunov`, `logLyapunov_bounds_on_box`, `logLyapunov_lipschitz_on_box`.
  - Upper-right Dini derivative estimate `(3.1)` (Section 3, lines 268–413):
    `diagDominantMargin`, `upperRightDini_logLyapunov_le`.
  - Global attractivity via Barbalat's lemma (Section 4, Theorem 4.1, lines 430–491):
    `lyapunov_integral_le_initial`, `tendsto_sub_zero_on_box`,
    `globallyAttractive_of_attracting_box`.

## Formalization notes

See `Papers/arxiv-1303.4807/README.md` (`## Formalization Notes`) for the sign discrepancy in
Section 3 (line 297) requiring `IsDiagonalDominantOn` in `upperRightDini_logLyapunov_le` and
`globallyAttractive_of_attracting_box`.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_1303_4807

/-! ### 1. Barbalat's Lemma (Lemma 2.4) -/

section BarbalatLemma

/-- **Lemma 2.4 (Barbalat's Lemma)**: if `f : ℝ → ℝ` is nonnegative, integrable, and uniformly
continuous on `[0, ∞)`, then `f t → 0` as `t → +∞`. -/
theorem barbalat_tendsto_zero {f : ℝ → ℝ}
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t)
    (hf_int : IntegrableOn f (Set.Ici 0) volume)
    (hf_uc : UniformContinuousOn f (Set.Ici 0)) :
    Filter.Tendsto f Filter.atTop (𝓝 0) := by
  have habs_eq : Set.EqOn (fun t ↦ |f t|) f (Set.Ici 0) := fun t ht ↦ abs_of_nonneg (hf_nonneg t ht)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn
      (hf_int.congr_fun habs_eq.symm measurableSet_Ici) (hf_uc.congr habs_eq.symm))

end BarbalatLemma

/-! ### 2. Logarithmic Lyapunov Functional on `Ω` -/

section LyapunovFunction

/-- Maximum upper coordinate bound `max(x₁M, y₁M, x₂M, y₂M)` of a `PositiveBox`. -/
@[expose] def PositiveBox.maxUpper (B : PositiveBox) : ℝ :=
  max (max B.x₁M B.y₁M) (max B.x₂M B.y₂M)

/-- Definitional unfolding of `PositiveBox.maxUpper`. -/
theorem PositiveBox.maxUpper_def (B : PositiveBox) :
    B.maxUpper = max (max B.x₁M B.y₁M) (max B.x₂M B.y₂M) :=
  rfl

/-- Each coordinate of any state in `B.toSet` is bounded above by `B.maxUpper`. -/
theorem PositiveBox.le_maxUpper_of_mem {B : PositiveBox} {z : State} (hz : z ∈ B.toSet)
    (i : Fin 4) : z i ≤ B.maxUpper := by
  rw [PositiveBox.mem_toSet_iff] at hz
  rcases hz with ⟨hx₁, hy₁, hx₂, hy₂⟩
  rw [PositiveBox.maxUpper_def]
  fin_cases i
  · exact hx₁.2.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact hy₁.2.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact hx₂.2.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact hy₂.2.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- On any `PositiveBox`, `B.minLower ≤ B.maxUpper`. -/
theorem PositiveBox.minLower_le_maxUpper (B : PositiveBox) : B.minLower ≤ B.maxUpper :=
  (B.minLower_le_of_mem B.lowerCorner_mem 0).trans (B.le_maxUpper_of_mem B.lowerCorner_mem 0)

/-- `B.maxUpper` is strictly positive. -/
theorem PositiveBox.maxUpper_pos (B : PositiveBox) : 0 < B.maxUpper :=
  B.minLower_pos.trans_le B.minLower_le_maxUpper

/-- Logarithmic Lyapunov functional
`V(z, z') = ∑_{i=1}^2 |ln xᵢ - ln x'ᵢ| + ∑_{i=1}^2 |ln yᵢ - ln y'ᵢ|` on `State = Fin 4 → ℝ`. -/
@[expose] noncomputable def logLyapunov (z z' : State) : ℝ :=
  (|Real.log (z 0) - Real.log (z' 0)| + |Real.log (z 1) - Real.log (z' 1)|) +
    (|Real.log (z 2) - Real.log (z' 2)| + |Real.log (z 3) - Real.log (z' 3)|)

/-- Definitional unfolding of `logLyapunov`. -/
theorem logLyapunov_def (z z' : State) :
    logLyapunov z z' =
      (|Real.log (z 0) - Real.log (z' 0)| + |Real.log (z 1) - Real.log (z' 1)|) +
        (|Real.log (z 2) - Real.log (z' 2)| + |Real.log (z 3) - Real.log (z' 3)|) :=
  rfl

/-- `logLyapunov` is everywhere nonnegative. -/
theorem logLyapunov_nonneg (z z' : State) : 0 ≤ logLyapunov z z' := by
  rw [logLyapunov_def]; positivity

/-- `logLyapunov` vanishes on the diagonal. -/
@[simp]
theorem logLyapunov_self (z : State) : logLyapunov z z = 0 := by simp [logLyapunov_def]

/-- `logLyapunov` is symmetric in its two state arguments. -/
theorem logLyapunov_comm (z z' : State) : logLyapunov z z' = logLyapunov z' z := by
  simp only [logLyapunov_def, abs_sub_comm]

private lemma norm_sub_le_l1 (a b : State) :
    ‖a - b‖ ≤ (|a 0 - b 0| + |a 1 - b 1|) + (|a 2 - b 2| + |a 3 - b 3|) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i <;> simp only [Pi.sub_apply, Real.norm_eq_abs] <;> dsimp <;>
    linarith [abs_nonneg (a 0 - b 0), abs_nonneg (a 1 - b 1),
      abs_nonneg (a 2 - b 2), abs_nonneg (a 3 - b 3)]

private lemma abs_abs_sub_four (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    |((|a₀| + |a₁|) + (|a₂| + |a₃|)) - ((|b₀| + |b₁|) + (|b₂| + |b₃|))| ≤
      (|a₀ - b₀| + |a₁ - b₁|) + (|a₂ - b₂| + |a₃ - b₃|) := by
  have heq : ((|a₀| + |a₁|) + (|a₂| + |a₃|)) - ((|b₀| + |b₁|) + (|b₂| + |b₃|)) =
      ((|a₀| - |b₀|) + (|a₁| - |b₁|)) + ((|a₂| - |b₂|) + (|a₃| - |b₃|)) := by ring
  rw [heq]
  have h1 := (abs_add_le ((|a₀| - |b₀|) + (|a₁| - |b₁|)) ((|a₂| - |b₂|) + (|a₃| - |b₃|))).trans
    (add_le_add (abs_add_le (|a₀| - |b₀|) (|a₁| - |b₁|)) (abs_add_le (|a₂| - |b₂|) (|a₃| - |b₃|)))
  linarith [abs_abs_sub_abs_le a₀ b₀, abs_abs_sub_abs_le a₁ b₁,
    abs_abs_sub_abs_le a₂ b₂, abs_abs_sub_abs_le a₃ b₃]

private lemma log_mvt_bounds {m M x y : ℝ} (hm : 0 < m)
    (hx₁ : m ≤ x) (hx₂ : x ≤ M) (hy₁ : m ≤ y) (hy₂ : y ≤ M) :
    (1 / M) * |x - y| ≤ |Real.log x - Real.log y| ∧
      |Real.log x - Real.log y| ≤ (1 / m) * |x - y| ∧
      m * |Real.log x - Real.log y| ≤ |x - y| := by
  wlog hyx : y ≤ x generalizing x y
  · simpa only [abs_sub_comm x y, abs_sub_comm (Real.log x) (Real.log y)] using
      this hy₁ hy₂ hx₁ hx₂ (le_of_not_ge hyx)
  have hx_pos : 0 < x := hm.trans_le hx₁
  have hy_pos : 0 < y := hm.trans_le hy₁
  rcases hyx.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log Inv.inv hlt
      (Real.continuousOn_log.mono fun c hc ↦ (hy_pos.trans_le hc.1).ne')
      (fun c hc ↦ Real.hasDerivAt_log (hy_pos.trans hc.1).ne')
    have hc_pos : 0 < c := hy_pos.trans hc.1
    have hdiff : Real.log x - Real.log y = c⁻¹ * (x - y) := by
      field_simp [sub_ne_zero.mpr hlt.ne'] at hslope
      rw [hslope, inv_mul_cancel_left₀ hc_pos.ne']
    have habs : |Real.log x - Real.log y| = c⁻¹ * |x - y| := by
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
    rw [habs, one_div, one_div]
    refine ⟨mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos (hc.2.le.trans hx₂)) (abs_nonneg _),
      mul_le_mul_of_nonneg_right (inv_anti₀ hm (hy₁.trans hc.1.le)) (abs_nonneg _), ?_⟩
    calc m * (c⁻¹ * |x - y|) ≤ c * (c⁻¹ * |x - y|) :=
          mul_le_mul_of_nonneg_right (hy₁.trans hc.1.le)
            (mul_nonneg (inv_nonneg.mpr hc_pos.le) (abs_nonneg _))
      _ = |x - y| := by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- Equivalence bounds (Lemma 2.3(i)) for `logLyapunov` on `B.toSet`: there exist `0 < α ≤ β`
such that `α * ‖u - v‖ ≤ logLyapunov u v ≤ β * ‖u - v‖` for all `u, v ∈ B.toSet`. -/
theorem logLyapunov_bounds_on_box (B : PositiveBox) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ u ∈ B.toSet, ∀ v ∈ B.toSet,
      α * ‖u - v‖ ≤ logLyapunov u v ∧ logLyapunov u v ≤ β * ‖u - v‖ := by
  have hm_pos := B.minLower_pos
  have hM_pos := B.maxUpper_pos
  refine ⟨1 / B.maxUpper, 4 / B.minLower, div_pos zero_lt_one hM_pos,
    (one_div_le_one_div_of_le hm_pos B.minLower_le_maxUpper).trans
      (div_le_div_of_nonneg_right (by norm_num) hm_pos.le), fun u hu v hv ↦ ?_⟩
  have hmvt_i : ∀ i : Fin 4,
      (1 / B.maxUpper) * |u i - v i| ≤ |Real.log (u i) - Real.log (v i)| ∧
        |Real.log (u i) - Real.log (v i)| ≤ (1 / B.minLower) * |u i - v i| := fun i ↦
    let h := log_mvt_bounds hm_pos (B.minLower_le_of_mem hu i) (B.le_maxUpper_of_mem hu i)
      (B.minLower_le_of_mem hv i) (B.le_maxUpper_of_mem hv i)
    ⟨h.1, h.2.1⟩
  have hhigh_i : ∀ i : Fin 4, |Real.log (u i) - Real.log (v i)| ≤ (1 / B.minLower) * ‖u - v‖ :=
    fun i ↦ (hmvt_i i).2.trans (mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) i) (by positivity))
  rw [logLyapunov_def]
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left (norm_sub_le_l1 u v) (div_nonneg zero_le_one hM_pos.le)
    linarith [(hmvt_i 0).1, (hmvt_i 1).1, (hmvt_i 2).1, (hmvt_i 3).1]
  · have hsum : 4 * ((1 / B.minLower) * ‖u - v‖) = (4 / B.minLower) * ‖u - v‖ := by ring
    linarith [hhigh_i 0, hhigh_i 1, hhigh_i 2, hhigh_i 3]

/-- Uniform Lipschitz condition (Lemma 2.3(ii)) for `logLyapunov` on `B.toSet × B.toSet`. -/
theorem logLyapunov_lipschitz_on_box (B : PositiveBox) :
    ∃ k : ℝ, 0 < k ∧ ∀ u₁ ∈ B.toSet, ∀ v₁ ∈ B.toSet, ∀ u₂ ∈ B.toSet, ∀ v₂ ∈ B.toSet,
      |logLyapunov u₁ v₁ - logLyapunov u₂ v₂| ≤ k * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by
  have hm_pos := B.minLower_pos
  refine ⟨4 / B.minLower, div_pos (by norm_num) hm_pos, fun u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ ↦ ?_⟩
  have hcoord : ∀ i : Fin 4,
      |(Real.log (u₁ i) - Real.log (v₁ i)) - (Real.log (u₂ i) - Real.log (v₂ i))| ≤
        (1 / B.minLower) * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by
    intro i
    have hid : (Real.log (u₁ i) - Real.log (v₁ i)) - (Real.log (u₂ i) - Real.log (v₂ i)) =
        (Real.log (u₁ i) - Real.log (u₂ i)) - (Real.log (v₁ i) - Real.log (v₂ i)) := by ring
    have hu := (log_mvt_bounds hm_pos (B.minLower_le_of_mem hu₁ i) (B.le_maxUpper_of_mem hu₁ i)
      (B.minLower_le_of_mem hu₂ i) (B.le_maxUpper_of_mem hu₂ i)).2.1
    have hv := (log_mvt_bounds hm_pos (B.minLower_le_of_mem hv₁ i) (B.le_maxUpper_of_mem hv₁ i)
      (B.minLower_le_of_mem hv₂ i) (B.le_maxUpper_of_mem hv₂ i)).2.1
    have hnu : |u₁ i - u₂ i| ≤ ‖u₁ - u₂‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (u₁ - u₂) i
    have hnv : |v₁ i - v₂ i| ≤ ‖v₁ - v₂‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (v₁ - v₂) i
    have htri :=
      hid ▸ abs_sub (Real.log (u₁ i) - Real.log (u₂ i)) (Real.log (v₁ i) - Real.log (v₂ i))
    have hinv_nn : 0 ≤ 1 / B.minLower := by positivity
    nlinarith
  rw [logLyapunov_def, logLyapunov_def]
  have h4 := abs_abs_sub_four
    (Real.log (u₁ 0) - Real.log (v₁ 0)) (Real.log (u₁ 1) - Real.log (v₁ 1))
    (Real.log (u₁ 2) - Real.log (v₁ 2)) (Real.log (u₁ 3) - Real.log (v₁ 3))
    (Real.log (u₂ 0) - Real.log (v₂ 0)) (Real.log (u₂ 1) - Real.log (v₂ 1))
    (Real.log (u₂ 2) - Real.log (v₂ 2)) (Real.log (u₂ 3) - Real.log (v₂ 3))
  have hsum : 4 * ((1 / B.minLower) * (‖u₁ - u₂‖ + ‖v₁ - v₂‖)) =
      (4 / B.minLower) * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by ring
  linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]

end LyapunovFunction

/-! ### 3. Upper-Right Dini Derivative Estimate `(3.1)` -/

section DiniEstimate

/-- Stability margin
`η = min(a₁₁^L - (a₂₁^M + D₁^M / x₂^L), b₁₁^L - (b₂₁^M + D₁^M / x₁^L),`
`a₂₂^L - (a₁₂^M + D₂^M / y₂^L), b₂₂^L - (b₁₂^M + D₂^M / y₁^L))`. -/
@[expose] noncomputable def diagDominantMargin (P : CompetitivePatchParams) (B : PositiveBox) : ℝ :=
  min
    (min (infNonneg P.a₁₁ - (supNonneg P.a₂₁ + supNonneg P.D₁ / B.x₂L))
         (infNonneg P.b₁₁ - (supNonneg P.b₂₁ + supNonneg P.D₁ / B.x₁L)))
    (min (infNonneg P.a₂₂ - (supNonneg P.a₁₂ + supNonneg P.D₂ / B.y₂L))
         (infNonneg P.b₂₂ - (supNonneg P.b₁₂ + supNonneg P.D₂ / B.y₁L)))

/-- Definitional unfolding of `diagDominantMargin`. -/
theorem diagDominantMargin_def (P : CompetitivePatchParams) (B : PositiveBox) :
    diagDominantMargin P B =
      min
        (min (infNonneg P.a₁₁ - (supNonneg P.a₂₁ + supNonneg P.D₁ / B.x₂L))
             (infNonneg P.b₁₁ - (supNonneg P.b₂₁ + supNonneg P.D₁ / B.x₁L)))
        (min (infNonneg P.a₂₂ - (supNonneg P.a₁₂ + supNonneg P.D₂ / B.y₂L))
             (infNonneg P.b₂₂ - (supNonneg P.b₁₂ + supNonneg P.D₂ / B.y₁L))) :=
  rfl

/-- Under `P.IsDiagonalDominantOn B`, the stability margin `diagDominantMargin P B` is strictly
positive. -/
theorem CompetitivePatchParams.IsDiagonalDominantOn.diagDominantMargin_pos
    {P : CompetitivePatchParams} {B : PositiveBox} (hdiag : P.IsDiagonalDominantOn B) :
    0 < diagDominantMargin P B := by
  rcases hdiag with ⟨h1, h2, h3, h4⟩
  rw [diagDominantMargin_def]
  exact lt_min (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))
    (lt_min (sub_pos.mpr h3) (sub_pos.mpr h4))

private lemma upperRightDini_abs_le_of_hasDerivAt {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t) :
    Real.upperRightDini (fun s ↦ |f s|) t ≤
      ((if 0 < f t then f' else if f t < 0 then -f' else |f'| : ℝ) : EReal) := by
  rcases lt_trichotomy (f t) 0 with hneg | hzero | hpos
  · rw [ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hneg.le h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hneg).elim)]
    have hev : (fun s ↦ |f s|) =ᶠ[𝓝[>] t] fun s ↦ -f s := by
      filter_upwards [nhdsWithin_le_nhds (hf.continuousAt.eventually (Iio_mem_nhds hneg))]
        with s hs
      exact abs_of_neg hs
    rw [Real.upperRightDini_congr hev (abs_of_neg hneg), Real.upperRightDini_neg,
      (Real.hasDerivAt_iff_dini.mp hf).2.1, ← EReal.coe_neg]
  · rw [hzero, ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl 0 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl 0 h).elim)]
    have hslope_eq : (fun s ↦ ((slope (fun u ↦ |f u|) t s : ℝ) : EReal)) =ᶠ[𝓝[>] t]
        fun s ↦ ((|slope f t s| : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      simp only [slope_def_field, hzero, sub_zero, abs_zero, abs_div, abs_of_pos (sub_pos.mpr hs)]
    have hslope_f : Tendsto (slope f t) (𝓝[>] t) (𝓝 f') :=
      (hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Set.Ioi t ↦ lt_irrefl t h)).mp
        hf.hasDerivWithinAt
    have htend : Tendsto (fun s ↦ ((|slope f t s| : ℝ) : EReal)) (𝓝[>] t)
        (𝓝 ((|f'| : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr (continuous_abs.continuousAt.tendsto.comp hslope_f)
    rw [Real.upperRightDini_def, Filter.limsup_congr hslope_eq, htend.limsup_eq]
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim)]
    have hev : (fun s ↦ |f s|) =ᶠ[𝓝[>] t] f := by
      filter_upwards [nhdsWithin_le_nhds (hf.continuousAt.eventually (Ioi_mem_nhds hpos))]
        with s hs
      exact abs_of_pos hs
    rw [Real.upperRightDini_congr hev (abs_of_pos hpos),
      (Real.hasDerivAt_iff_dini.mp hf).1]

private lemma upperRightDini_add_le_coe {g₁ g₂ : ℝ → ℝ} {t c₁ c₂ : ℝ}
    (h₁ : Real.upperRightDini g₁ t ≤ (c₁ : EReal))
    (h₂ : Real.upperRightDini g₂ t ≤ (c₂ : EReal)) :
    Real.upperRightDini (fun s ↦ g₁ s + g₂ s) t ≤ ((c₁ + c₂ : ℝ) : EReal) := by
  have h1_top : Real.upperRightDini g₁ t ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top c₁) h₁
  have h2_top : Real.upperRightDini g₂ t ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top c₂) h₂
  have hpt : ∀ y : ℝ, ((slope (fun s ↦ g₁ s + g₂ s) t y : ℝ) : EReal) =
      ((slope g₁ t y : ℝ) : EReal) + ((slope g₂ t y : ℝ) : EReal) := by
    intro y
    rw [← EReal.coe_add]
    congr 1
    simp only [slope_def_field]
    ring
  rw [Real.upperRightDini_def]
  have hfn : (fun y ↦ ((slope (fun s ↦ g₁ s + g₂ s) t y : ℝ) : EReal)) =
      (fun y ↦ ((slope g₁ t y : ℝ) : EReal)) + fun y ↦ ((slope g₂ t y : ℝ) : EReal) :=
    funext hpt
  rw [hfn]
  refine (EReal.limsup_add_le (Or.inr h2_top) (Or.inl h1_top)).trans ?_
  rw [← Real.upperRightDini_def, ← Real.upperRightDini_def, EReal.coe_add]
  exact add_le_add h₁ h₂

private lemma diffusion_ratio_bound {u v u' v' uL D DM : ℝ}
    (huL : 0 < uL) (hu : uL ≤ u) (hv : uL ≤ v)
    (hu' : 0 < u') (hv' : 0 < v')
    (hD0 : 0 ≤ D) (hDM : D ≤ DM) :
    (if 0 < Real.log u - Real.log v then D * (u' / u - v' / v)
     else if Real.log u - Real.log v < 0 then D * (v' / v - u' / u)
     else |D * (u' / u - v' / v)|) ≤ (DM / uL) * |u' - v'| := by
  have hu_pos : 0 < u := huL.trans_le hu
  have hv_pos : 0 < v := huL.trans_le hv
  have hdiff_le : ∀ w₁ w₂ w₁' w₂' : ℝ,
      uL ≤ w₂ → 0 < w₂ → w₂ ≤ w₁ → 0 < w₁' →
      D * (w₁' / w₁ - w₂' / w₂) ≤ (DM / uL) * |w₁' - w₂'| := by
    intro w₁ w₂ w₁' w₂' hw₂L hw₂_pos hw₂_le_w₁ hw₁'_pos
    have hdiv₁ : w₁' / w₁ ≤ w₁' / w₂ :=
      div_le_div_of_nonneg_left hw₁'_pos.le hw₂_pos hw₂_le_w₁
    have hsub : w₁' / w₁ - w₂' / w₂ ≤ (w₁' - w₂') / w₂ := by
      have heq : w₁' / w₂ - w₂' / w₂ = (w₁' - w₂') / w₂ := by ring
      linarith
    have habs_div : (w₁' - w₂') / w₂ ≤ |w₁' - w₂'| / uL := by
      have h1 : (w₁' - w₂') / w₂ ≤ |w₁' - w₂'| / w₂ :=
        div_le_div_of_nonneg_right (le_abs_self _) hw₂_pos.le
      have h2 : |w₁' - w₂'| / w₂ ≤ |w₁' - w₂'| / uL :=
        div_le_div_of_nonneg_left (abs_nonneg _) huL hw₂L
      exact h1.trans h2
    calc D * (w₁' / w₁ - w₂' / w₂)
        ≤ D * (|w₁' - w₂'| / uL) := mul_le_mul_of_nonneg_left (hsub.trans habs_div) hD0
      _ ≤ DM * (|w₁' - w₂'| / uL) :=
          mul_le_mul_of_nonneg_right hDM (div_nonneg (abs_nonneg _) huL.le)
      _ = (DM / uL) * |w₁' - w₂'| := by ring
  rcases lt_trichotomy (Real.log u) (Real.log v) with hlt | heq | hgt
  · have hcond1 : ¬ 0 < Real.log u - Real.log v := by linarith
    have hcond2 : Real.log u - Real.log v < 0 := sub_neg.mpr hlt
    rw [ite_eq_right_iff.mpr (fun h ↦ (hcond1 h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hcond2).elim), abs_sub_comm u' v']
    have huv : u < v := (Real.log_lt_log_iff hu_pos hv_pos).mp hlt
    exact hdiff_le v u v' u' hu hu_pos huv.le hv'
  · have huv : u = v := Real.log_injOn_pos hu_pos hv_pos heq
    subst huv
    simp only [sub_self, lt_irrefl, ↓reduceIte, abs_mul, abs_of_nonneg hD0]
    have hsub : u' / u - v' / u = (u' - v') / u := by ring
    rw [hsub, abs_div, abs_of_pos hu_pos]
    have h1 : |u' - v'| / u ≤ |u' - v'| / uL :=
      div_le_div_of_nonneg_left (abs_nonneg _) huL hu
    calc D * (|u' - v'| / u)
        ≤ D * (|u' - v'| / uL) := mul_le_mul_of_nonneg_left h1 hD0
      _ ≤ DM * (|u' - v'| / uL) :=
          mul_le_mul_of_nonneg_right hDM (div_nonneg (abs_nonneg _) huL.le)
      _ = (DM / uL) * |u' - v'| := by ring
  · have hcond1 : 0 < Real.log u - Real.log v := sub_pos.mpr hgt
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond1).elim)]
    have hvu : v < u := (Real.log_lt_log_iff hv_pos hu_pos).mp hgt
    exact hdiff_le u v u' v' hv hv_pos hvu.le hu'

private lemma signed_coord_deriv_bound {u v w w' u' v' uL a b D DM : ℝ}
    (huL : 0 < uL) (hu : uL ≤ u) (hv : uL ≤ v)
    (hu' : 0 < u') (hv' : 0 < v')
    (hb0 : 0 ≤ b) (hD0 : 0 ≤ D) (hDM : D ≤ DM) :
    (let d := -a * (u - v) - b * (w - w') + D * (u' / u - v' / v)
     if 0 < Real.log u - Real.log v then d else if Real.log u - Real.log v < 0 then -d else |d|) ≤
      -a * |u - v| + b * |w - w'| + (DM / uL) * |u' - v'| := by
  dsimp only
  have hu_pos : 0 < u := huL.trans_le hu
  have hv_pos : 0 < v := huL.trans_le hv
  have hdiff := diffusion_ratio_bound huL hu hv hu' hv' hD0 hDM
  rcases lt_trichotomy (Real.log u) (Real.log v) with hlt | heq | hgt
  · have hcond1 : ¬ 0 < Real.log u - Real.log v := by linarith
    have hcond2 : Real.log u - Real.log v < 0 := sub_neg.mpr hlt
    rw [ite_eq_right_iff.mpr (fun h ↦ (hcond1 h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hcond2).elim)]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hcond1 h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hcond2).elim)] at hdiff
    have huv : u < v := (Real.log_lt_log_iff hu_pos hv_pos).mp hlt
    have habs_uv : |u - v| = -(u - v) := abs_of_neg (sub_neg.mpr huv)
    have hb_le : b * (w - w') ≤ b * |w - w'| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hb0
    have hlin : -(-a * (u - v) - b * (w - w') + D * (u' / u - v' / v)) =
        -a * -(u - v) + b * (w - w') + D * (v' / v - u' / u) := by ring
    rw [hlin, habs_uv]
    linarith
  · have huv : u = v := Real.log_injOn_pos hu_pos hv_pos heq
    subst huv
    simp only [sub_self, lt_irrefl, ↓reduceIte, mul_zero, zero_sub, abs_zero, zero_add]
    simp only [sub_self, lt_irrefl, ↓reduceIte] at hdiff
    have htri : |-b * (w - w') + D * (u' / u - v' / u)| ≤
        |-b * (w - w')| + |D * (u' / u - v' / u)| := abs_add_le _ _
    rw [abs_mul, abs_neg, abs_of_nonneg hb0, neg_mul] at htri
    linarith
  · have hcond1 : 0 < Real.log u - Real.log v := sub_pos.mpr hgt
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond1).elim)]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond1).elim)] at hdiff
    have hvu : v < u := (Real.log_lt_log_iff hv_pos hu_pos).mp hgt
    have habs_uv : |u - v| = u - v := abs_of_pos (sub_pos.mpr hvu)
    have hb_le : -b * (w - w') ≤ b * |w - w'| := by
      have h1 : -(w - w') ≤ |w - w'| := neg_le_abs _
      nlinarith
    rw [habs_uv]
    linarith

private lemma log_coord_hasDerivAt {P : CompetitivePatchParams} {B : PositiveBox}
    {t₀ : ℝ} {z : ℝ → State} (hz_sol : IsSolutionOn P (Set.Ici t₀) z)
    (hz_box : ∀ s ≥ t₀, z s ∈ B.toSet) {t : ℝ} (ht : t₀ < t) (i : Fin 4) :
    HasDerivAt (fun s ↦ Real.log (z s i)) (patchField P t (z t) i / z t i) t := by
  have hzi : HasDerivAt (fun s ↦ z s i) (patchField P t (z t) i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      t ((hz_sol t ht.le).hasDerivAt (Ici_mem_nhds ht))
  have hpos : 0 < z t i := B.toSet_subset_posOrthant (hz_box t ht.le) i
  rw [div_eq_inv_mul]
  exact (Real.hasDerivAt_log hpos.ne').comp t hzi

private lemma coord_log_dini_le {P : CompetitivePatchParams} {B : PositiveBox}
    {t₀ : ℝ} {z z' : ℝ → State} (hz_sol : IsSolutionOn P (Set.Ici t₀) z)
    (hz'_sol : IsSolutionOn P (Set.Ici t₀) z')
    (hz_box : ∀ s ≥ t₀, z s ∈ B.toSet) (hz'_box : ∀ s ≥ t₀, z' s ∈ B.toSet)
    {t : ℝ} (ht : t₀ < t) (i j k : Fin 4) {uL : ℝ} (a : ℝ) {b D DM : ℝ}
    (huL : 0 < uL) (hu : uL ≤ z t i) (hv : uL ≤ z' t i)
    (hb0 : 0 ≤ b) (hD0 : 0 ≤ D) (hDM : D ≤ DM)
    (hfield : patchField P t (z t) i / z t i - patchField P t (z' t) i / z' t i =
      -a * (z t i - z' t i) - b * (z t j - z' t j) + D * (z t k / z t i - z' t k / z' t i)) :
    Real.upperRightDini (fun s ↦ |Real.log (z s i) - Real.log (z' s i)|) t ≤
      ((-a * |z t i - z' t i| + b * |z t j - z' t j| +
        (DM / uL) * |z t k - z' t k| : ℝ) : EReal) := by
  have hderiv := (log_coord_hasDerivAt hz_sol hz_box ht i).sub
    (log_coord_hasDerivAt hz'_sol hz'_box ht i)
  refine (upperRightDini_abs_le_of_hasDerivAt hderiv).trans (EReal.coe_le_coe_iff.mpr ?_)
  rw [hfield]
  exact signed_coord_deriv_bound huL hu hv (B.toSet_subset_posOrthant (hz_box t ht.le) k)
    (B.toSet_subset_posOrthant (hz'_box t ht.le) k) hb0 hD0 hDM

/-- **Upper-right Dini derivative estimate `(3.1)`**: under `(H_1)` and `P.IsDiagonalDominantOn B`,
for any two solutions `z, z'` remaining in `B.toSet` on `[t₀, ∞)` and any `t > t₀`, the upper-right
Dini derivative of `s ↦ logLyapunov (z s) (z' s)` satisfies both the `ℓ¹`-state decay bound
`-η ∑_i (|x_i - x'_i| + |y_i - y'_i|)` and the exponential Lyapunov decay bound `-c V(t)` with
`η = diagDominantMargin P B > 0` and `c = B.minLower * η > 0`. -/
theorem upperRightDini_logLyapunov_le {P : CompetitivePatchParams} (hH1 : P.H1)
    {B : PositiveBox} (hdiag : P.IsDiagonalDominantOn B)
    {t₀ : ℝ} {z z' : ℝ → State}
    (hz_sol : IsSolutionOn P (Set.Ici t₀) z)
    (hz'_sol : IsSolutionOn P (Set.Ici t₀) z')
    (hz_box : ∀ s ≥ t₀, z s ∈ B.toSet)
    (hz'_box : ∀ s ≥ t₀, z' s ∈ B.toSet)
    {t : ℝ} (ht : t₀ < t) :
    Real.upperRightDini (fun s ↦ logLyapunov (z s) (z' s)) t ≤
      ((-diagDominantMargin P B *
        ((|z t 0 - z' t 0| + |z t 1 - z' t 1|) +
          (|z t 2 - z' t 2| + |z t 3 - z' t 3|)) : ℝ) : EReal) ∧
    Real.upperRightDini (fun s ↦ logLyapunov (z s) (z' s)) t ≤
      ((-(B.minLower * diagDominantMargin P B) * logLyapunov (z t) (z' t) : ℝ) : EReal) := by
  have ht_ge : t₀ ≤ t := ht.le
  have hz_mem := hz_box t ht_ge
  have hz'_mem := hz'_box t ht_ge
  have hz_pos := B.toSet_subset_posOrthant hz_mem
  have hz'_pos := B.toSet_subset_posOrthant hz'_mem
  rw [PositiveBox.mem_toSet_iff] at hz_mem hz'_mem
  rcases hz_mem with ⟨hx₁, hy₁, hx₂, hy₂⟩
  rcases hz'_mem with ⟨hx'₁, hy'₁, hx'₂, hy'₂⟩
  rcases hH1 with ⟨_, _, _, _, _, _, _, _,
    _, ha₁₁_ap, ha₁₂_nn, ha₁₂_ap, ha₂₁_nn, ha₂₁_ap, _, ha₂₂_ap,
    _, hb₁₁_ap, hb₁₂_nn, hb₁₂_ap, hb₂₁_nn, hb₂₁_ap, _, hb₂₂_ap,
    hD₁_nn, hD₁_ap, hD₂_nn, hD₂_ap⟩
  have hb0 := coord_log_dini_le hz_sol hz'_sol hz_box hz'_box ht 0 1 2 (P.a₁₁ t) B.x₁L_pos
    hx₁.1 hx'₁.1 (ha₁₂_nn t) (hD₁_nn t) (le_supNonneg_all hD₁_ap t) (by
      simp only [patchField_zero]; field_simp [(hz_pos 0).ne', (hz'_pos 0).ne']; ring)
  have hb1 := coord_log_dini_le hz_sol hz'_sol hz_box hz'_box ht 1 0 3 (P.a₂₂ t) B.y₁L_pos
    hy₁.1 hy'₁.1 (ha₂₁_nn t) (hD₂_nn t) (le_supNonneg_all hD₂_ap t) (by
      simp only [patchField_one]; field_simp [(hz_pos 1).ne', (hz'_pos 1).ne']; ring)
  have hb2 := coord_log_dini_le hz_sol hz'_sol hz_box hz'_box ht 2 3 0 (P.b₁₁ t) B.x₂L_pos
    hx₂.1 hx'₂.1 (hb₁₂_nn t) (hD₁_nn t) (le_supNonneg_all hD₁_ap t) (by
      simp only [patchField_two]; field_simp [(hz_pos 2).ne', (hz'_pos 2).ne']; ring)
  have hb3 := coord_log_dini_le hz_sol hz'_sol hz_box hz'_box ht 3 2 1 (P.b₂₂ t) B.y₂L_pos
    hy₂.1 hy'₂.1 (hb₂₁_nn t) (hD₂_nn t) (le_supNonneg_all hD₂_ap t) (by
      simp only [patchField_three]; field_simp [(hz_pos 3).ne', (hz'_pos 3).ne']; ring)
  have hsum_dini := upperRightDini_add_le_coe
    (upperRightDini_add_le_coe hb0 hb1) (upperRightDini_add_le_coe hb2 hb3)
  let η := diagDominantMargin P B
  have hη_le1 : η ≤ infNonneg P.a₁₁ - (supNonneg P.a₂₁ + supNonneg P.D₁ / B.x₂L) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hη_le2 : η ≤ infNonneg P.b₁₁ - (supNonneg P.b₂₁ + supNonneg P.D₁ / B.x₁L) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hη_le3 : η ≤ infNonneg P.a₂₂ - (supNonneg P.a₁₂ + supNonneg P.D₂ / B.y₂L) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hη_le4 : η ≤ infNonneg P.b₂₂ - (supNonneg P.b₁₂ + supNonneg P.D₂ / B.y₁L) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hc0 : η ≤ P.a₁₁ t - P.a₂₁ t - supNonneg P.D₁ / B.x₂L := by
    linarith [infNonneg_le_all ha₁₁_ap t, le_supNonneg_all ha₂₁_ap t]
  have hc2 : η ≤ P.b₁₁ t - P.b₂₁ t - supNonneg P.D₁ / B.x₁L := by
    linarith [infNonneg_le_all hb₁₁_ap t, le_supNonneg_all hb₂₁_ap t]
  have hc1 : η ≤ P.a₂₂ t - P.a₁₂ t - supNonneg P.D₂ / B.y₂L := by
    linarith [infNonneg_le_all ha₂₂_ap t, le_supNonneg_all ha₁₂_ap t]
  have hc3 : η ≤ P.b₂₂ t - P.b₁₂ t - supNonneg P.D₂ / B.y₁L := by
    linarith [infNonneg_le_all hb₂₂_ap t, le_supNonneg_all hb₁₂_ap t]
  have hfirst : Real.upperRightDini (fun s ↦ logLyapunov (z s) (z' s)) t ≤
      ((-η * ((|z t 0 - z' t 0| + |z t 1 - z' t 1|) +
        (|z t 2 - z' t 2| + |z t 3 - z' t 3|)) : ℝ) : EReal) := by
    rw [show (fun s ↦ logLyapunov (z s) (z' s)) =
      fun s ↦ (|Real.log (z s 0) - Real.log (z' s 0)| + |Real.log (z s 1) - Real.log (z' s 1)|) +
        (|Real.log (z s 2) - Real.log (z' s 2)| + |Real.log (z s 3) - Real.log (z' s 3)|) from
      funext fun s ↦ logLyapunov_def (z s) (z' s)]
    refine hsum_dini.trans (EReal.coe_le_coe_iff.mpr ?_)
    nlinarith [abs_nonneg (z t 0 - z' t 0), abs_nonneg (z t 1 - z' t 1),
      abs_nonneg (z t 2 - z' t 2), abs_nonneg (z t 3 - z' t 3)]
  refine ⟨hfirst, hfirst.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  have hm_pos := B.minLower_pos
  have hη_pos := hdiag.diagDominantMargin_pos
  have hlow_i : ∀ i : Fin 4,
      B.minLower * |Real.log (z t i) - Real.log (z' t i)| ≤ |z t i - z' t i| :=
    fun i ↦ (log_mvt_bounds hm_pos
      (B.minLower_le_of_mem (hz_box t ht_ge) i) (B.le_maxUpper_of_mem (hz_box t ht_ge) i)
      (B.minLower_le_of_mem (hz'_box t ht_ge) i) (B.le_maxUpper_of_mem (hz'_box t ht_ge) i)).2.2
  rw [logLyapunov_def]
  nlinarith [hlow_i 0, hlow_i 1, hlow_i 2, hlow_i 3]

end DiniEstimate

/-! ### 4. Global Attractivity via Barbalat's Lemma (Section 4, Theorem 4.1) -/

section GlobalAttractivity

private lemma continuousOn_l1Diff {t₀ : ℝ} {z z' : ℝ → State}
    (hz_cont : ContinuousOn z (Set.Ici t₀)) (hz'_cont : ContinuousOn z' (Set.Ici t₀)) :
    ContinuousOn (fun s ↦
      (|z s 0 - z' s 0| + |z s 1 - z' s 1|) + (|z s 2 - z' s 2| + |z s 3 - z' s 3|))
      (Set.Ici t₀) := by
  have ht_i : ∀ i : Fin 4, ContinuousOn (fun s ↦ |z s i - z' s i|) (Set.Ici t₀) :=
    fun i ↦ (((continuous_apply i).comp_continuousOn hz_cont).sub
      ((continuous_apply i).comp_continuousOn hz'_cont)).abs
  exact ((ht_i 0).add (ht_i 1)).add ((ht_i 2).add (ht_i 3))

private lemma continuousOn_logLyapunov_comp {B : PositiveBox} {t₀ : ℝ} {z z' : ℝ → State}
    (hz_cont : ContinuousOn z (Set.Ici t₀)) (hz'_cont : ContinuousOn z' (Set.Ici t₀))
    (hz_box : ∀ s ≥ t₀, z s ∈ B.toSet) (hz'_box : ∀ s ≥ t₀, z' s ∈ B.toSet) :
    ContinuousOn (fun s ↦ logLyapunov (z s) (z' s)) (Set.Ici t₀) := by
  have hterm : ∀ i : Fin 4,
      ContinuousOn (fun s ↦ |Real.log (z s i) - Real.log (z' s i)|) (Set.Ici t₀) := fun i ↦
    ((Real.continuousOn_log.comp ((continuous_apply i).comp_continuousOn hz_cont)
      fun s hs ↦ (B.toSet_subset_posOrthant (hz_box s hs) i).ne').sub
     (Real.continuousOn_log.comp ((continuous_apply i).comp_continuousOn hz'_cont)
      fun s hs ↦ (B.toSet_subset_posOrthant (hz'_box s hs) i).ne')).abs
  rw [show (fun s ↦ logLyapunov (z s) (z' s)) =
    fun s ↦ (|Real.log (z s 0) - Real.log (z' s 0)| + |Real.log (z s 1) - Real.log (z' s 1)|) +
      (|Real.log (z s 2) - Real.log (z' s 2)| + |Real.log (z s 3) - Real.log (z' s 3)|) from
    funext fun s ↦ logLyapunov_def (z s) (z' s)]
  exact ((hterm 0).add (hterm 1)).add ((hterm 2).add (hterm 3))

private lemma continuousOn_intervalIntegral_Ici {φ : ℝ → ℝ} {t₀ : ℝ}
    (hφ : ContinuousOn φ (Set.Ici t₀)) :
    ContinuousOn (fun t ↦ ∫ s in t₀..t, φ s) (Set.Ici t₀) := by
  let φ_ext : ℝ → ℝ := fun s ↦ φ (max t₀ s)
  have hφ_ext : Continuous φ_ext :=
    hφ.comp_continuous (continuous_const.max continuous_id) (fun s ↦ le_max_left t₀ s)
  have hprim : Continuous (fun t ↦ ∫ s in t₀..t, φ_ext s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hφ_ext.intervalIntegrable a b) t₀
  refine hprim.continuousOn.congr fun t (ht : t₀ ≤ t) ↦ ?_
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs
  dsimp [φ_ext]
  rw [max_eq_right hs.1]

/-- Integral inequality `(4.2)`: for any two solutions `z, z'` in `B.toSet` on `[t₀, ∞)` and any
`t ≥ t₀`, `V(t) + η ∫_{t₀}^t (‖x(s) - x'(s)‖₁ + ‖y(s) - y'(s)‖₁) ds ≤ V(t₀)`. -/
theorem lyapunov_integral_le_initial {P : CompetitivePatchParams} (hH1 : P.H1)
    {B : PositiveBox} (hdiag : P.IsDiagonalDominantOn B)
    {t₀ : ℝ} {z z' : ℝ → State}
    (hz_sol : IsSolutionOn P (Set.Ici t₀) z)
    (hz'_sol : IsSolutionOn P (Set.Ici t₀) z')
    (hz_box : ∀ s ≥ t₀, z s ∈ B.toSet)
    (hz'_box : ∀ s ≥ t₀, z' s ∈ B.toSet)
    {t : ℝ} (ht : t₀ ≤ t) :
    logLyapunov (z t) (z' t) +
      diagDominantMargin P B *
        ∫ s in t₀..t, ((|z s 0 - z' s 0| + |z s 1 - z' s 1|) +
          (|z s 2 - z' s 2| + |z s 3 - z' s 3|)) ≤
      logLyapunov (z t₀) (z' t₀) := by
  let η : ℝ := diagDominantMargin P B
  let φ : ℝ → ℝ := fun s ↦
    (|z s 0 - z' s 0| + |z s 1 - z' s 1|) + (|z s 2 - z' s 2| + |z s 3 - z' s 3|)
  let W : ℝ → ℝ := fun u ↦ logLyapunov (z u) (z' u) + η * ∫ s in t₀..u, φ s
  have hz_cont : ContinuousOn z (Set.Ici t₀) := fun s hs ↦ (hz_sol s hs).continuousWithinAt
  have hz'_cont : ContinuousOn z' (Set.Ici t₀) := fun s hs ↦ (hz'_sol s hs).continuousWithinAt
  have hφ_cont := continuousOn_l1Diff hz_cont hz'_cont
  let φ_ext : ℝ → ℝ := fun s ↦ φ (max t₀ s)
  have hφ_ext : Continuous φ_ext :=
    hφ_cont.comp_continuous (continuous_const.max continuous_id) (fun s ↦ le_max_left t₀ s)
  have hW_cont : ContinuousOn W (Set.Ici t₀) :=
    (continuousOn_logLyapunov_comp hz_cont hz'_cont hz_box hz'_box).add
      (continuousOn_const.mul (continuousOn_intervalIntegral_Ici hφ_cont))
  have hW_dini : ∀ u ∈ Set.Ici t₀ \ {t₀}, Real.lowerRightDini W u ≤ 0 := by
    rintro u ⟨hu_ge, hu_ne⟩
    have hu_gt : t₀ < u := lt_of_le_of_ne hu_ge (Ne.symm hu_ne)
    have hext_deriv : HasDerivAt (fun r ↦ ∫ s in t₀..r, φ_ext s) (φ u) u := by
      have hd := intervalIntegral.integral_hasDerivAt_right (hφ_ext.intervalIntegrable t₀ u)
        hφ_ext.stronglyMeasurable.stronglyMeasurableAtFilter hφ_ext.continuousAt
      have hval : φ_ext u = φ u := by dsimp [φ_ext]; rw [max_eq_right hu_ge]
      rwa [hval] at hd
    have hev_int : (fun r ↦ ∫ s in t₀..r, φ s) =ᶠ[𝓝 u] fun r ↦ ∫ s in t₀..r, φ_ext s := by
      filter_upwards [Ioi_mem_nhds hu_gt] with r (hr : t₀ < r)
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr.le] at hs
      dsimp [φ_ext]
      rw [max_eq_right hs.1]
    have hprim_deriv : HasDerivAt (fun r ↦ η * ∫ s in t₀..r, φ s) (η * φ u) u :=
      (hext_deriv.congr_of_eventuallyEq hev_int).const_mul η
    have hV_dini := (upperRightDini_logLyapunov_le hH1 hdiag hz_sol hz'_sol hz_box hz'_box hu_gt).1
    have hg_dini : Real.upperRightDini (fun r ↦ η * ∫ s in t₀..r, φ s) u ≤
        ((η * φ u : ℝ) : EReal) :=
      le_of_eq (Real.hasDerivAt_iff_dini.mp hprim_deriv).1
    have hW_up : Real.upperRightDini W u ≤ 0 := by
      have h1 := upperRightDini_add_le_coe hV_dini hg_dini
      have hzero : ((-η * φ u + η * φ u : ℝ) : EReal) = 0 := by
        have : -η * φ u + η * φ u = 0 := by ring
        rw [this, EReal.coe_zero]
      rwa [hzero] at h1
    exact (Real.lowerRightDini_le_upperRightDini W u).trans hW_up
  have hle := Real.antitoneOn_of_lowerRightDini_nonpos_off_countable
    (convex_Ici t₀) hW_cont (Set.countable_singleton t₀) hW_dini self_mem_Ici ht ht
  dsimp [W] at hle
  rwa [intervalIntegral.integral_same, mul_zero, add_zero] at hle

private lemma sol_lipschitzOnWith_box {P : CompetitivePatchParams} (hH1 : P.H1)
    {B : PositiveBox} {t₀ : ℝ} {w : ℝ → State}
    (hw_sol : IsSolutionOn P (Set.Ici t₀) w) (hw_box : ∀ s ≥ t₀, w s ∈ B.toSet) :
    ∃ L ≥ 0, ∀ s₁ ∈ Set.Ici t₀, ∀ s₂ ∈ Set.Ici t₀, ‖w s₁ - w s₂‖ ≤ L * dist s₁ s₂ := by
  let R := B.maxUpper
  have hR_pos := B.maxUpper_pos
  obtain ⟨K, hK_nn, hK⟩ := P.exists_lipschitz_on_box hH1 hR_pos.le
  have hfield_zero : ∀ s : ℝ, patchField P s 0 = 0 := fun s ↦ by
    ext i; fin_cases i <;> simp [patchField_zero, patchField_one, patchField_two, patchField_three]
  have hbox_norm : ∀ u : State, u ∈ B.toSet → ∀ i, |u i| ≤ R := fun u hu i ↦ by
    rw [abs_of_pos (B.toSet_subset_posOrthant hu i)]; exact B.le_maxUpper_of_mem hu i
  have hderiv_bdd : ∀ s ∈ Set.Ici t₀, ‖patchField P s (w s)‖ ≤ K * R := by
    intro s hs
    have h1 := hK s (w s) 0 (hbox_norm (w s) (hw_box s hs)) (fun _ ↦ by simp [hR_pos.le])
    rw [hfield_zero, sub_zero, sub_zero] at h1
    have hwnorm : ‖w s‖ ≤ R := (pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using hbox_norm (w s) (hw_box s hs) i
    exact h1.trans (mul_le_mul_of_nonneg_left hwnorm hK_nn)
  refine ⟨K * R, mul_nonneg hK_nn hR_pos.le, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  simpa [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hw_sol hderiv_bdd (convex_Ici t₀) hs₂ hs₁

/-- **Asymptotic convergence on `Ω`**: under `(H_1)` and `P.IsDiagonalDominantOn B`, any two
solutions `z, z'` remaining in `B.toSet` on `[t₀, ∞)` satisfy `z t - z' t → 0` as `t → +∞`. -/
theorem tendsto_sub_zero_on_box {P : CompetitivePatchParams} (hH1 : P.H1)
    {B : PositiveBox} (hdiag : P.IsDiagonalDominantOn B)
    {t₀ : ℝ} {z z' : ℝ → State}
    (hz_sol : IsSolutionOn P (Set.Ici t₀) z)
    (hz'_sol : IsSolutionOn P (Set.Ici t₀) z')
    (hz_box : ∀ s ≥ t₀, z s ∈ B.toSet)
    (hz'_box : ∀ s ≥ t₀, z' s ∈ B.toSet) :
    Filter.Tendsto (fun t ↦ z t - z' t) Filter.atTop (𝓝 0) := by
  let η : ℝ := diagDominantMargin P B
  have hη_pos := hdiag.diagDominantMargin_pos
  let φ : ℝ → ℝ := fun s ↦
    (|z s 0 - z' s 0| + |z s 1 - z' s 1|) + (|z s 2 - z' s 2| + |z s 3 - z' s 3|)
  have hφ_nonneg : ∀ s, 0 ≤ φ s := fun s ↦ by dsimp [φ]; positivity
  have hφ_cont := continuousOn_l1Diff (fun s hs ↦ (hz_sol s hs).continuousWithinAt)
    (fun s hs ↦ (hz'_sol s hs).continuousWithinAt)
  let V₀ : ℝ := logLyapunov (z t₀) (z' t₀)
  have hint_bdd : ∀ t ≥ t₀, ∫ s in t₀..t, ‖φ s‖ ≤ V₀ / η := by
    intro t ht
    rw [show (fun s ↦ ‖φ s‖) = φ from funext fun s ↦ Real.norm_of_nonneg (hφ_nonneg s)]
    have h1 := lyapunov_integral_le_initial hH1 hdiag hz_sol hz'_sol hz_box hz'_box ht
    exact (le_div_iff₀' hη_pos).mpr (by linarith [logLyapunov_nonneg (z t) (z' t)])
  let seq : ℕ → ℝ := fun n ↦ ∫ s in t₀..(t₀ + (n : ℝ)), ‖φ s‖
  have hseq_mono : Monotone seq := fun m n hmn ↦ by
    have hle : t₀ + (m : ℝ) ≤ t₀ + (n : ℝ) := by gcongr
    have hm0 : t₀ ≤ t₀ + (m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg m)
    have h1 := ((hφ_cont.norm).mono
      fun s (hs : s ∈ Set.Icc t₀ _) ↦ hs.1).intervalIntegrable_of_Icc (μ := volume) hm0
    have h2 := ((hφ_cont.norm).mono
      fun s (hs : s ∈ Set.Icc _ _) ↦ hm0.trans hs.1).intervalIntegrable_of_Icc (μ := volume) hle
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hnn : 0 ≤ ∫ s in (t₀ + (m : ℝ))..(t₀ + (n : ℝ)), ‖φ s‖ :=
      intervalIntegral.integral_nonneg hle (fun _ _ ↦ norm_nonneg _)
    dsimp [seq] at *
    linarith
  have hseq_bdd : BddAbove (Set.range seq) := by
    refine ⟨V₀ / η, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hint_bdd (t₀ + (n : ℝ)) (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hφ_int_Ici : IntegrableOn φ (Set.Ici t₀) volume :=
    (MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_tendsto (⨆ n, seq n) t₀
      (fun n ↦ ((hφ_cont.mono fun s (hs : s ∈ Set.Icc t₀ _) ↦ hs.1).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self)
      (Filter.tendsto_atTop_add_const_left atTop t₀ tendsto_natCast_atTop_atTop)
      (tendsto_atTop_ciSup hseq_mono hseq_bdd)).congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
  obtain ⟨L₁, hL₁, hz_lip⟩ := sol_lipschitzOnWith_box hH1 hz_sol hz_box
  obtain ⟨L₂, hL₂, hz'_lip⟩ := sol_lipschitzOnWith_box hH1 hz'_sol hz'_box
  have hφ_uc : UniformContinuousOn φ (Set.Ici t₀) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    let M : ℝ := 4 * (L₁ + L₂) + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    refine ⟨ε / M, by positivity, fun s₁ hs₁ s₂ hs₂ hdist ↦ ?_⟩
    have hterm_d : ∀ i : Fin 4,
        |(z s₁ i - z' s₁ i) - (z s₂ i - z' s₂ i)| ≤ (L₁ + L₂) * dist s₁ s₂ := by
      intro i
      have hid : (z s₁ i - z' s₁ i) - (z s₂ i - z' s₂ i) =
          (z s₁ i - z s₂ i) - (z' s₁ i - z' s₂ i) := by ring
      have h3 : |z s₁ i - z s₂ i| ≤ ‖z s₁ - z s₂‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (z s₁ - z s₂) i
      have h4 : |z' s₁ i - z' s₂ i| ≤ ‖z' s₁ - z' s₂‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (z' s₁ - z' s₂) i
      have htri := hid ▸ abs_sub (z s₁ i - z s₂ i) (z' s₁ i - z' s₂ i)
      have hz1 := hz_lip s₁ hs₁ s₂ hs₂
      have hz2 := hz'_lip s₁ hs₁ s₂ hs₂
      linarith
    rw [Real.dist_eq]
    have h4 := abs_abs_sub_four (z s₁ 0 - z' s₁ 0) (z s₁ 1 - z' s₁ 1)
      (z s₁ 2 - z' s₁ 2) (z s₁ 3 - z' s₁ 3)
      (z s₂ 0 - z' s₂ 0) (z s₂ 1 - z' s₂ 1) (z s₂ 2 - z' s₂ 2) (z s₂ 3 - z' s₂ 3)
    have hmul_lt : M * dist s₁ s₂ < ε := by
      have := mul_lt_mul_of_pos_left hdist hM_pos
      have heq : M * (ε / M) = ε := mul_div_cancel₀ ε hM_pos.ne'
      linarith
    have hle_M : 4 * (L₁ + L₂) * dist s₁ s₂ ≤ M * dist s₁ s₂ :=
      mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) dist_nonneg
    dsimp [φ] at *
    linarith [hterm_d 0, hterm_d 1, hterm_d 2, hterm_d 3]
  have hφ_lim := ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hφ_int_Ici hφ_uc
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ_lim
      (fun _ ↦ norm_nonneg _) (fun t ↦ norm_sub_le_l1 (z t) (z' t)))

/-- **Global attractivity of a reference solution in `Ω` (Theorem 4.1)**: if `B.toSet` is an
attracting set for the system, `(H_1)` and `P.IsDiagonalDominantOn B` hold, and `zStar` is a global
solution remaining in `B.toSet`, then every forward solution `z` starting in `posOrthant` at `0`
satisfies `z t - zStar t → 0` as `t → +∞`. -/
theorem globallyAttractive_of_attracting_box {P : CompetitivePatchParams} (hH1 : P.H1)
    {B : PositiveBox} (hdiag : P.IsDiagonalDominantOn B)
    (hattr : P.IsAttractingSet B.toSet)
    {zStar : ℝ → State} (hzStar_sol : IsGlobalSolution P zStar)
    (hzStar_box : ∀ t : ℝ, zStar t ∈ B.toSet)
    {z₀ : State} (hz₀ : z₀ ∈ posOrthant)
    {z : ℝ → State} (hz_init : z 0 = z₀)
    (hz_sol : IsSolutionOn P (Set.Ici 0) z) :
    Filter.Tendsto (fun t ↦ z t - zStar t) Filter.atTop (𝓝 0) := by
  obtain ⟨t₀, ht₀, hz_box⟩ := hattr z₀ hz₀ z hz_init hz_sol
  have hz_sol_t₀ : IsSolutionOn P (Set.Ici t₀) z :=
    fun s hs ↦ (hz_sol s (ht₀.trans hs)).mono (Set.Ici_subset_Ici.mpr ht₀)
  exact tendsto_sub_zero_on_box hH1 hdiag hz_sol_t₀ (hzStar_sol.isSolutionOn (Set.Ici t₀))
    hz_box (fun s _ ↦ hzStar_box s)

end GlobalAttractivity

end Papers.arxiv_1303_4807
