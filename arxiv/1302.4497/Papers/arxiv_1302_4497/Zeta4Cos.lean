module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Jimenez, Nelson Vanegas,
   "Calculation of the determinant in the Wheeler-De Witt equation", arXiv:1302.4497,
   https://arxiv.org/abs/1302.4497. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1302_4497.Auxiliary
public import Papers.arxiv_1302_4497.Spectrum
public import Papers.arxiv_1302_4497.ZetaPieces

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dual Cosine Mellin Transform for the Non-Axially Degenerate Torus Zeta Piece

Section 2 of Jimenez and Vanegas, *Calculation of the determinant in the Wheeler-De Witt equation*:
the Poisson-resummed cosine kernel `zeta4CosKernel` for the `m ≠ 0, n ≠ 0` sector, its entire
Mellin transform `zeta4CosMellin`, its modified Bessel-`K` double-series representation, and its
exact evaluation at `s = 0` under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology
open scoped UpperHalfPlane

namespace Papers.arxiv_1302_4497

/-! ### Dual cosine kernel and Mellin transform -/

/-- Dual cosine kernel for the `m ≠ 0, n ≠ 0` sector after Poisson summation in `n`. -/
noncomputable def zeta4CosKernel (τ : ℍ) (V₀ t : ℝ) : ℂ :=
  ((Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) *
    ∑' p : ℤ × ℤ, if p.1 ≠ 0 ∧ p.2 ≠ 0 then
      Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) *
        Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t -
          (p.2 : ℝ) ^ 2 * τ.im / (4 * t)) else 0 : ℝ) : ℂ)

theorem zeta4CosKernel_def (τ : ℍ) (V₀ t : ℝ) :
    zeta4CosKernel τ V₀ t =
      ((Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) *
        ∑' p : ℤ × ℤ, if p.1 ≠ 0 ∧ p.2 ≠ 0 then
          Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) *
            Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t -
              (p.2 : ℝ) ^ 2 * τ.im / (4 * t)) else 0 : ℝ) : ℂ) := by
  rw [zeta4CosKernel]

/-- Mellin transform of `zeta4CosKernel τ V₀`. -/
noncomputable def zeta4CosMellin (τ : ℍ) (V₀ : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * zeta4CosKernel τ V₀ t

theorem zeta4CosMellin_def (τ : ℍ) (V₀ : ℝ) (s : ℂ) :
    zeta4CosMellin τ V₀ s =
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * zeta4CosKernel τ V₀ t := by
  rw [zeta4CosMellin]

private noncomputable def zeta4AbsSum (τ : ℍ) (V₀ t : ℝ) : ℝ :=
  Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) *
    ∑' p : ℤ × ℤ, if p.1 ≠ 0 ∧ p.2 ≠ 0 then
      Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t -
        (p.2 : ℝ) ^ 2 * τ.im / (4 * t)) else 0

private lemma summable_zeta4AbsTerm (τ : ℍ) {t : ℝ} (ht : 0 < t) :
    Summable fun p : ℤ × ℤ ↦ if p.1 ≠ 0 ∧ p.2 ≠ 0 then
      Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t -
        (p.2 : ℝ) ^ 2 * τ.im / (4 * t)) else 0 := by
  have him : 0 < τ.im := τ.im_pos
  have h1 := summable_exp_neg_mul_sq (by positivity : 0 < 4 * Real.pi ^ 2 * τ.im * t)
  have h2 := summable_exp_neg_mul_sq (by positivity : 0 < τ.im / (4 * t))
  have hprod := h1.mul_of_nonneg h2 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  refine hprod.of_nonneg_of_le
    (fun p ↦ by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl])
    fun p ↦ ?_
  split_ifs with hp
  · rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (le_of_eq (by ring))
  · positivity

private lemma zeta4AbsSum_eq_prod (τ : ℍ) {V₀ t : ℝ} (ht : 0 < t) :
    zeta4AbsSum τ V₀ t =
      (1 / Real.sqrt (paramGamma τ * t) *
        ∑' k : ℤ, if k = 0 then (0 : ℝ) else
          Real.exp (-Real.pi * (k : ℝ) ^ 2 / (paramGamma τ * t))) *
      Real.exp (-V₀ * t) *
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else
        Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t)) := by
  have him : 0 < τ.im := τ.im_pos
  have hsqrt : Real.sqrt (τ.im / (4 * Real.pi * t)) = 1 / Real.sqrt (paramGamma τ * t) := by
    rw [paramGamma_def, one_div, ← Real.sqrt_inv, show (4 * Real.pi / τ.im * t)⁻¹ =
      τ.im / (4 * Real.pi * t) by field_simp [him.ne', Real.pi_ne_zero, ht.ne']]
  have hsum := summable_zeta4AbsTerm τ ht
  have hts : (∑' p : ℤ × ℤ, if p.1 ≠ 0 ∧ p.2 ≠ 0 then
      Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t -
        (p.2 : ℝ) ^ 2 * τ.im / (4 * t))
      else 0) =
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else
        Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t)) *
        (∑' k : ℤ, if k = 0 then (0 : ℝ) else
          Real.exp (-Real.pi * (k : ℝ) ^ 2 / (paramGamma τ * t))) := by
    rw [hsum.tsum_prod, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : m = 0
    · simp [hm]
    · have hm' : m ≠ 0 := hm
      rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim), ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      by_cases hk : k = 0
      · simp [hk]
      · have hk' : k ≠ 0 := hk
        rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hm', hk'⟩).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), ← Real.exp_add, paramGamma_def]
        congr 2; field_simp [him.ne', Real.pi_ne_zero, ht.ne']; ring
  dsimp only [zeta4AbsSum]
  rw [hsqrt, hts]; ring

private lemma zeta4AbsSum_decay (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    ∃ C c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, |zeta4AbsSum τ V₀ t| ≤ C * Real.exp (-c₀ / t)) ∧
      (∀ t ∈ Set.Ioi (1 : ℝ), |zeta4AbsSum τ V₀ t| ≤ C * Real.exp (-c₁ * t)) := by
  have him : 0 < τ.im := τ.im_pos
  have hγ : 0 < paramGamma τ := paramGamma_pos τ
  have h4πτ : 0 < 4 * Real.pi * τ.im := by positivity
  obtain ⟨C₀, hC₀, hIoc⟩ := one_div_sqrt_mul_tsum_exp_le_Ioc hγ
  let C_m0 : ℝ := 1 / Real.sqrt (4 * Real.pi * τ.im) *
    (1 + 2 / (1 - Real.exp (-Real.pi / (4 * Real.pi * τ.im))))
  have hC_m0 : 0 < C_m0 := by
    have h1m : 0 < 1 - Real.exp (-Real.pi / (4 * Real.pi * τ.im)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) h4πτ))
    positivity
  let c₀_full : ℝ := Real.pi / (2 * paramGamma τ)
  have hc₀_full : 0 < c₀_full := by positivity
  let C_Ioc : ℝ := C₀ * C_m0 * (2 / c₀_full)
  let C_γ1 : ℝ := 1 + 2 / (1 - Real.exp (-Real.pi * paramGamma τ))
  let C_m1 : ℝ := 2 / (1 - Real.exp (-(4 * Real.pi ^ 2 * τ.im)))
  have hC_γ1 : 0 < C_γ1 := by
    have h1m : 0 < 1 - Real.exp (-Real.pi * paramGamma τ) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos Real.pi_pos hγ]))
    positivity
  have hC_m1 : 0 < C_m1 := by
    have h1m : 0 < 1 - Real.exp (-(4 * Real.pi ^ 2 * τ.im)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (by linarith [show 0 < 4 * Real.pi ^ 2 * τ.im by positivity]))
    positivity
  let C_Ioi : ℝ := C_γ1 * C_m1
  refine ⟨max C_Ioc C_Ioi, c₀_full / 2, V₀, by positivity, hV, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht0 : 0 < t := ht.1
    rw [zeta4AbsSum_eq_prod τ ht0, abs_of_nonneg (by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (tsum_nonneg fun k ↦ by
          split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]))
        (Real.exp_pos _).le)
        (tsum_nonneg fun m ↦ by
          split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]))]
    have hγ_bd := hIoc t ht
    have hm_sum : (∑' m : ℤ, if m = 0 then (0 : ℝ) else
        Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t)) ≤
        C_m0 * (Real.sqrt t)⁻¹ := by
      have hm_le : (∑' m : ℤ, if m = 0 then (0 : ℝ) else
          Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t)) ≤
          ∑' m : ℤ, Real.exp (-Real.pi * (4 * Real.pi * τ.im * t) * (m : ℝ) ^ 2) := by
        have hsum_m : Summable fun m : ℤ ↦
            Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t) :=
          (summable_exp_neg_mul_sq (by positivity : 0 < 4 * Real.pi ^ 2 * τ.im * t)).congr
            fun m ↦ by congr 1; ring
        exact (summable_ite_zero_of_nonneg hsum_m (fun _ ↦ (Real.exp_pos _).le) 0).tsum_le_tsum
          (fun m ↦ by
            split_ifs <;>
              [exact (Real.exp_pos _).le; exact le_of_eq (congrArg Real.exp (by ring))])
          (hsum_m.congr fun m ↦ by congr 1; ring)
      have hps := tsum_exp_neg_pi_mul_add_sq (mul_pos h4πτ ht0) 0
      simp only [add_zero, mul_zero, Real.cos_zero, one_mul] at hps
      have hts_k : (∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / (4 * Real.pi * τ.im * t))) ≤
          1 + 2 / (1 - Real.exp (-Real.pi / (4 * Real.pi * τ.im))) := by
        have hmono : (∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / (4 * Real.pi * τ.im * t))) ≤
            ∑' k : ℤ, Real.exp (-Real.pi / (4 * Real.pi * τ.im) * (k : ℝ) ^ 2) :=
          ((summable_exp_neg_mul_sq
              (by positivity : 0 < Real.pi / (4 * Real.pi * τ.im * t))).congr
            fun k ↦ by congr 1; ring).tsum_le_tsum (fun k ↦ by
            apply Real.exp_le_exp.mpr
            have hle : Real.pi / (4 * Real.pi * τ.im) ≤ Real.pi / (4 * Real.pi * τ.im * t) :=
              div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos h4πτ ht0)
                (mul_le_of_le_one_right h4πτ.le ht.2)
            calc -Real.pi * (k : ℝ) ^ 2 / (4 * Real.pi * τ.im * t)
                = -(Real.pi / (4 * Real.pi * τ.im * t)) * (k : ℝ) ^ 2 := by ring
              _ ≤ -(Real.pi / (4 * Real.pi * τ.im)) * (k : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right (neg_le_neg hle) (sq_nonneg _)
              _ = -Real.pi / (4 * Real.pi * τ.im) * (k : ℝ) ^ 2 := by ring)
            ((summable_exp_neg_mul_sq (div_pos Real.pi_pos h4πτ)).congr
              fun k ↦ by congr 1; ring)
        exact hmono.trans (by
          simpa [div_eq_mul_inv, mul_assoc] using tsum_exp_neg_pi_mul_sq_le (inv_pos.mpr h4πτ))
      have hsqrt_rw : 1 / Real.sqrt (4 * Real.pi * τ.im * t) =
          1 / Real.sqrt (4 * Real.pi * τ.im) * (Real.sqrt t)⁻¹ := by
        rw [Real.sqrt_mul h4πτ.le]; ring
      calc (∑' m : ℤ, if m = 0 then (0 : ℝ) else
            Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t))
          ≤ 1 / Real.sqrt (4 * Real.pi * τ.im * t) *
              ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / (4 * Real.pi * τ.im * t)) := by
            rw [← hps]; exact hm_le
        _ ≤ (1 / Real.sqrt (4 * Real.pi * τ.im) * (Real.sqrt t)⁻¹) *
              (1 + 2 / (1 - Real.exp (-Real.pi / (4 * Real.pi * τ.im)))) := by
            rw [hsqrt_rw]
            exact mul_le_mul_of_nonneg_left hts_k (by positivity)
        _ = C_m0 * (Real.sqrt t)⁻¹ := by dsimp [C_m0]; ring
    have hexp_V : Real.exp (-V₀ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsqrt_t : t ≤ Real.sqrt t := by
      calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht0.le).symm
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_of_le_one_right ht0.le ht.2)
    have hinv_le : (Real.sqrt t)⁻¹ ≤ t⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le ht0 hsqrt_t
    have hexp_t := inv_t_mul_exp_neg_le hc₀_full ht0
    calc (1 / Real.sqrt (paramGamma τ * t) *
          ∑' k : ℤ, if k = 0 then (0 : ℝ) else
            Real.exp (-Real.pi * (k : ℝ) ^ 2 / (paramGamma τ * t))) *
          Real.exp (-V₀ * t) *
          (∑' m : ℤ, if m = 0 then (0 : ℝ) else
            Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t))
        ≤ (C₀ * Real.exp (-c₀_full / t)) * 1 * (C_m0 * t⁻¹) :=
          mul_le_mul (mul_le_mul hγ_bd hexp_V (Real.exp_pos _).le (by positivity))
            (hm_sum.trans (mul_le_mul_of_nonneg_left hinv_le hC_m0.le))
            (tsum_nonneg fun m ↦ by
              split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
            (by positivity)
      _ = C₀ * C_m0 * (t⁻¹ * Real.exp (-c₀_full / t)) := by ring
      _ ≤ C₀ * C_m0 * ((2 / c₀_full) * Real.exp (-(c₀_full / 2) / t)) :=
          mul_le_mul_of_nonneg_left hexp_t (by positivity)
      _ ≤ max C_Ioc C_Ioi * Real.exp (-(c₀_full / 2) / t) := by
          rw [show C₀ * C_m0 * (2 / c₀_full * Real.exp (-(c₀_full / 2) / t)) =
            C_Ioc * Real.exp (-(c₀_full / 2) / t) by dsimp [C_Ioc]; ring]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have ht0 : 0 < t := zero_lt_one.trans ht
    rw [zeta4AbsSum_eq_prod τ ht0, abs_of_nonneg (by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (tsum_nonneg fun k ↦ by
          split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]))
        (Real.exp_pos _).le)
        (tsum_nonneg fun m ↦ by
          split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]))]
    have hγ_bd := one_div_sqrt_mul_tsum_exp_le_Ioi hγ ht
    have hm_bd := tsum_ite_zero_exp_neg_sq_le (by positivity : 0 < 4 * Real.pi ^ 2 * τ.im)
      (le_mul_of_one_le_right (by positivity) ht.le)
    have hm_bd' : (∑' m : ℤ, if m = 0 then (0 : ℝ) else
        Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t)) ≤ C_m1 := by
      have hexp1 : Real.exp (-(4 * Real.pi ^ 2 * τ.im * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [show 0 < 4 * Real.pi ^ 2 * τ.im by positivity])
      have hcongr : (∑' m : ℤ, if m = 0 then (0 : ℝ) else
          Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t)) =
          ∑' k : ℤ, if k = 0 then (0 : ℝ) else
            Real.exp (-(4 * Real.pi ^ 2 * τ.im * t) * (k : ℝ) ^ 2) :=
        tsum_congr fun m ↦ by split_ifs <;> [rfl; (congr 1; ring)]
      calc (∑' m : ℤ, if m = 0 then (0 : ℝ) else
            Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t))
          ≤ C_m1 * Real.exp (-(4 * Real.pi ^ 2 * τ.im * t)) := by rw [hcongr]; exact hm_bd
        _ ≤ C_m1 * 1 := mul_le_mul_of_nonneg_left hexp1 hC_m1.le
        _ = C_m1 := mul_one C_m1
    calc (1 / Real.sqrt (paramGamma τ * t) *
          ∑' k : ℤ, if k = 0 then (0 : ℝ) else
            Real.exp (-Real.pi * (k : ℝ) ^ 2 / (paramGamma τ * t))) *
          Real.exp (-V₀ * t) *
          (∑' m : ℤ, if m = 0 then (0 : ℝ) else
            Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t))
        ≤ C_γ1 * Real.exp (-V₀ * t) * C_m1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hγ_bd (Real.exp_pos _).le) hm_bd'
            (tsum_nonneg fun m ↦ by
              split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
            (mul_nonneg hC_γ1.le (Real.exp_pos _).le)
      _ = C_Ioi * Real.exp (-V₀ * t) := by dsimp [C_Ioi]; ring
      _ ≤ max C_Ioc C_Ioi * Real.exp (-V₀ * t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma zeta4CosKernel_norm_le (τ : ℍ) {V₀ t : ℝ} (ht : 0 < t) :
    ‖zeta4CosKernel τ V₀ t‖ ≤ |zeta4AbsSum τ V₀ t| := by
  have hsum := summable_zeta4AbsTerm τ ht
  have hsum_cos : Summable fun p : ℤ × ℤ ↦ if p.1 ≠ 0 ∧ p.2 ≠ 0 then
      Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) *
        Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t - (p.2 : ℝ) ^ 2 * τ.im / (4 * t))
      else 0 := by
    refine hsum.of_norm_bounded fun p ↦ ?_
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
    · simp
  have hnorm_sum : ‖∑' p : ℤ × ℤ, if p.1 ≠ 0 ∧ p.2 ≠ 0 then
      Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) *
        Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t - (p.2 : ℝ) ^ 2 * τ.im / (4 * t))
      else 0‖ ≤
      ∑' p : ℤ × ℤ, if p.1 ≠ 0 ∧ p.2 ≠ 0 then
        Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t - (p.2 : ℝ) ^ 2 * τ.im / (4 * t))
      else 0 := by
    refine (norm_tsum_le_tsum_norm hsum_cos.norm).trans
      (hsum_cos.norm.tsum_le_tsum (fun p ↦ ?_) hsum)
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
    · simp
  rw [zeta4CosKernel_def, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _), zeta4AbsSum,
    abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      (tsum_nonneg fun p ↦ by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]))]
  exact mul_le_mul_of_nonneg_left hnorm_sum (by positivity)

private lemma measurable_zeta4CosKernel (τ : ℍ) (V₀ : ℝ) :
    Measurable (zeta4CosKernel τ V₀) := by
  have heq : zeta4CosKernel τ V₀ = fun t : ℝ ↦
      ((Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) *
        ∑' p : ℤ × ℤ, if p.1 ≠ 0 ∧ p.2 ≠ 0 then
          Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) *
            Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t -
              (p.2 : ℝ) ^ 2 * τ.im / (4 * t)) else 0 : ℝ) : ℂ) :=
    funext (zeta4CosKernel_def τ V₀)
  rw [heq]
  refine Complex.continuous_ofReal.measurable.comp ?_
  refine ((by fun_prop : Measurable fun t : ℝ ↦
    Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t)).mul ?_)
  exact Measurable.tsum fun p ↦ by
    by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
    · simp only [ite_eq_left_iff.mpr fun h ↦ (h hp).elim]; fun_prop
    · simp [hp]

/-- Integrability of the `zeta4CosMellin` integrand on `(0, ∞)` for every `s : ℂ`. -/
theorem integrableOn_zeta4CosMellin (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) (s : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * zeta4CosKernel τ V₀ t) (Set.Ioi 0) := by
  obtain ⟨C, c₀, c₁, hc₀, hc₁, h0, h1⟩ := zeta4AbsSum_decay τ hV
  exact integrableOn_cpow_mul_of_decay
    (measurable_zeta4CosKernel τ V₀).aestronglyMeasurable
    hc₀ hc₁ (fun t ht ↦ (zeta4CosKernel_norm_le τ ht.1).trans (h0 t ht))
    (fun t ht ↦ (zeta4CosKernel_norm_le τ (zero_lt_one.trans ht)).trans (h1 t ht)) s

/-- Entire complex analyticity of `zeta4CosMellin τ V₀` for `0 < V₀`. -/
theorem analyticOnNhd_zeta4CosMellin (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    AnalyticOnNhd ℂ (zeta4CosMellin τ V₀) Set.univ := by
  obtain ⟨C, c₀, c₁, hc₀, hc₁, h0, h1⟩ := zeta4AbsSum_decay τ hV
  have hfn : zeta4CosMellin τ V₀ = fun z : ℂ ↦
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * zeta4CosKernel τ V₀ t :=
    funext (zeta4CosMellin_def τ V₀)
  rw [hfn]
  exact analyticOnNhd_mellin_of_decay (measurable_zeta4CosKernel τ V₀).aestronglyMeasurable
    hc₀ hc₁ (fun t ht ↦ (zeta4CosKernel_norm_le τ ht.1).trans (h0 t ht))
    (fun t ht ↦ (zeta4CosKernel_norm_le τ (zero_lt_one.trans ht)).trans (h1 t ht))

/-- Modified Bessel-`K` double-series representation of `zeta4CosMellin τ V₀` for real `s`. -/
theorem zeta4CosMellin_eq_besselK_tsum (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) (s : ℝ) :
    zeta4CosMellin τ V₀ (s : ℂ) =
      ((Real.sqrt (τ.im / Real.pi) * ∑' p : ℤ × ℤ,
        if p.1 ≠ 0 ∧ p.2 ≠ 0 then
          Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) *
            (τ.im * (p.2 : ℝ) ^ 2 / (4 * V₀ + 16 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im)) ^
              (s / 2 - 1 / 4) *
            Real.besselK (s - 1 / 2) (|(p.2 : ℝ)| *
              Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im ^ 2))
        else 0 : ℝ) : ℂ) := by
  have him : 0 < τ.im := τ.im_pos
  let f : ℤ × ℤ → ℝ → ℂ := fun p t ↦
    if p.1 ≠ 0 ∧ p.2 ≠ 0 then
      ((Real.sqrt (τ.im / (4 * Real.pi)) *
        Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) : ℝ) : ℂ) *
        ((t : ℂ) ^ (((s - 1 / 2 : ℝ) : ℂ) - 1) *
          (Real.exp (-((p.2 : ℝ) ^ 2 * τ.im / 4) / t -
            (V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im) * t) : ℂ))
    else 0
  have hf_int : ∀ p : ℤ × ℤ, Integrable (f p) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro p
    by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
    · have hk' : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp.2
      have hα : 0 < V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im := by positivity
      have hβ : 0 < (p.2 : ℝ) ^ 2 * τ.im / 4 := by positivity
      have hreal :=
        (integrableOn_rpow_mul_exp_neg_div_sub_mul (s - 1 / 2) hα hβ).const_mul
          (Real.sqrt (τ.im / (4 * Real.pi)) *
            Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re))
      refine IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hreal)
        (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      dsimp only [f]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim, Complex.ofRealCLM_apply]
      have hs1 : ((s - 1 / 2 : ℝ) : ℂ) - 1 = ((s - 1 / 2 - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hs1, ← Complex.ofReal_cpow ht.le]; push_cast; ring
    · simp [f, hp]
  have hF_sum : Summable fun p : ℤ × ℤ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖f p t‖ := by
    let G : ℤ × ℤ → ℝ → ℝ := fun p t ↦
      if p.1 ≠ 0 ∧ p.2 ≠ 0 then
        Real.sqrt (τ.im / (4 * Real.pi)) * (t ^ ((s - 1 / 2) - 1) *
          Real.exp (-((p.2 : ℝ) ^ 2 * τ.im / 4) / t -
            (V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im) * t))
      else 0
    have hnorm_le : ∀ p : ℤ × ℤ, ∀ t ∈ Set.Ioi (0 : ℝ), ‖f p t‖ ≤ G p t := by
      intro p t (ht : 0 < t)
      by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
      · dsimp only [f, G]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.ofReal_re,
          Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hcos := Real.abs_cos_le_one (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re)
        calc Real.sqrt (τ.im / (4 * Real.pi)) *
              |Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re)| *
              (t ^ (s - 1 / 2 - 1) * Real.exp (-((p.2 : ℝ) ^ 2 * τ.im / 4) / t -
                (V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im) * t))
            ≤ Real.sqrt (τ.im / (4 * Real.pi)) * 1 *
              (t ^ (s - 1 / 2 - 1) * Real.exp (-((p.2 : ℝ) ^ 2 * τ.im / 4) / t -
                (V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im) * t)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcos (Real.sqrt_nonneg _)) (by positivity)
          _ = _ := by ring
      · simp [f, G, hp]
    obtain ⟨C, c₀, c₁, hc₀, hc₁, h0, h1⟩ := zeta4AbsSum_decay τ hV
    have htot_int : IntegrableOn
        (fun t : ℝ ↦ (t : ℂ) ^ ((s : ℂ) - 1) * (zeta4AbsSum τ V₀ t : ℂ)) (Set.Ioi 0) := by
      have hmeas : Measurable (fun t : ℝ ↦ (zeta4AbsSum τ V₀ t : ℂ)) := by
        refine Complex.continuous_ofReal.measurable.comp ?_
        refine ((by fun_prop : Measurable fun t : ℝ ↦
          Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t)).mul ?_)
        exact Measurable.tsum fun p ↦ by
          by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
          · simp only [ite_eq_left_iff.mpr fun h ↦ (h hp).elim]; fun_prop
          · simp [hp]
      refine integrableOn_cpow_mul_of_decay (C := C)
        hmeas.aestronglyMeasurable hc₀ hc₁ ?_ ?_ (s : ℂ)
      · intro t ht; rw [Complex.norm_real, Real.norm_eq_abs]; exact h0 t ht
      · intro t ht; rw [Complex.norm_real, Real.norm_eq_abs]; exact h1 t ht
    have hlint : ∫⁻ t in Set.Ioi (0 : ℝ), ∑' p : ℤ × ℤ, ‖f p t‖ₑ ≠ ⊤ := by
      have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
          (∑' p : ℤ × ℤ, ‖f p t‖ₑ) ≤
            ‖(t : ℂ) ^ ((s : ℂ) - 1) * (zeta4AbsSum τ V₀ t : ℂ)‖ₑ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hpos_t : ∀ p : ℤ × ℤ, 0 ≤ G p t := fun p ↦ by
          by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
          · dsimp [G]; rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim]; positivity
          · simp [G, hp]
        have hsqrt_t : Real.sqrt (τ.im / (4 * Real.pi * t)) =
            Real.sqrt (τ.im / (4 * Real.pi)) * (Real.sqrt t)⁻¹ := by
          rw [show τ.im / (4 * Real.pi * t) = (τ.im / (4 * Real.pi)) * t⁻¹ by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_inv]
        have htp : t ^ (s - 1) * (Real.sqrt t)⁻¹ = t ^ (s - 1 / 2 - 1) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1; ring
        have hG_eq : ∀ p : ℤ × ℤ, G p t =
            (t ^ (s - 1) * Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t)) *
              (if p.1 ≠ 0 ∧ p.2 ≠ 0 then
                Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t -
                  (p.2 : ℝ) ^ 2 * τ.im / (4 * t)) else 0) := fun p ↦ by
          by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
          · dsimp only [G]
            rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
            have hexp : Real.exp (-V₀ * t) *
                Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t -
                  (p.2 : ℝ) ^ 2 * τ.im / (4 * t)) =
                Real.exp (-((p.2 : ℝ) ^ 2 * τ.im / 4) / t -
                  (V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im) * t) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hsqrt_t, ← htp, ← hexp]; ring
          · simp [G, hp]
        have hsum_G : Summable fun p : ℤ × ℤ ↦ G p t :=
          ((summable_zeta4AbsTerm τ ht).mul_left _).congr fun p ↦ (hG_eq p).symm
        have htsum_G : ∑' p : ℤ × ℤ, G p t =
            ‖(t : ℂ) ^ ((s : ℂ) - 1) * (zeta4AbsSum τ V₀ t : ℂ)‖ := by
          have h1' : (∑' p : ℤ × ℤ, G p t) = t ^ (s - 1) * zeta4AbsSum τ V₀ t := by
            simp_rw [hG_eq, tsum_mul_left, zeta4AbsSum]; ring
          rw [h1', norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
            Complex.ofReal_re, Complex.one_re, Complex.norm_real,
            Real.norm_of_nonneg (by
              dsimp only [zeta4AbsSum]
              exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
                (tsum_nonneg fun p ↦ by
                  split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]))]
        calc ∑' p : ℤ × ℤ, ‖f p t‖ₑ
            ≤ ∑' p : ℤ × ℤ, ENNReal.ofReal (G p t) :=
              tsum_le_tsum fun p ↦ by
                rw [← ofReal_norm (f p t)]
                exact ENNReal.ofReal_le_ofReal (hnorm_le p t ht)
          _ = ENNReal.ofReal (∑' p : ℤ × ℤ, G p t) :=
              (ENNReal.ofReal_tsum_of_nonneg hpos_t hsum_G).symm
          _ = ‖(t : ℂ) ^ ((s : ℂ) - 1) * (zeta4AbsSum τ V₀ t : ℂ)‖ₑ := by
              rw [htsum_G, ofReal_norm]
      have hle_int := lintegral_mono_ae h_ae
      exact (hle_int.trans_lt htot_int.2).ne
    have htsum_lint : ∑' p : ℤ × ℤ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f p t‖ₑ ≠ ⊤ := by
      rw [← lintegral_tsum fun p ↦ (hf_int p).aestronglyMeasurable.eNorm]
      exact hlint
    have hl_eq : ∀ p : ℤ × ℤ,
        ∫⁻ t in Set.Ioi (0 : ℝ), ‖f p t‖ₑ =
          ‖∫ t in Set.Ioi (0 : ℝ), ‖f p t‖‖ₑ := fun p ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf_int p),
        Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [hl_eq] at htsum_lint
    refine (NNReal.summable_coe.mpr
      (ENNReal.tsum_coe_ne_top_iff_summable.mp htsum_lint)).congr fun p ↦ ?_
    exact Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
  have hswap := integral_tsum_of_summable_integral_norm hf_int hF_sum
  have h_ae : (fun t : ℝ ↦ ∑' p : ℤ × ℤ, f p t) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ (t : ℂ) ^ ((s : ℂ) - 1) * zeta4CosKernel τ V₀ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hsum_cos : Summable fun p : ℤ × ℤ ↦ if p.1 ≠ 0 ∧ p.2 ≠ 0 then
        Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) *
          Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t - (p.2 : ℝ) ^ 2 * τ.im / (4 * t))
        else 0 := (summable_zeta4AbsTerm τ ht).of_norm_bounded fun p ↦ by
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
      · simp
    have heq_p : ∀ p : ℤ × ℤ, f p t =
        ((((t ^ (s - 1) * Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t)) *
          (if p.1 ≠ 0 ∧ p.2 ≠ 0 then
            Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) *
              Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t -
                (p.2 : ℝ) ^ 2 * τ.im / (4 * t)) else 0) : ℝ) : ℂ)) := by
      intro p; by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
      · dsimp only [f]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
        have hs1 : ((s - 1 / 2 : ℝ) : ℂ) - 1 = ((s - 1 / 2 - 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hs1, ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        have hsqrt_t : Real.sqrt (τ.im / (4 * Real.pi * t)) =
            Real.sqrt (τ.im / (4 * Real.pi)) * (Real.sqrt t)⁻¹ := by
          rw [show τ.im / (4 * Real.pi * t) = (τ.im / (4 * Real.pi)) * t⁻¹ by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_inv]
        have htp : t ^ (s - 1) * (Real.sqrt t)⁻¹ = t ^ (s - 1 / 2 - 1) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1; ring
        have hexp : Real.exp (-V₀ * t) *
            Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t -
              (p.2 : ℝ) ^ 2 * τ.im / (4 * t)) =
            Real.exp (-((p.2 : ℝ) ^ 2 * τ.im / 4) / t -
              (V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsqrt_t, ← htp, ← hexp]; ring
      · simp [f, hp]
    simp_rw [heq_p, ← Complex.ofReal_tsum, tsum_mul_left, zeta4CosKernel_def]
    have hsc : (t : ℂ) ^ ((s : ℂ) - 1) = ((t ^ (s - 1) : ℝ) : ℂ) := by
      have hs1 : ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hs1, ← Complex.ofReal_cpow ht.le]
    rw [hsc, ← Complex.ofReal_mul]; congr 1; ring
  rw [zeta4CosMellin_def, ← integral_congr_ae h_ae, ← hswap]
  have heval : ∀ p : ℤ × ℤ, (∫ t in Set.Ioi (0 : ℝ), f p t) =
      ((Real.sqrt (τ.im / Real.pi) * (if p.1 ≠ 0 ∧ p.2 ≠ 0 then
        Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) *
          (τ.im * (p.2 : ℝ) ^ 2 / (4 * V₀ + 16 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im)) ^
            (s / 2 - 1 / 4) *
          Real.besselK (s - 1 / 2) (|(p.2 : ℝ)| *
            Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im ^ 2)) else 0) : ℝ) :
        ℂ) := by
    intro p
    by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
    · have hk' : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp.2
      have hα : 0 < V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im := by positivity
      have hβ : 0 < (p.2 : ℝ) ^ 2 * τ.im / 4 := by positivity
      dsimp only [f]
      simp only [ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
      rw [integral_const_mul,
        integral_cpow_mul_exp_neg_div_sub_mul (s - 1 / 2)
          (V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im) ((p.2 : ℝ) ^ 2 * τ.im / 4) hα hβ]
      rw [← Complex.ofReal_mul]; congr 1
      have hsqrt_2 : Real.sqrt (τ.im / (4 * Real.pi)) * 2 = Real.sqrt (τ.im / Real.pi) := by
        rw [show τ.im / (4 * Real.pi) = (τ.im / Real.pi) * (1 / 4) by ring,
          Real.sqrt_mul (by positivity), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by positivity)]; ring
      have hdiv : ((p.2 : ℝ) ^ 2 * τ.im / 4) / (V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im) =
          τ.im * (p.2 : ℝ) ^ 2 / (4 * V₀ + 16 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im) := by
        field_simp; ring
      have harg : 2 * Real.sqrt ((p.2 : ℝ) ^ 2 * τ.im / 4 *
          (V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im)) =
          |(p.2 : ℝ)| * Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im ^ 2) := by
        rw [show (p.2 : ℝ) ^ 2 * τ.im / 4 * (V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im) =
          ((p.2 : ℝ) / 2) ^ 2 * (τ.im * V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      rw [hdiv, harg, show (s - 1 / 2) / 2 = s / 2 - 1 / 4 by ring, ← hsqrt_2]; ring
    · simp [f, hp]
  simp_rw [heval]
  have hsum_res : Summable fun p : ℤ × ℤ ↦
      Real.sqrt (τ.im / Real.pi) * (if p.1 ≠ 0 ∧ p.2 ≠ 0 then
        Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) *
          (τ.im * (p.2 : ℝ) ^ 2 / (4 * V₀ + 16 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im)) ^
            (s / 2 - 1 / 4) *
          Real.besselK (s - 1 / 2) (|(p.2 : ℝ)| *
            Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im ^ 2)) else 0) := by
    have hnorm : Summable fun p : ℤ × ℤ ↦ ‖∫ t in Set.Ioi (0 : ℝ), f p t‖ :=
      hF_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ norm_integral_le_integral_norm _
    rw [← summable_norm_iff]
    refine hnorm.congr fun p ↦ ?_
    rw [heval p, Complex.norm_real, Real.norm_eq_abs]
  rw [← Complex.ofReal_tsum, tsum_mul_left, Complex.ofReal_mul]

/-- Summability of the `s = 0` cosine-exponential series in `zeta4CosMellin_zero_eq`. -/
theorem summable_zeta4CosMellin_zero (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    Summable fun p : ℕ × ℕ ↦
      Real.cos (2 * Real.pi * ((p.2 + 1 : ℕ) : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * τ.re) /
        ((p.2 + 1 : ℕ) : ℝ) *
        Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
          Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2)) := by
  have him : 0 < τ.im := τ.im_pos
  let r₁ : ℝ := Real.exp (-Real.pi * τ.im)
  let r₂ : ℝ := Real.exp (-Real.sqrt (τ.im * V₀) / 2)
  have hr₁ : r₁ < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos Real.pi_pos him])
  have hr₂ : r₂ < 1 := Real.exp_lt_one_iff.mpr (by
    have hs : 0 < Real.sqrt (τ.im * V₀) := Real.sqrt_pos.mpr (mul_pos him hV); linarith)
  have hprod : Summable fun p : ℕ × ℕ ↦ r₁ ^ p.1 * r₂ ^ p.2 :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr₁).mul_of_nonneg
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr₂)
      (fun _ ↦ pow_nonneg (Real.exp_pos _).le _) (fun _ ↦ pow_nonneg (Real.exp_pos _).le _)
  refine hprod.of_norm_bounded fun p ↦ ?_
  have hn1 : (1 : ℝ) ≤ ((p.2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p.2
  have hsqrt_lb : Real.sqrt (τ.im * V₀) / 2 + Real.pi * ((p.1 + 1 : ℕ) : ℝ) * τ.im ≤
      Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2) := by
    have h1 : (Real.sqrt (τ.im * V₀) / 2 + Real.pi * ((p.1 + 1 : ℕ) : ℝ) * τ.im) ^ 2 ≤
        τ.im * V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2 := by
      have hsq : 2 * (Real.sqrt (τ.im * V₀) / 2) * (Real.pi * ((p.1 + 1 : ℕ) : ℝ) * τ.im) ≤
          (Real.sqrt (τ.im * V₀) / 2) ^ 2 + (Real.pi * ((p.1 + 1 : ℕ) : ℝ) * τ.im) ^ 2 :=
        two_mul_le_add_sq _ _
      have hsq0 : (Real.sqrt (τ.im * V₀) / 2) ^ 2 = τ.im * V₀ / 4 := by
        rw [div_pow, Real.sq_sqrt (mul_pos him hV).le]; norm_num
      have hV' : 0 ≤ τ.im * V₀ := (mul_pos him hV).le
      have hpi' : 0 ≤ Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2 := by positivity
      calc (Real.sqrt (τ.im * V₀) / 2 + Real.pi * ((p.1 + 1 : ℕ) : ℝ) * τ.im) ^ 2
          = (Real.sqrt (τ.im * V₀) / 2) ^ 2 +
              2 * (Real.sqrt (τ.im * V₀) / 2) * (Real.pi * ((p.1 + 1 : ℕ) : ℝ) * τ.im) +
              (Real.pi * ((p.1 + 1 : ℕ) : ℝ) * τ.im) ^ 2 := by ring
        _ ≤ 2 * ((Real.sqrt (τ.im * V₀) / 2) ^ 2 +
              (Real.pi * ((p.1 + 1 : ℕ) : ℝ) * τ.im) ^ 2) := by linarith
        _ = τ.im * V₀ / 2 + 2 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2 := by
            rw [hsq0]; ring
        _ ≤ τ.im * V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2 := by linarith
    calc Real.sqrt (τ.im * V₀) / 2 + Real.pi * ((p.1 + 1 : ℕ) : ℝ) * τ.im
        = Real.sqrt ((Real.sqrt (τ.im * V₀) / 2 + Real.pi * ((p.1 + 1 : ℕ) : ℝ) * τ.im) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2) :=
          Real.sqrt_le_sqrt h1
  rw [Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (by positivity : 0 < ((p.2 + 1 : ℕ) : ℝ)), abs_of_pos (Real.exp_pos _)]
  have hcos_div :
      |Real.cos (2 * Real.pi * ((p.2 + 1 : ℕ) : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * τ.re)| /
        ((p.2 + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact (Real.abs_cos_le_one _).trans hn1
  have hexp_le : Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
      Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2)) ≤
      r₁ ^ p.1 * r₂ ^ p.2 := by
    rw [show r₁ ^ p.1 = Real.exp ((p.1 : ℝ) * (-Real.pi * τ.im)) by rw [← Real.exp_nat_mul],
      show r₂ ^ p.2 = Real.exp ((p.2 : ℝ) * (-Real.sqrt (τ.im * V₀) / 2)) by
        rw [← Real.exp_nat_mul], ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul : ((p.2 + 1 : ℕ) : ℝ) * (Real.sqrt (τ.im * V₀) / 2 +
        Real.pi * ((p.1 + 1 : ℕ) : ℝ) * τ.im) ≤
        ((p.2 + 1 : ℕ) : ℝ) *
          Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2) :=
      mul_le_mul_of_nonneg_left hsqrt_lb (by positivity)
    have hpm : (p.1 : ℝ) * (Real.pi * τ.im) ≤ ((p.2 + 1 : ℕ) : ℝ) *
        (Real.pi * ((p.1 + 1 : ℕ) : ℝ) * τ.im) := by
      have hp1 : (p.1 : ℝ) ≤ ((p.1 + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc (p.1 : ℝ) * (Real.pi * τ.im)
          ≤ ((p.1 + 1 : ℕ) : ℝ) * (Real.pi * τ.im) :=
            mul_le_mul_of_nonneg_right hp1 (mul_pos Real.pi_pos him).le
        _ = 1 * (Real.pi * ((p.1 + 1 : ℕ) : ℝ) * τ.im) := by ring
        _ ≤ ((p.2 + 1 : ℕ) : ℝ) * (Real.pi * ((p.1 + 1 : ℕ) : ℝ) * τ.im) :=
            mul_le_mul_of_nonneg_right hn1 (by positivity)
    have hp2 : (p.2 : ℝ) * (Real.sqrt (τ.im * V₀) / 2) ≤
        ((p.2 + 1 : ℕ) : ℝ) * (Real.sqrt (τ.im * V₀) / 2) := by
      have hp2' : (p.2 : ℝ) ≤ ((p.2 + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact mul_le_mul_of_nonneg_right hp2' (by positivity)
    linarith
  exact (mul_le_mul hcos_div hexp_le (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)

/-- Closed form of `zeta4CosMellin τ V₀ 0` as a cosine-exponential series over `m, n ≥ 1`. -/
theorem zeta4CosMellin_zero_eq (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    zeta4CosMellin τ V₀ 0 =
      ((4 * ∑' p : ℕ × ℕ,
        Real.cos (2 * Real.pi * ((p.2 + 1 : ℕ) : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * τ.re) /
          ((p.2 + 1 : ℕ) : ℝ) *
          Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
            Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2)) :
          ℝ) : ℂ) := by
  have him : 0 < τ.im := τ.im_pos
  have h0 := zeta4CosMellin_eq_besselK_tsum τ hV 0
  simp only [Complex.ofReal_zero] at h0
  rw [h0]
  congr 1
  let f : ℤ → ℤ → ℝ := fun m k ↦
    Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) * τ.re) / |(k : ℝ)| *
      Real.exp (-|(k : ℝ)| * Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im ^ 2))
  have hsimp : ∀ m k : ℤ, k ≠ 0 →
      Real.sqrt (τ.im / Real.pi) *
        (Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) * τ.re) *
          (τ.im * (k : ℝ) ^ 2 / (4 * V₀ + 16 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im)) ^
            ((0 : ℝ) / 2 - 1 / 4) *
          Real.besselK ((0 : ℝ) - 1 / 2) (|(k : ℝ)| *
            Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im ^ 2))) = f m k := by
    intro m k hk
    have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    let W : ℝ := V₀ + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im
    have hW : 0 < W := by dsimp [W]; positivity
    have hz : 0 < |(k : ℝ)| *
        Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im ^ 2) := by positivity
    rw [zero_sub, Real.besselK_neg_left, Real.besselK_one_half hz]
    have hpref : Real.sqrt (τ.im / Real.pi) *
        (τ.im * (k : ℝ) ^ 2 / (4 * V₀ + 16 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im)) ^
          ((0 : ℝ) / 2 - 1 / 4) *
        Real.sqrt (Real.pi / (2 * (|(k : ℝ)| *
          Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im ^ 2)))) =
        |(k : ℝ)|⁻¹ := by
      have hpos : 0 < Real.sqrt (τ.im / Real.pi) *
          (τ.im * (k : ℝ) ^ 2 / (4 * V₀ + 16 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im)) ^
            ((0 : ℝ) / 2 - 1 / 4) *
          Real.sqrt (Real.pi / (2 * (|(k : ℝ)| *
            Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im ^ 2)))) := by
        positivity
      apply (sq_eq_sq₀ hpos.le (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), inv_pow,
        sq_abs, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        show τ.im * V₀ + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im ^ 2 = τ.im * W by dsimp [W]; ring,
        show 4 * V₀ + 16 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im = 4 * W by dsimp [W]; ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul him.le, Real.sqrt_sq_eq_abs,
        show Real.sqrt (4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      field_simp [(Real.sqrt_pos.mpr him).ne', (Real.sqrt_pos.mpr hW).ne',
        (Real.sqrt_pos.mpr Real.pi_pos).ne', abs_ne_zero.mpr hk']
      rw [sq_abs]; ring_nf; rw [Real.sq_sqrt him.le]; ring
    dsimp only [f]
    calc Real.sqrt (τ.im / Real.pi) * (Real.cos _ * _ * (Real.sqrt _ * Real.exp _))
        = Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) * τ.re) *
            (Real.sqrt (τ.im / Real.pi) *
              (τ.im * (k : ℝ) ^ 2 / (4 * V₀ + 16 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im)) ^
                ((0 : ℝ) / 2 - 1 / 4) *
              Real.sqrt (Real.pi / (2 * (|(k : ℝ)| *
                Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im ^ 2))))) *
            Real.exp (-|(k : ℝ)| *
              Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im ^ 2)) := by ring
      _ = Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) * τ.re) / |(k : ℝ)| *
            Real.exp (-|(k : ℝ)| *
              Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im ^ 2)) := by
          rw [hpref, div_eq_mul_inv]
  let h : ℕ × ℕ → ℝ := fun p ↦
    Real.cos (2 * Real.pi * ((p.2 + 1 : ℕ) : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * τ.re) /
      ((p.2 + 1 : ℕ) : ℝ) *
      Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
        Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2))
  have hsum_nat : Summable h := summable_zeta4CosMellin_zero τ hV
  let g : ℤ × ℤ → ℝ := fun p ↦ if p.1 ≠ 0 ∧ p.2 ≠ 0 then f p.1 p.2 else 0
  let e : (Bool × Bool) × (ℕ × ℕ) → ℤ × ℤ := fun ⟨⟨b1, b2⟩, ⟨i, j⟩⟩ ↦
    (if b1 then (i + 1 : ℕ) else -((i + 1 : ℕ) : ℤ),
     if b2 then (j + 1 : ℕ) else -((j + 1 : ℕ) : ℤ))
  have he_surj : ∀ p : ℤ × ℤ, p.1 ≠ 0 ∧ p.2 ≠ 0 → ∃ x, e x = p := by
    rintro ⟨m, k⟩ ⟨hm, hk⟩
    refine ⟨((decide (0 < m), decide (0 < k)),
      ((if 0 < m then (m - 1).toNat else (-m - 1).toNat),
       (if 0 < k then (k - 1).toNat else (-k - 1).toNat))), ?_⟩
    dsimp only [e]
    ext
    · by_cases hm0 : 0 < m <;> simp [hm0]; omega
    · by_cases hk0 : 0 < k <;> simp [hk0]; omega
  have he_inj : Function.Injective e := by
    rintro ⟨⟨a1, a2⟩, ⟨i1, j1⟩⟩ ⟨⟨b1, b2⟩, ⟨i2, j2⟩⟩ h'
    simp only [e, Prod.mk.injEq] at h'
    rcases h' with ⟨hx, hy⟩
    have h1 : a1 = b1 ∧ i1 = i2 := by
      cases a1 <;> cases b1 <;> simp at hx ⊢ <;> omega
    have h2 : a2 = b2 ∧ j1 = j2 := by
      cases a2 <;> cases b2 <;> simp at hy ⊢ <;> omega
    rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rfl
  have hge_eq : ∀ (b : Bool × Bool) (p : ℕ × ℕ), g (e (b, p)) = h p := by
    rintro ⟨b1, b2⟩ ⟨i, j⟩
    have h1 : (if b1 then ((i + 1 : ℕ) : ℤ) else -((i + 1 : ℕ) : ℤ)) ≠ 0 := by
      cases b1 <;> omega
    have h2 : (if b2 then ((j + 1 : ℕ) : ℤ) else -((j + 1 : ℕ) : ℤ)) ≠ 0 := by
      cases b2 <;> omega
    have hN : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    dsimp only [g, e]
    rw [ite_eq_left_iff.mpr fun h' ↦ (h' ⟨h1, h2⟩).elim]
    rcases b1 with _ | _ <;> rcases b2 with _ | _ <;> dsimp only [f, h]
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast,
        abs_neg, abs_of_pos hN, neg_sq]
      rw [show 2 * Real.pi * -((j + 1 : ℕ) : ℝ) * -((i + 1 : ℕ) : ℝ) * τ.re =
        2 * Real.pi * ((j + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * τ.re by ring]
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast,
        abs_of_pos hN, neg_sq]
      rw [show 2 * Real.pi * ((j + 1 : ℕ) : ℝ) * -((i + 1 : ℕ) : ℝ) * τ.re =
        -(2 * Real.pi * ((j + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * τ.re) by ring, Real.cos_neg]
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast,
        abs_neg, abs_of_pos hN]
      rw [show 2 * Real.pi * -((j + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * τ.re =
        -(2 * Real.pi * ((j + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * τ.re) by ring, Real.cos_neg]
    · simp only [↓reduceIte, Int.cast_natCast, abs_of_pos hN]
  have houtside : ∀ p : ℤ × ℤ, p ∉ Set.range e → g p = 0 := by
    intro p hp
    have hnz : ¬ (p.1 ≠ 0 ∧ p.2 ≠ 0) := fun hp' ↦ by
      obtain ⟨x, hx⟩ := he_surj p hp'
      exact hp ⟨x, hx⟩
    simp [g, hnz]
  have hsupp : Function.support g ⊆ Set.range e := fun p hp ↦ by
    by_contra hp'
    exact hp (houtside p hp')
  have hnorm_sum : Summable fun p : ℤ × ℤ ↦ ‖g p‖ := by
    have hsum_e : Summable fun x : (Bool × Bool) × (ℕ × ℕ) ↦ ‖g (e x)‖ := by
      rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
      refine ⟨fun b ↦ hsum_nat.abs.congr fun p ↦ ?_, Summable.of_finite⟩
      rw [hge_eq b p, Real.norm_eq_abs]
    rw [← he_inj.summable_iff fun p hp ↦ by rw [houtside p hp, norm_zero]]
    exact hsum_e
  have hsum_g : Summable g := hnorm_sum.of_norm
  have hsum_ge : Summable fun x : (Bool × Bool) × (ℕ × ℕ) ↦ g (e x) :=
    hsum_g.comp_injective he_inj
  have htsum_eq : (Real.sqrt (τ.im / Real.pi) * ∑' p : ℤ × ℤ,
      if p.1 ≠ 0 ∧ p.2 ≠ 0 then
        Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) *
          (τ.im * (p.2 : ℝ) ^ 2 / (4 * V₀ + 16 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im)) ^
            ((0 : ℝ) / 2 - 1 / 4) *
          Real.besselK ((0 : ℝ) - 1 / 2) (|(p.2 : ℝ)| *
            Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im ^ 2))
      else 0) = ∑' p : ℤ × ℤ, g p := by
    rw [← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
    · dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h' ↦ (h' hp).elim,
        ite_eq_left_iff.mpr fun h' ↦ (h' hp).elim]
      exact hsimp p.1 p.2 hp.2
    · simp [g, hp]
  have htsum_bij : (∑' p : ℤ × ℤ, g p) = ∑' x : (Bool × Bool) × (ℕ × ℕ), g (e x) :=
    (he_inj.tsum_eq hsupp).symm
  have htsum_ge : (∑' x : (Bool × Bool) × (ℕ × ℕ), g (e x)) = 4 * ∑' p : ℕ × ℕ, h p := by
    rw [hsum_ge.tsum_prod]
    simp_rw [hge_eq, tsum_fintype, Finset.sum_const, Finset.card_univ]
    norm_num
  exact htsum_eq.trans (htsum_bij.trans htsum_ge)

end Papers.arxiv_1302_4497
