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
public import Papers.arxiv_1302_4497.OneDimZeta
public import Papers.arxiv_1302_4497.Zeta4Cos

import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dual Zero-Mode and Remainder Mellin Transforms for the Fourth Torus Zeta Piece

Section 2 of Jimenez and Vanegas, *Calculation of the determinant in the Wheeler-De Witt equation*:
Poisson summation of the `n`-sum in `zetaPiece4` separating the `n = 0` dual kernel
`zeta4ZeroDualKernel` from `zeta4CosKernel`, second Poisson transform splitting off the polar
terms and the rapidly decaying remainder `zeta4DualRemMellin`, entire analyticity, and `s = 0`
Bessel-`K₁` evaluation under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology
open scoped UpperHalfPlane

namespace Papers.arxiv_1302_4497

/-! ### Shared Mellin-exponential helpers -/

private lemma measurable_ofReal_cpow (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ c) (volume.restrict (Set.Ioi 0)) :=
  ContinuousOn.aestronglyMeasurable
    (fun t (ht : 0 < t) ↦
      (Complex.continuousAt_ofReal_cpow_const t c (Or.inr ht.ne')).continuousWithinAt)
    measurableSet_Ioi

private lemma integrableOn_mellin_exp {μ : ℝ} (hμ : 0 < μ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (Real.exp (-μ * t) : ℝ))
      (Set.Ioi (0 : ℝ)) := by
  have hconv : MellinConvergent (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s := by
    rw [MellinConvergent]; simpa [smul_eq_mul, mul_comm] using Complex.GammaIntegral_convergent hs
  simpa [MellinConvergent, smul_eq_mul, neg_mul] using
    (MellinConvergent.comp_mul_left (f := fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (s := s) hμ).mpr hconv

private lemma integral_mellin_exp {μ : ℝ} (hμ : 0 < μ) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (Real.exp (-μ * t) : ℝ)) =
      (μ : ℂ) ^ (-s) * Complex.Gamma s := by
  have hm := mellin_comp_mul_left (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s hμ
  have hG : mellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s = Complex.Gamma s := by
    rw [mellin, Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [smul_eq_mul, mul_comm]
  rw [hG, smul_eq_mul] at hm
  simpa [mellin, smul_eq_mul, neg_mul] using hm

private lemma integral_norm_mellin_exp {μ : ℝ} (hμ : 0 < μ) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * (Real.exp (-μ * t) : ℝ)‖) =
      μ ^ (-s.re) * Real.Gamma s.re := by
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ ‖(t : ℂ) ^ (s - 1) * (Real.exp (-μ * t) : ℝ)‖)
      (fun t : ℝ ↦ μ ^ (1 - s.re) * ((μ * t) ^ (s.re - 1) * Real.exp (-(μ * t))))
      (Set.Ioi (0 : ℝ)) := by
    intro t (ht : 0 < t); dsimp only
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.sub_re, Complex.one_re,
      Real.mul_rpow hμ.le ht.le, neg_mul]
    have hpow : μ ^ (1 - s.re) * μ ^ (s.re - 1) = 1 := by
      rw [← Real.rpow_add hμ]; norm_num
    calc
      t ^ (s.re - 1) * Real.exp (-(μ * t))
          = (μ ^ (1 - s.re) * μ ^ (s.re - 1)) * (t ^ (s.re - 1) * Real.exp (-(μ * t))) := by
            rw [hpow, one_mul]
      _ = μ ^ (1 - s.re) * (μ ^ (s.re - 1) * t ^ (s.re - 1) * Real.exp (-(μ * t))) := by
            ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ (s.re - 1) * Real.exp (-u)) 0 hμ, mul_zero, smul_eq_mul]
  have hI : (∫ u in Set.Ioi (0 : ℝ), u ^ (s.re - 1) * Real.exp (-u)) = Real.Gamma s.re := by
    rw [Real.Gamma_eq_integral hs]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  rw [hI, ← mul_assoc, ← Real.rpow_neg_one μ, ← Real.rpow_add hμ]; ring_nf

private lemma gamma_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Complex.Gamma s ≠ 0 :=
  Complex.Gamma_ne_zero fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### Zero-dual kernel and dual remainder kernel -/

/-- Dual `k = 0` kernel arising from Poisson summation in `n` of the `m ≠ 0, n ≠ 0` sector. -/
noncomputable def zeta4ZeroDualKernel (τ : ℍ) (V₀ t : ℝ) : ℂ :=
  ((Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) *
    ∑' m : ℤ, if m = 0 then (0 : ℝ) else
      Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t) : ℝ) : ℂ)

theorem zeta4ZeroDualKernel_def (τ : ℍ) (V₀ t : ℝ) :
    zeta4ZeroDualKernel τ V₀ t =
      ((Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) *
        ∑' m : ℤ, if m = 0 then (0 : ℝ) else
          Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t) : ℝ) : ℂ) := by
  rw [zeta4ZeroDualKernel]

/-- Rapidly decaying dual remainder kernel after subtracting the `m = 0` and `k = 0` poles. -/
noncomputable def zeta4DualRemKernel (τ : ℍ) (V₀ t : ℝ) : ℂ :=
  ((1 / (4 * Real.pi * t) * Real.exp (-V₀ * t) *
    ∑' k : ℤ, if k = 0 then (0 : ℝ) else
      Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) : ℝ) : ℂ)

theorem zeta4DualRemKernel_def (τ : ℍ) (V₀ t : ℝ) :
    zeta4DualRemKernel τ V₀ t =
      ((1 / (4 * Real.pi * t) * Real.exp (-V₀ * t) *
        ∑' k : ℤ, if k = 0 then (0 : ℝ) else
          Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) : ℝ) : ℂ) := by
  rw [zeta4DualRemKernel]

/-- Mellin transform of `zeta4DualRemKernel τ V₀`. -/
noncomputable def zeta4DualRemMellin (τ : ℍ) (V₀ : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * zeta4DualRemKernel τ V₀ t

theorem zeta4DualRemMellin_def (τ : ℍ) (V₀ : ℝ) (s : ℂ) :
    zeta4DualRemMellin τ V₀ s =
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * zeta4DualRemKernel τ V₀ t := by
  rw [zeta4DualRemMellin]

private lemma zeta4DualRemKernel_decay (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    ∃ C c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖zeta4DualRemKernel τ V₀ t‖ ≤ C * Real.exp (-c₀ / t)) ∧
      (∀ t ∈ Set.Ioi (1 : ℝ), ‖zeta4DualRemKernel τ V₀ t‖ ≤ C * Real.exp (-c₁ * t)) := by
  have him : 0 < τ.im := τ.im_pos
  let c₀_full : ℝ := 1 / (4 * τ.im)
  have hc₀_full : 0 < c₀_full := by positivity
  have h1m0 : 0 < 1 - Real.exp (-c₀_full) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let C_Ioc : ℝ := 1 / (4 * Real.pi) * (2 / (1 - Real.exp (-c₀_full))) * (2 / c₀_full)
  have h4πτ : 0 < 4 * Real.pi * τ.im := by positivity
  have h1m1 : 0 < 1 - Real.exp (-Real.pi * (4 * Real.pi * τ.im)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos Real.pi_pos h4πτ]))
  let C_Ioi : ℝ :=
    Real.sqrt (τ.im / (4 * Real.pi)) * (1 + 2 / (1 - Real.exp (-Real.pi * (4 * Real.pi * τ.im))))
  refine ⟨max C_Ioc C_Ioi, c₀_full / 2, V₀, by positivity, hV, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht0 : 0 < t := ht.1
    have hnonneg : 0 ≤ 1 / (4 * Real.pi * t) * Real.exp (-V₀ * t) *
        ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (tsum_nonneg fun k ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
    rw [zeta4DualRemKernel_def, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    have hsum_le := tsum_ite_zero_exp_neg_sq_le hc₀_full (div_le_div_of_nonneg_left zero_le_one
      (by positivity : 0 < 4 * τ.im * t) (mul_le_of_le_one_right (by positivity) ht.2))
    have hcongr : (∑' k : ℤ, if k = 0 then (0 : ℝ) else
        Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t))) =
        ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(1 / (4 * τ.im * t)) * (k : ℝ) ^ 2) :=
      tsum_congr fun k ↦ by split_ifs <;> [rfl; (congr 1; ring)]
    have hsum_le' : (∑' k : ℤ, if k = 0 then (0 : ℝ) else
        Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t))) ≤
        2 / (1 - Real.exp (-c₀_full)) * Real.exp (-c₀_full / t) := by
      rw [hcongr]
      exact hsum_le.trans_eq (by congr 2; dsimp [c₀_full]; ring)
    have hexp_V : Real.exp (-V₀ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hinv_t := inv_t_mul_exp_neg_le hc₀_full ht0
    have hcoef : 1 / (4 * Real.pi * t) = 1 / (4 * Real.pi) * t⁻¹ := by ring
    calc 1 / (4 * Real.pi * t) * Real.exp (-V₀ * t) *
          (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)))
        ≤ (1 / (4 * Real.pi) * t⁻¹) * 1 *
            (2 / (1 - Real.exp (-c₀_full)) * Real.exp (-c₀_full / t)) := by
          rw [hcoef]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_V (by positivity)) hsum_le'
            (tsum_nonneg fun k ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
            (by positivity)
      _ = 1 / (4 * Real.pi) * (2 / (1 - Real.exp (-c₀_full))) *
            (t⁻¹ * Real.exp (-c₀_full / t)) := by
          ring
      _ ≤ 1 / (4 * Real.pi) * (2 / (1 - Real.exp (-c₀_full))) *
            ((2 / c₀_full) * Real.exp (-(c₀_full / 2) / t)) :=
          mul_le_mul_of_nonneg_left hinv_t (by positivity)
      _ = C_Ioc * Real.exp (-(c₀_full / 2) / t) := by dsimp [C_Ioc]; ring
      _ ≤ max C_Ioc C_Ioi * Real.exp (-(c₀_full / 2) / t) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have ht0 : 0 < t := zero_lt_one.trans ht
    have hnonneg : 0 ≤ 1 / (4 * Real.pi * t) * Real.exp (-V₀ * t) *
        ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (tsum_nonneg fun k ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
    rw [zeta4DualRemKernel_def, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    have hsum_k : Summable fun k : ℤ ↦ Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) :=
      (summable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * τ.im * t))).congr fun k ↦ by
        congr 1; ring
    have hle_full : (∑' k : ℤ, if k = 0 then (0 : ℝ) else
        Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t))) ≤
        ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) :=
      (summable_ite_zero_of_nonneg hsum_k (fun _ ↦ (Real.exp_pos _).le) 0).tsum_le_tsum
        (fun k ↦ by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) hsum_k
    have hps := tsum_exp_neg_pi_mul_add_sq (by positivity : 0 < 4 * Real.pi * τ.im * t) 0
    simp only [add_zero, mul_zero, Real.cos_zero, one_mul] at hps
    have hps_rw : 1 / Real.sqrt (4 * Real.pi * τ.im * t) *
        (∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t))) =
        ∑' m : ℤ, Real.exp (-Real.pi * (4 * Real.pi * τ.im * t) * (m : ℝ) ^ 2) := by
      have hk_eq : (fun k : ℤ ↦ Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t))) =
          fun k : ℤ ↦ Real.exp (-Real.pi * (k : ℝ) ^ 2 / (4 * Real.pi * τ.im * t)) := by
        ext k; congr 1; field_simp [Real.pi_ne_zero, him.ne', ht0.ne']
      rw [hk_eq, ← hps]
    have hsum_mt : Summable fun m : ℤ ↦
        Real.exp (-Real.pi * (4 * Real.pi * τ.im * t) * (m : ℝ) ^ 2) :=
      (summable_exp_neg_mul_sq (by positivity : 0 < Real.pi * (4 * Real.pi * τ.im * t))).congr
        fun m ↦ by congr 1; ring
    have hsum_m1 : Summable fun m : ℤ ↦
        Real.exp (-Real.pi * (4 * Real.pi * τ.im) * (m : ℝ) ^ 2) :=
      (summable_exp_neg_mul_sq (by positivity : 0 < Real.pi * (4 * Real.pi * τ.im))).congr
        fun m ↦ by congr 1; ring
    have hmono : (∑' m : ℤ, Real.exp (-Real.pi * (4 * Real.pi * τ.im * t) * (m : ℝ) ^ 2)) ≤
        ∑' m : ℤ, Real.exp (-Real.pi * (4 * Real.pi * τ.im) * (m : ℝ) ^ 2) :=
      hsum_mt.tsum_le_tsum (fun m ↦ by
        apply Real.exp_le_exp.mpr
        have h1 : 4 * Real.pi * τ.im ≤ 4 * Real.pi * τ.im * t :=
          le_mul_of_one_le_right h4πτ.le ht.le
        have h2 : Real.pi * (4 * Real.pi * τ.im) * (m : ℝ) ^ 2 ≤
            Real.pi * (4 * Real.pi * τ.im * t) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le) (sq_nonneg _)
        linarith) hsum_m1
    have hsqrt_id : 1 / (4 * Real.pi * t) =
        Real.sqrt (τ.im / (4 * Real.pi * t)) * (1 / Real.sqrt (4 * Real.pi * τ.im * t)) := by
      have hpos : 0 < Real.sqrt (τ.im / (4 * Real.pi * t)) *
          (1 / Real.sqrt (4 * Real.pi * τ.im * t)) := by positivity
      apply (sq_eq_sq₀ (by positivity) hpos.le).mp
      rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      field_simp [him.ne', Real.pi_ne_zero, ht0.ne']
    have hsqrt_le : Real.sqrt (τ.im / (4 * Real.pi * t)) ≤ Real.sqrt (τ.im / (4 * Real.pi)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left him.le (by positivity)
        (le_mul_of_one_le_right (by positivity) ht.le))
    calc 1 / (4 * Real.pi * t) * Real.exp (-V₀ * t) *
          (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)))
        ≤ Real.sqrt (τ.im / (4 * Real.pi * t)) *
            (1 / Real.sqrt (4 * Real.pi * τ.im * t) *
              ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t))) * Real.exp (-V₀ * t) := by
          rw [hsqrt_id]
          have hmul1 : Real.sqrt (τ.im / (4 * Real.pi * t)) *
              (1 / Real.sqrt (4 * Real.pi * τ.im * t)) *
              (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t))) ≤
              Real.sqrt (τ.im / (4 * Real.pi * t)) *
              (1 / Real.sqrt (4 * Real.pi * τ.im * t) *
                ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t))) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hle_full (by positivity)) (by positivity)
          calc Real.sqrt (τ.im / (4 * Real.pi * t)) * (1 / Real.sqrt (4 * Real.pi * τ.im * t)) *
                Real.exp (-V₀ * t) *
                (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)))
              = (Real.sqrt (τ.im / (4 * Real.pi * t)) * (1 / Real.sqrt (4 * Real.pi * τ.im * t)) *
                  (∑' k : ℤ, if k = 0 then (0 : ℝ) else
                    Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)))) * Real.exp (-V₀ * t) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hmul1 (Real.exp_pos _).le
      _ = Real.sqrt (τ.im / (4 * Real.pi * t)) *
            (∑' m : ℤ, Real.exp (-Real.pi * (4 * Real.pi * τ.im * t) * (m : ℝ) ^ 2)) *
            Real.exp (-V₀ * t) := by rw [hps_rw]
      _ ≤ Real.sqrt (τ.im / (4 * Real.pi)) *
            (1 + 2 / (1 - Real.exp (-Real.pi * (4 * Real.pi * τ.im)))) * Real.exp (-V₀ * t) := by
          have hbd := hmono.trans (tsum_exp_neg_pi_mul_sq_le h4πτ)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hsqrt_le hbd
              (tsum_nonneg fun _ ↦ (Real.exp_pos _).le) (by positivity))
            (Real.exp_pos _).le
      _ = C_Ioi * Real.exp (-V₀ * t) := rfl
      _ ≤ max C_Ioc C_Ioi * Real.exp (-V₀ * t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma measurable_zeta4DualRemKernel (τ : ℍ) (V₀ : ℝ) :
    Measurable (zeta4DualRemKernel τ V₀) := by
  have heq : zeta4DualRemKernel τ V₀ = fun t : ℝ ↦
      ((1 / (4 * Real.pi * t) * Real.exp (-V₀ * t) *
        ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) : ℝ) : ℂ) :=
    funext (zeta4DualRemKernel_def τ V₀)
  rw [heq]
  refine Complex.continuous_ofReal.measurable.comp ?_
  refine ((by fun_prop : Measurable fun t : ℝ ↦ 1 / (4 * Real.pi * t) * Real.exp (-V₀ * t)).mul ?_)
  exact Measurable.tsum fun k ↦ by
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]; fun_prop

/-- Integrability of the `zeta4DualRemMellin` integrand on `(0, ∞)` for every `s : ℂ`. -/
theorem integrableOn_zeta4DualRemMellin (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) (s : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * zeta4DualRemKernel τ V₀ t) (Set.Ioi 0) := by
  obtain ⟨C, c₀, c₁, hc₀, hc₁, h0, h1⟩ := zeta4DualRemKernel_decay τ hV
  exact integrableOn_cpow_mul_of_decay
    (measurable_zeta4DualRemKernel τ V₀).aestronglyMeasurable hc₀ hc₁ h0 h1 s

/-- Entire complex analyticity of `zeta4DualRemMellin τ V₀` for `0 < V₀`. -/
theorem analyticOnNhd_zeta4DualRemMellin (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    AnalyticOnNhd ℂ (zeta4DualRemMellin τ V₀) Set.univ := by
  obtain ⟨C, c₀, c₁, hc₀, hc₁, h0, h1⟩ := zeta4DualRemKernel_decay τ hV
  have hfn : zeta4DualRemMellin τ V₀ = fun z : ℂ ↦
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * zeta4DualRemKernel τ V₀ t :=
    funext (zeta4DualRemMellin_def τ V₀)
  rw [hfn]
  exact analyticOnNhd_mellin_of_decay
    (measurable_zeta4DualRemKernel τ V₀).aestronglyMeasurable hc₀ hc₁ h0 h1

/-! ### Second Poisson transform of `zeta4ZeroDualKernel` -/

private lemma zeta4ZeroDualKernel_eq (τ : ℍ) (V₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    zeta4ZeroDualKernel τ V₀ t =
      -((Real.sqrt (τ.im / (4 * Real.pi)) : ℝ) : ℂ) * ((Real.sqrt t : ℝ)⁻¹ : ℂ) *
          (Real.exp (-V₀ * t) : ℂ) +
        ((1 / (4 * Real.pi) : ℝ) : ℂ) * ((t : ℝ)⁻¹ : ℂ) * (Real.exp (-V₀ * t) : ℂ) +
        zeta4DualRemKernel τ V₀ t := by
  have him : 0 < τ.im := τ.im_pos
  have ha : 0 < 4 * Real.pi * τ.im * t := by positivity
  have hps := tsum_exp_neg_pi_mul_add_sq ha 0
  simp only [add_zero, mul_zero, Real.cos_zero, one_mul] at hps
  have hsum_m : Summable fun m : ℤ ↦ Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t) :=
    (summable_exp_neg_mul_sq (by positivity : 0 < 4 * Real.pi ^ 2 * τ.im * t)).congr fun m ↦ by
      congr 1; ring
  have hsum_k : Summable fun k : ℤ ↦ Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) :=
    (summable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * τ.im * t))).congr fun k ↦ by
      congr 1; ring
  have hL : (∑' m : ℤ, Real.exp (-Real.pi * (4 * Real.pi * τ.im * t) * (m : ℝ) ^ 2)) =
      1 + ∑' m : ℤ, if m = 0 then (0 : ℝ) else
        Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t) := by
    have h0 := hsum_m.tsum_eq_add_tsum_ite 0
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, Real.exp_zero] at h0
    rw [← h0]
    exact tsum_congr fun m ↦ by congr 1; ring
  have hR : (∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / (4 * Real.pi * τ.im * t))) =
      1 + ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) := by
    have h0 := hsum_k.tsum_eq_add_tsum_ite 0
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, Real.exp_zero] at h0
    rw [← h0]
    exact tsum_congr fun k ↦ by congr 1; field_simp [Real.pi_ne_zero, him.ne', ht.ne']
  rw [hL, hR] at hps
  have hm_split : (∑' m : ℤ, if m = 0 then (0 : ℝ) else
      Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t)) =
      -1 + 1 / Real.sqrt (4 * Real.pi * τ.im * t) +
        1 / Real.sqrt (4 * Real.pi * τ.im * t) *
          ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) := by
    linarith
  have hsqrt_prod :
      Real.sqrt (τ.im / (4 * Real.pi * t)) * (1 / Real.sqrt (4 * Real.pi * τ.im * t)) =
        1 / (4 * Real.pi * t) := by
    have hpos : 0 < Real.sqrt (τ.im / (4 * Real.pi * t)) *
        (1 / Real.sqrt (4 * Real.pi * τ.im * t)) := by positivity
    apply (sq_eq_sq₀ hpos.le (by positivity)).mp
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [him.ne', Real.pi_ne_zero, ht.ne']
  have hsqrt_t : Real.sqrt (τ.im / (4 * Real.pi * t)) =
      Real.sqrt (τ.im / (4 * Real.pi)) * (Real.sqrt t)⁻¹ := by
    rw [show τ.im / (4 * Real.pi * t) = (τ.im / (4 * Real.pi)) * t⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_inv]
  rw [zeta4ZeroDualKernel_def, zeta4DualRemKernel_def, hm_split]
  have hreal : Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) *
      (-1 + 1 / Real.sqrt (4 * Real.pi * τ.im * t) +
        1 / Real.sqrt (4 * Real.pi * τ.im * t) *
          ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t))) =
      -(Real.sqrt (τ.im / (4 * Real.pi)) * (Real.sqrt t)⁻¹ * Real.exp (-V₀ * t)) +
        1 / (4 * Real.pi) * t⁻¹ * Real.exp (-V₀ * t) +
        1 / (4 * Real.pi * t) * Real.exp (-V₀ * t) *
          ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) := by
    calc Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) *
          (-1 + 1 / Real.sqrt (4 * Real.pi * τ.im * t) +
            1 / Real.sqrt (4 * Real.pi * τ.im * t) *
              ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)))
        = -(Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t)) +
            (Real.sqrt (τ.im / (4 * Real.pi * t)) * (1 / Real.sqrt (4 * Real.pi * τ.im * t))) *
              Real.exp (-V₀ * t) +
            (Real.sqrt (τ.im / (4 * Real.pi * t)) * (1 / Real.sqrt (4 * Real.pi * τ.im * t))) *
              Real.exp (-V₀ * t) *
              ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) := by
          ring
      _ = -(Real.sqrt (τ.im / (4 * Real.pi)) * (Real.sqrt t)⁻¹ * Real.exp (-V₀ * t)) +
            1 / (4 * Real.pi * t) * Real.exp (-V₀ * t) +
            1 / (4 * Real.pi * t) * Real.exp (-V₀ * t) *
              ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) := by
          rw [hsqrt_prod, hsqrt_t]
      _ = _ := by ring
  rw [hreal]
  push_cast
  ring

private lemma ofReal_inv_sqrt_mul_cpow {t : ℝ} (ht : 0 < t) (s : ℂ) :
    (t : ℂ) ^ (s - 1) * ((Real.sqrt t : ℝ)⁻¹ : ℂ) = (t : ℂ) ^ ((s - 1 / 2) - 1) := by
  have ht_sqrt : ((Real.sqrt t : ℝ)⁻¹ : ℂ) = (t : ℂ) ^ (-1 / 2 : ℂ) := by
    have h12 : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, ← Complex.ofReal_cpow ht.le, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
      Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    push_cast; rfl
  rw [ht_sqrt, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
  congr 1; ring

private lemma ofReal_inv_mul_cpow {t : ℝ} (ht : 0 < t) (s : ℂ) :
    (t : ℂ) ^ (s - 1) * ((t : ℝ)⁻¹ : ℂ) = (t : ℂ) ^ ((s - 1) - 1) := by
  rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
  congr 1

private lemma cpow_mul_zeta4ZeroDualKernel_eq (τ : ℍ) (V₀ : ℝ) {t : ℝ} (ht : 0 < t) (s : ℂ) :
    (t : ℂ) ^ (s - 1) * zeta4ZeroDualKernel τ V₀ t =
      -((Real.sqrt (τ.im / (4 * Real.pi)) : ℝ) : ℂ) *
          ((t : ℂ) ^ ((s - 1 / 2) - 1) * (Real.exp (-V₀ * t) : ℝ)) +
        ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          ((t : ℂ) ^ ((s - 1) - 1) * (Real.exp (-V₀ * t) : ℝ)) +
        (t : ℂ) ^ (s - 1) * zeta4DualRemKernel τ V₀ t := by
  rw [zeta4ZeroDualKernel_eq τ V₀ ht]
  calc (t : ℂ) ^ (s - 1) *
        (-((Real.sqrt (τ.im / (4 * Real.pi)) : ℝ) : ℂ) * ((Real.sqrt t : ℝ)⁻¹ : ℂ) *
            (Real.exp (-V₀ * t) : ℂ) +
          ((1 / (4 * Real.pi) : ℝ) : ℂ) * ((t : ℝ)⁻¹ : ℂ) * (Real.exp (-V₀ * t) : ℂ) +
          zeta4DualRemKernel τ V₀ t)
      = -((Real.sqrt (τ.im / (4 * Real.pi)) : ℝ) : ℂ) *
          (((t : ℂ) ^ (s - 1) * ((Real.sqrt t : ℝ)⁻¹ : ℂ)) * (Real.exp (-V₀ * t) : ℂ)) +
        ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          (((t : ℂ) ^ (s - 1) * ((t : ℝ)⁻¹ : ℂ)) * (Real.exp (-V₀ * t) : ℂ)) +
        (t : ℂ) ^ (s - 1) * zeta4DualRemKernel τ V₀ t := by ring
    _ = -((Real.sqrt (τ.im / (4 * Real.pi)) : ℝ) : ℂ) *
          ((t : ℂ) ^ ((s - 1 / 2) - 1) * (Real.exp (-V₀ * t) : ℝ)) +
        ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          ((t : ℂ) ^ ((s - 1) - 1) * (Real.exp (-V₀ * t) : ℝ)) +
        (t : ℂ) ^ (s - 1) * zeta4DualRemKernel τ V₀ t := by
      rw [ofReal_inv_sqrt_mul_cpow ht s, ofReal_inv_mul_cpow ht s]

/-- Integrability of the `zeta4ZeroDualKernel` Mellin integrand on `(0, ∞)` for `1 < s.re`. -/
theorem integrableOn_zeta4ZeroDual {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * zeta4ZeroDualKernel τ V₀ t) (Set.Ioi 0) := by
  have hs_half : 0 < (s - 1 / 2).re := by simp; linarith
  have hs_one : 0 < (s - 1).re := by simp; linarith
  have h1 : IntegrableOn (fun t : ℝ ↦
      -((Real.sqrt (τ.im / (4 * Real.pi)) : ℝ) : ℂ) *
        ((t : ℂ) ^ ((s - 1 / 2) - 1) * (Real.exp (-V₀ * t) : ℝ))) (Set.Ioi 0) :=
    (integrableOn_mellin_exp hV hs_half).const_mul _
  have h2 : IntegrableOn (fun t : ℝ ↦
      ((1 / (4 * Real.pi) : ℝ) : ℂ) *
        ((t : ℂ) ^ ((s - 1) - 1) * (Real.exp (-V₀ * t) : ℝ))) (Set.Ioi 0) :=
    (integrableOn_mellin_exp hV hs_one).const_mul _
  have h3 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * zeta4DualRemKernel τ V₀ t)
      (Set.Ioi 0) := integrableOn_zeta4DualRemMellin τ hV s
  refine ((h1.add h2).add h3).congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  exact (cpow_mul_zeta4ZeroDualKernel_eq τ V₀ ht s).symm

/-- Exact evaluation of `(Complex.Gamma s)⁻¹` times the Mellin transform of
`zeta4ZeroDualKernel` for `1 < s.re`. -/
theorem zeta4ZeroDual_eq {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) {s : ℂ} (hs : 1 < s.re) :
    (Complex.Gamma s)⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * zeta4ZeroDualKernel τ V₀ t =
      -((Real.sqrt (τ.im / (4 * Real.pi)) : ℝ) : ℂ) * (V₀ : ℂ) ^ ((1 / 2 : ℂ) - s) *
          ((Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1 / 2)) +
        ((1 / (4 * Real.pi) : ℝ) : ℂ) * (V₀ : ℂ) ^ (1 - s) * (s - 1)⁻¹ +
        (Complex.Gamma s)⁻¹ * zeta4DualRemMellin τ V₀ s := by
  have hs_half : 0 < (s - 1 / 2).re := by simp; linarith
  have hs_one : 0 < (s - 1).re := by simp; linarith
  let g1 : ℝ → ℂ := fun t ↦
    -((Real.sqrt (τ.im / (4 * Real.pi)) : ℝ) : ℂ) *
      ((t : ℂ) ^ ((s - 1 / 2) - 1) * (Real.exp (-V₀ * t) : ℝ))
  let g2 : ℝ → ℂ := fun t ↦
    ((1 / (4 * Real.pi) : ℝ) : ℂ) * ((t : ℂ) ^ ((s - 1) - 1) * (Real.exp (-V₀ * t) : ℝ))
  let g3 : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) * zeta4DualRemKernel τ V₀ t
  have hg1 : IntegrableOn g1 (Set.Ioi 0) := (integrableOn_mellin_exp hV hs_half).const_mul _
  have hg2 : IntegrableOn g2 (Set.Ioi 0) := (integrableOn_mellin_exp hV hs_one).const_mul _
  have hg3 : IntegrableOn g3 (Set.Ioi 0) := integrableOn_zeta4DualRemMellin τ hV s
  have hcongr : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * zeta4ZeroDualKernel τ V₀ t)
      (fun t : ℝ ↦ g1 t + g2 t + g3 t) (Set.Ioi 0) := fun t (ht : 0 < t) ↦
    cpow_mul_zeta4ZeroDualKernel_eq τ V₀ ht s
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add (f := fun t ↦ g1 t + g2 t) (hg1.add hg2) hg3, integral_add hg1 hg2]
  have hint1 : (∫ t in Set.Ioi (0 : ℝ), g1 t) =
      -((Real.sqrt (τ.im / (4 * Real.pi)) : ℝ) : ℂ) * (V₀ : ℂ) ^ ((1 / 2 : ℂ) - s) *
        Complex.Gamma (s - 1 / 2) := by
    dsimp only [g1]
    rw [integral_const_mul, integral_mellin_exp hV hs_half,
      show -(s - 1 / 2) = (1 / 2 : ℂ) - s by ring, mul_assoc]
  have hint2 : (∫ t in Set.Ioi (0 : ℝ), g2 t) =
      ((1 / (4 * Real.pi) : ℝ) : ℂ) * (V₀ : ℂ) ^ (1 - s) * Complex.Gamma (s - 1) := by
    dsimp only [g2]
    rw [integral_const_mul, integral_mellin_exp hV hs_one, show -(s - 1) = 1 - s by ring,
      mul_assoc]
  have hint3 : (∫ t in Set.Ioi (0 : ℝ), g3 t) = zeta4DualRemMellin τ V₀ s :=
    (zeta4DualRemMellin_def τ V₀ s).symm
  rw [hint1, hint2, hint3, mul_add, mul_add,
    show (Complex.Gamma s)⁻¹ * (-((Real.sqrt (τ.im / (4 * Real.pi)) : ℝ) : ℂ) *
      (V₀ : ℂ) ^ ((1 / 2 : ℂ) - s) * Complex.Gamma (s - 1 / 2)) =
      -((Real.sqrt (τ.im / (4 * Real.pi)) : ℝ) : ℂ) * (V₀ : ℂ) ^ ((1 / 2 : ℂ) - s) *
        ((Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1 / 2)) by ring,
    show (Complex.Gamma s)⁻¹ * (((1 / (4 * Real.pi) : ℝ) : ℂ) * (V₀ : ℂ) ^ (1 - s) *
      Complex.Gamma (s - 1)) =
      ((1 / (4 * Real.pi) : ℝ) : ℂ) * (V₀ : ℂ) ^ (1 - s) *
        ((Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1)) by ring,
    inv_gamma_mul_gamma_sub_one_eq_of_one_lt_re hs]

/-! ### Splitting `zetaPiece4` via Poisson summation in `n` -/

private lemma summable_zeta4_exp_real (τ : ℍ) {V₀ t : ℝ} (hV : 0 < V₀) (ht : 0 < t) :
    Summable fun p : ℤ × ℤ ↦
      if p.1 ≠ 0 ∧ p.2 ≠ 0 then Real.exp (-torusEigenvalue τ V₀ p.1 p.2 * t) else 0 :=
  (summable_heatKernelTheta hV.le ht).of_nonneg_of_le
    (fun p ↦ by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl])
    fun p ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]

private lemma summable_zeta4Cos_real (τ : ℍ) {t : ℝ} (ht : 0 < t) :
    Summable fun p : ℤ × ℤ ↦ if p.1 ≠ 0 ∧ p.2 ≠ 0 then
      Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) *
        Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t -
          (p.2 : ℝ) ^ 2 * τ.im / (4 * t)) else 0 := by
  have him : 0 < τ.im := τ.im_pos
  have h1 := summable_exp_neg_mul_sq (by positivity : 0 < 4 * Real.pi ^ 2 * τ.im * t)
  have h2 := summable_exp_neg_mul_sq (by positivity : 0 < τ.im / (4 * t))
  have hprod := h1.mul_of_nonneg h2 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  refine hprod.of_norm_bounded fun p ↦ ?_
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans_eq ?_
    congr 1; ring
  · rw [norm_zero]; positivity

private lemma zeta4_real_tsum_split (τ : ℍ) {V₀ t : ℝ} (hV : 0 < V₀) (ht : 0 < t) :
    (∑' p : ℤ × ℤ,
      if p.1 ≠ 0 ∧ p.2 ≠ 0 then Real.exp (-torusEigenvalue τ V₀ p.1 p.2 * t) else 0) =
      -(∑' m : ℤ, if m = 0 then (0 : ℝ) else Real.exp (-torusEigenvalue τ V₀ m 0 * t)) +
        Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) *
          (∑' m : ℤ, if m = 0 then (0 : ℝ) else
            Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t)) +
        Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) *
          ∑' p : ℤ × ℤ, if p.1 ≠ 0 ∧ p.2 ≠ 0 then
            Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) *
              Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t -
                (p.2 : ℝ) ^ 2 * τ.im / (4 * t)) else 0 := by
  have him : 0 < τ.im := τ.im_pos
  have hγ : 0 < paramGamma τ := paramGamma_pos τ
  have hγt : 0 < paramGamma τ * t := mul_pos hγ ht
  have hsqrt : 1 / Real.sqrt (paramGamma τ * t) = Real.sqrt (τ.im / (4 * Real.pi * t)) := by
    rw [paramGamma_def, one_div, ← Real.sqrt_inv, show (4 * Real.pi / τ.im * t)⁻¹ =
      τ.im / (4 * Real.pi * t) by field_simp [him.ne', Real.pi_ne_zero, ht.ne']]
  let termR : ℤ × ℤ → ℝ := fun p ↦
    if p.1 ≠ 0 ∧ p.2 ≠ 0 then Real.exp (-torusEigenvalue τ V₀ p.1 p.2 * t) else 0
  have hsum_R : Summable termR := summable_zeta4_exp_real τ hV ht
  let A : ℤ → ℝ := fun m ↦ if m = 0 then 0 else Real.exp (-torusEigenvalue τ V₀ m 0 * t)
  let B : ℤ → ℝ := fun m ↦
    Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) *
      (if m = 0 then 0 else Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t))
  let hcos2D : ℤ × ℤ → ℝ := fun p ↦ if p.1 ≠ 0 ∧ p.2 ≠ 0 then
    Real.cos (2 * Real.pi * (p.2 : ℝ) * (p.1 : ℝ) * τ.re) *
      Real.exp (-4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im * t - (p.2 : ℝ) ^ 2 * τ.im / (4 * t))
    else 0
  let C : ℤ → ℝ := fun m ↦
    Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) * ∑' k : ℤ, hcos2D (m, k)
  have hA_sum : Summable A :=
    summable_ite_zero_of_nonneg
      ((summable_heatKernelTheta hV.le ht).comp_injective
        (fun m₁ m₂ (h : (m₁, (0 : ℤ)) = (m₂, (0 : ℤ))) ↦ (Prod.ext_iff.mp h).1))
      (fun _ ↦ (Real.exp_pos _).le) 0
  have hB_sum : Summable B :=
    (summable_ite_zero_of_nonneg
      ((summable_exp_neg_mul_sq (by positivity : 0 < 4 * Real.pi ^ 2 * τ.im * t)).congr
        fun m ↦ by congr 1; ring)
      (fun _ ↦ (Real.exp_pos _).le) 0).mul_left _
  have hcos_sum : Summable hcos2D := summable_zeta4Cos_real τ ht
  have hC_sum : Summable C := hcos_sum.prod.mul_left _
  have hm_eq : ∀ m : ℤ, (∑' n : ℤ, termR (m, n)) = -A m + B m + C m := by
    intro m
    by_cases hm : m = 0
    · simp [termR, A, B, C, hcos2D, hm]
    · have hterm_m : (∑' n : ℤ, termR (m, n)) =
          ∑' n : ℤ, if n = 0 then (0 : ℝ) else Real.exp (-torusEigenvalue τ V₀ m n * t) := by
        refine tsum_congr fun n ↦ ?_
        by_cases hn : n = 0
        · simp [termR, hm, hn]
        · simp [termR, hm, hn]
      have hsum_n : Summable fun n : ℤ ↦ Real.exp (-torusEigenvalue τ V₀ m n * t) :=
        (summable_heatKernelTheta hV.le ht).comp_injective
          (fun n₁ n₂ (h : (m, n₁) = (m, n₂)) ↦ (Prod.ext_iff.mp h).2)
      have hsub_n : (∑' n : ℤ, if n = 0 then (0 : ℝ) else
          Real.exp (-torusEigenvalue τ V₀ m n * t)) =
          (∑' n : ℤ, Real.exp (-torusEigenvalue τ V₀ m n * t)) -
            Real.exp (-torusEigenvalue τ V₀ m 0 * t) := by
        linarith [hsum_n.tsum_eq_add_tsum_ite 0]
      have hexp_mn : ∀ n : ℤ, Real.exp (-torusEigenvalue τ V₀ m n * t) =
          (Real.exp (-V₀ * t) * Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t)) *
            Real.exp (-Real.pi * (paramGamma τ * t) * ((n : ℝ) + (-(m : ℝ) * τ.re)) ^ 2) := by
        intro n
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [torusEigenvalue_eq_quadFormA, quadFormA_def, paramGamma_def]
        field_simp [him.ne']
        ring
      have hps_n := tsum_exp_neg_pi_mul_add_sq hγt (-(m : ℝ) * τ.re)
      have hsum_dual := summable_cos_mul_exp_neg_pi_sq_div hγt (-(m : ℝ) * τ.re)
      have hdual_split : (∑' k : ℤ, Real.cos (2 * Real.pi * (k : ℝ) * (-(m : ℝ) * τ.re)) *
            Real.exp (-Real.pi * (k : ℝ) ^ 2 / (paramGamma τ * t))) =
          1 + ∑' k : ℤ, if k = 0 then (0 : ℝ) else
            Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) * τ.re) *
              Real.exp (-(k : ℝ) ^ 2 * τ.im / (4 * t)) := by
        have h0 := hsum_dual.tsum_eq_add_tsum_ite 0
        simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, zero_mul, Real.cos_zero, zero_div, Real.exp_zero, mul_one] at h0
        rw [h0]; congr 1
        refine tsum_congr fun k ↦ ?_
        by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          rw [show 2 * Real.pi * (k : ℝ) * (-(m : ℝ) * τ.re) =
              -(2 * Real.pi * (k : ℝ) * (m : ℝ) * τ.re) by ring, Real.cos_neg, paramGamma_def]
          congr 2; field_simp [him.ne', Real.pi_ne_zero, ht.ne']
      have hfull_n : (∑' n : ℤ, Real.exp (-torusEigenvalue τ V₀ m n * t)) =
          Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) *
            Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t) *
            (1 + ∑' k : ℤ, if k = 0 then (0 : ℝ) else
              Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) * τ.re) *
                Real.exp (-(k : ℝ) ^ 2 * τ.im / (4 * t))) := by
        simp_rw [hexp_mn]
        rw [tsum_mul_left, hps_n, hsqrt, hdual_split]
        ring
      have hC_m : C m =
          Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) *
            Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t) *
            ∑' k : ℤ, if k = 0 then (0 : ℝ) else
              Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) * τ.re) *
                Real.exp (-(k : ℝ) ^ 2 * τ.im / (4 * t)) := by
        dsimp only [C, hcos2D]
        have heq_k : (fun k : ℤ ↦ if m ≠ 0 ∧ k ≠ 0 then
            Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) * τ.re) *
              Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t - (k : ℝ) ^ 2 * τ.im / (4 * t))
            else 0) = fun k : ℤ ↦
              Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t) *
                (if k = 0 then (0 : ℝ) else
                  Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) * τ.re) *
                    Real.exp (-(k : ℝ) ^ 2 * τ.im / (4 * t))) := by
          ext k
          by_cases hk : k = 0
          · simp [hk]
          · simp only [hm, hk, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            rw [show -4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t - (k : ℝ) ^ 2 * τ.im / (4 * t) =
              -4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t + -(k : ℝ) ^ 2 * τ.im / (4 * t) by ring,
              Real.exp_add]
            ring
        rw [heq_k, tsum_mul_left]
        ring
      dsimp only [A, B]
      simp only [hm, ↓reduceIte]
      rw [hterm_m, hsub_n, hfull_n, hC_m]
      ring
  change ∑' p : ℤ × ℤ, termR p = _
  rw [hsum_R.tsum_prod]
  simp_rw [hm_eq]
  rw [((hA_sum.neg.add hB_sum).tsum_add hC_sum), (hA_sum.neg.tsum_add hB_sum), tsum_neg]
  have hB_tsum : ∑' m : ℤ, B m =
      Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) *
        ∑' m : ℤ, if m = 0 then (0 : ℝ) else
          Real.exp (-4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * τ.im * t) := by
    dsimp only [B]; exact tsum_mul_left
  have hC_tsum : ∑' m : ℤ, C m =
      Real.sqrt (τ.im / (4 * Real.pi * t)) * Real.exp (-V₀ * t) * ∑' p : ℤ × ℤ, hcos2D p := by
    dsimp only [C]; rw [tsum_mul_left, hcos_sum.tsum_prod]
  rw [hB_tsum, hC_tsum]

/-- Mellin splitting of `zetaPiece4 τ V₀ s` into `-zetaPiece2 τ V₀ s` plus the `k = 0` dual
Mellin integral and `zeta4CosMellin τ V₀ s` for `0 < V₀` and `1 < s.re`. -/
theorem zetaPiece4_eq_mellin_split {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) {s : ℂ} (hs : 1 < s.re) :
    zetaPiece4 τ V₀ s = -zetaPiece2 τ V₀ s + (Complex.Gamma s)⁻¹ *
      ((∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * zeta4ZeroDualKernel τ V₀ t) +
        zeta4CosMellin τ V₀ s) := by
  have hs0 : 0 < s.re := by linarith
  have hGne : Complex.Gamma s ≠ 0 := gamma_ne_zero_of_re_pos hs0
  let F : ℤ × ℤ → ℝ → ℂ := fun p t ↦
    if p.1 ≠ 0 ∧ p.2 ≠ 0 then
      (t : ℂ) ^ (s - 1) * (Real.exp (-(torusEigenvalue τ V₀ p.1 p.2) * t) : ℝ)
    else 0
  have hF_int : ∀ p : ℤ × ℤ, Integrable (F p) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro p
    by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
    · dsimp only [F]
      simp only [hp.1, hp.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact integrableOn_mellin_exp (torusEigenvalue_pos hV p.1 p.2) hs0
    · simp [F, hp]
  have hF_sum : Summable fun p : ℤ × ℤ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F p t‖ := by
    have hnorm : Summable fun p : ℤ × ℤ ↦
        (torusEigenvalue τ V₀ p.1 p.2) ^ (-s.re) * Real.Gamma s.re := by
      refine (((summable_torusEigenvalue_neg_cpow (τ := τ) hV hs).norm).mul_right
          (Real.Gamma s.re)).congr fun p ↦ ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (torusEigenvalue_pos hV p.1 p.2), Complex.neg_re]
    refine hnorm.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
    · dsimp only [F]
      simp only [hp.1, hp.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [integral_norm_mellin_exp (torusEigenvalue_pos hV p.1 p.2) hs0]
    · simp only [F, hp, ↓reduceIte, norm_zero, integral_zero]
      exact mul_nonneg (Real.rpow_nonneg (torusEigenvalue_pos hV p.1 p.2).le _)
        (Real.Gamma_pos_of_pos hs0).le
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hmodes : (∑' p : ℤ × ℤ, ∫ t in Set.Ioi (0 : ℝ), F p t) =
      zetaPiece4 τ V₀ s * Complex.Gamma s := by
    have heq : ∀ p : ℤ × ℤ, (∫ t in Set.Ioi (0 : ℝ), F p t) =
        (if p.1 ≠ 0 ∧ p.2 ≠ 0 then (torusEigenvalue τ V₀ p.1 p.2 : ℂ) ^ (-s) else 0) *
          Complex.Gamma s := by
      intro p
      by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
      · dsimp only [F]
        simp only [hp.1, hp.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        exact integral_mellin_exp (torusEigenvalue_pos hV p.1 p.2) hs0
      · simp [F, hp]
    simp_rw [heq, tsum_mul_right, zetaPiece4_def]
  let F2 : ℤ → ℝ → ℂ := fun m t ↦
    if m = 0 then 0 else (t : ℂ) ^ (s - 1) * (Real.exp (-(torusEigenvalue τ V₀ m 0) * t) : ℝ)
  have hF2_int : ∀ m : ℤ, Integrable (F2 m) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro m
    by_cases hm : m = 0
    · simp [F2, hm]
    · dsimp only [F2]; simp only [hm, ↓reduceIte]
      exact integrableOn_mellin_exp (torusEigenvalue_pos hV m 0) hs0
  have hF2_sum : Summable fun m : ℤ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F2 m t‖ := by
    have hnorm0 : Summable fun m : ℤ ↦
        (torusEigenvalue τ V₀ m 0) ^ (-s.re) * Real.Gamma s.re := by
      have h0 := (summable_torusEigenvalue_neg_cpow (τ := τ) hV hs).norm.comp_injective
        (fun m₁ m₂ (h : (m₁, (0 : ℤ)) = (m₂, (0 : ℤ))) ↦ (Prod.ext_iff.mp h).1)
      refine (h0.mul_right (Real.Gamma s.re)).congr fun m ↦ ?_
      change ‖(torusEigenvalue τ V₀ m 0 : ℂ) ^ (-s)‖ * Real.Gamma s.re = _
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (torusEigenvalue_pos hV m 0), Complex.neg_re]
    refine hnorm0.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    by_cases hm : m = 0
    · simp only [F2, hm, ↓reduceIte, norm_zero, integral_zero]
      exact mul_nonneg (Real.rpow_nonneg (torusEigenvalue_pos hV 0 0).le _)
        (Real.Gamma_pos_of_pos hs0).le
    · dsimp only [F2]; simp only [hm, ↓reduceIte,
        integral_norm_mellin_exp (torusEigenvalue_pos hV m 0) hs0]
      exact le_rfl
  let g2 : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) *
    ((∑' m : ℤ, if m = 0 then (0 : ℝ) else Real.exp (-torusEigenvalue τ V₀ m 0 * t) : ℝ) : ℂ)
  have hg2_ae : (fun t : ℝ ↦ ∑' m : ℤ, F2 m t) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hsum_m : Summable fun m : ℤ ↦
        if m = 0 then (0 : ℝ) else Real.exp (-torusEigenvalue τ V₀ m 0 * t) :=
      summable_ite_zero_of_nonneg
        ((summable_heatKernelTheta hV.le ht).comp_injective
          (fun m₁ m₂ (h : (m₁, (0 : ℤ)) = (m₂, (0 : ℤ))) ↦ (Prod.ext_iff.mp h).1))
        (fun _ ↦ (Real.exp_pos _).le) 0
    have heq_m : ∀ m : ℤ, F2 m t = (t : ℂ) ^ (s - 1) *
        ((if m = 0 then (0 : ℝ) else Real.exp (-torusEigenvalue τ V₀ m 0 * t) : ℝ) : ℂ) := by
      intro m; by_cases hm : m = 0
      · simp [F2, hm]
      · simp [F2, hm]
    have hsum_mc : Summable fun m : ℤ ↦
        ((if m = 0 then (0 : ℝ) else Real.exp (-torusEigenvalue τ V₀ m 0 * t) : ℝ) : ℂ) :=
      Complex.ofRealCLM.summable hsum_m
    simp_rw [heq_m, hsum_mc.tsum_mul_left, ← Complex.ofReal_tsum]
    rfl
  have hg2_int : IntegrableOn g2 (Set.Ioi (0 : ℝ)) := by
    have hmeas : AEStronglyMeasurable g2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine (measurable_ofReal_cpow (s - 1)).mul ?_
      refine (Complex.continuous_ofReal.measurable.comp ?_).aestronglyMeasurable
      exact Measurable.tsum fun m ↦ by
        by_cases hm : m = 0
        · simp [hm]
        · simp only [hm, ↓reduceIte]; fun_prop
    have hfin : HasFiniteIntegral g2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
      rw [HasFiniteIntegral]
      have h_ae : (fun t : ℝ ↦ ‖g2 t‖ₑ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
          fun t : ℝ ↦ ∑' m : ℤ, ‖F2 m t‖ₑ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hsum_m : Summable fun m : ℤ ↦
            if m = 0 then (0 : ℝ) else Real.exp (-torusEigenvalue τ V₀ m 0 * t) :=
          summable_ite_zero_of_nonneg
            ((summable_heatKernelTheta hV.le ht).comp_injective
              (fun m₁ m₂ (h : (m₁, (0 : ℤ)) = (m₂, (0 : ℤ))) ↦ (Prod.ext_iff.mp h).1))
            (fun _ ↦ (Real.exp_pos _).le) 0
        have hnonneg : 0 ≤ ∑' m : ℤ,
            if m = 0 then (0 : ℝ) else Real.exp (-torusEigenvalue τ V₀ m 0 * t) :=
          tsum_nonneg fun m ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]
        have hen : ∀ r : ℝ, ‖(r : ℂ)‖ₑ = ‖r‖ₑ := fun r ↦ by
          simp only [eNorm_eq_nnNorm, Complex.nnNorm_real]
        dsimp only [g2]
        rw [eNorm_mul, hen, Real.eNorm_eq_ofReal hnonneg,
          ENNReal.ofReal_tsum_of_nonneg
            (fun m ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]) hsum_m,
          ← ENNReal.tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        by_cases hm : m = 0
        · simp [F2, hm]
        · dsimp only [F2]; simp only [hm, ↓reduceIte]
          rw [eNorm_mul, hen, Real.eNorm_eq_ofReal (Real.exp_pos _).le]
      rw [lintegral_congr_ae h_ae, lintegral_tsum fun m ↦ (hF2_int m).aestronglyMeasurable.eNorm]
      have hl_eq : ∀ m : ℤ,
          ∫⁻ t in Set.Ioi (0 : ℝ), ‖F2 m t‖ₑ = ‖∫ t in Set.Ioi (0 : ℝ), ‖F2 m t‖‖ₑ := fun m ↦ by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF2_int m),
          Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp_rw [hl_eq]
      have hne : ∑' m : ℤ, ‖∫ t in Set.Ioi (0 : ℝ), ‖F2 m t‖‖ₑ ≠ ⊤ := by
        dsimp [eNorm]
        exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hF2_sum.abs
      exact lt_top_iff_ne_top.mpr hne
    exact ⟨hmeas, hfin⟩
  have hg2_val : (∫ t in Set.Ioi (0 : ℝ), g2 t) = zetaPiece2 τ V₀ s * Complex.Gamma s := by
    rw [← integral_congr_ae hg2_ae, ← integral_tsum_of_summable_integral_norm hF2_int hF2_sum]
    have heq : ∀ m : ℤ, (∫ t in Set.Ioi (0 : ℝ), F2 m t) =
        (if m = 0 then (0 : ℂ) else (torusEigenvalue τ V₀ m 0 : ℂ) ^ (-s)) * Complex.Gamma s := by
      intro m
      by_cases hm : m = 0
      · simp [F2, hm]
      · dsimp only [F2]; simp only [hm, ↓reduceIte]
        exact integral_mellin_exp (torusEigenvalue_pos hV m 0) hs0
    simp_rw [heq, tsum_mul_right, zetaPiece2_def]
  have h_ae : (fun t : ℝ ↦ ∑' p : ℤ × ℤ, F p t) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ -g2 t + (t : ℂ) ^ (s - 1) * zeta4ZeroDualKernel τ V₀ t +
        (t : ℂ) ^ (s - 1) * zeta4CosKernel τ V₀ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hsum_R : Summable fun p : ℤ × ℤ ↦
        if p.1 ≠ 0 ∧ p.2 ≠ 0 then Real.exp (-torusEigenvalue τ V₀ p.1 p.2 * t) else 0 :=
      summable_zeta4_exp_real τ hV ht
    have heq_p : ∀ p : ℤ × ℤ, F p t = (t : ℂ) ^ (s - 1) *
        ((if p.1 ≠ 0 ∧ p.2 ≠ 0 then Real.exp (-torusEigenvalue τ V₀ p.1 p.2 * t) else 0 :
          ℝ) : ℂ) := by
      intro p; by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0
      · dsimp only [F]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim, ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
      · simp [F, hp]
    have hsum_Rc : Summable fun p : ℤ × ℤ ↦
        ((if p.1 ≠ 0 ∧ p.2 ≠ 0 then Real.exp (-torusEigenvalue τ V₀ p.1 p.2 * t) else 0 : ℝ) : ℂ) :=
      Complex.ofRealCLM.summable hsum_R
    simp_rw [heq_p, hsum_Rc.tsum_mul_left, ← Complex.ofReal_tsum, zeta4_real_tsum_split τ hV ht]
    dsimp only [g2]
    rw [zeta4ZeroDualKernel_def, zeta4CosKernel_def]
    push_cast
    ring
  have hg3_int : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * zeta4ZeroDualKernel τ V₀ t)
      (Set.Ioi 0) := integrableOn_zeta4ZeroDual hV hs
  have hg4_int : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * zeta4CosKernel τ V₀ t)
      (Set.Ioi 0) := integrableOn_zeta4CosMellin τ hV s
  rw [integral_congr_ae h_ae,
    integral_add (f := fun t ↦ -g2 t + (t : ℂ) ^ (s - 1) * zeta4ZeroDualKernel τ V₀ t)
      (hg2_int.neg.add hg3_int) hg4_int,
    integral_add (f := fun t ↦ -g2 t) (g := fun t ↦ (t : ℂ) ^ (s - 1) * zeta4ZeroDualKernel τ V₀ t)
      hg2_int.neg hg3_int,
    integral_neg, hg2_val, ← zeta4CosMellin_def] at hswap
  rw [hmodes] at hswap
  have hmul := congrArg ((Complex.Gamma s)⁻¹ * ·) hswap
  rw [← mul_assoc, mul_comm (Complex.Gamma s)⁻¹, mul_assoc, inv_mul_cancel₀ hGne,
    mul_one] at hmul
  rw [hmul]
  have hc :
      (Complex.Gamma s)⁻¹ * -(zetaPiece2 τ V₀ s * Complex.Gamma s) = -zetaPiece2 τ V₀ s := by
    rw [mul_neg, ← mul_assoc, mul_comm (Complex.Gamma s)⁻¹, mul_assoc, inv_mul_cancel₀ hGne,
      mul_one]
  rw [mul_add, mul_add, hc]
  ring

/-! ### Value and summability of `zeta4DualRemMellin` at `s = 0` -/

/-- Summability of the `s = 0` modified Bessel-`K₁` series in `zeta4DualRemMellin_zero_eq`. -/
theorem summable_zeta4DualRemMellin_zero (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    Summable fun k : ℕ ↦
      Real.sqrt (τ.im * V₀) / (Real.pi * ((k + 1 : ℕ) : ℝ)) *
        Real.besselK 1 (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ / τ.im)) := by
  have him : 0 < τ.im := τ.im_pos
  have hbase : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hshift : Summable fun k : ℕ ↦ (τ.im / Real.pi) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).mpr hbase).mul_left (τ.im / Real.pi)
  refine hshift.of_nonneg_of_le (fun k ↦ by
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hz : 0 < ((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ / τ.im) := by positivity
    exact mul_nonneg (by positivity) (Real.besselK_pos 1 hz).le) (fun k ↦ ?_)
  have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hz : 0 < ((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ / τ.im) := by positivity
  have hK : Real.besselK 1 (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ / τ.im)) ≤
      (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ / τ.im))⁻¹ := by
    rw [← one_div, le_div_iff₀' hz]
    exact mul_besselK_one_le_one hz
  have hsqrt_div : Real.sqrt (τ.im * V₀) / Real.sqrt (V₀ / τ.im) = τ.im := by
    rw [Real.sqrt_mul him.le, Real.sqrt_div hV.le]
    field_simp [(Real.sqrt_pos.mpr hV).ne', (Real.sqrt_pos.mpr him).ne']
    exact Real.sq_sqrt him.le
  calc Real.sqrt (τ.im * V₀) / (Real.pi * ((k + 1 : ℕ) : ℝ)) *
        Real.besselK 1 (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ / τ.im))
      ≤ Real.sqrt (τ.im * V₀) / (Real.pi * ((k + 1 : ℕ) : ℝ)) *
          (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ / τ.im))⁻¹ :=
        mul_le_mul_of_nonneg_left hK (by positivity)
    _ = (Real.sqrt (τ.im * V₀) / Real.sqrt (V₀ / τ.im)) /
          (Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
    _ = (τ.im / Real.pi) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by rw [hsqrt_div]; ring

/-- Closed form of `zeta4DualRemMellin τ V₀ 0` as a modified Bessel-`K₁` series. -/
theorem zeta4DualRemMellin_zero_eq (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    zeta4DualRemMellin τ V₀ 0 =
      ((2 * ∑' k : ℕ, Real.sqrt (τ.im * V₀) / (Real.pi * ((k + 1 : ℕ) : ℝ)) *
        Real.besselK 1 (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ / τ.im)) : ℝ) : ℂ) := by
  have him : 0 < τ.im := τ.im_pos
  let f : ℤ → ℝ → ℂ := fun k t ↦
    if k = 0 then 0 else
      ((1 / (4 * Real.pi) : ℝ) : ℂ) * ((t : ℂ) ^ (((-1 : ℝ) : ℂ) - 1) *
        (Real.exp (-((k : ℝ) ^ 2 / (4 * τ.im)) / t - V₀ * t) : ℂ))
  have hf_int : ∀ k : ℤ, Integrable (f k) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro k
    by_cases hk : k = 0
    · simp [f, hk]
    · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hβ : 0 < (k : ℝ) ^ 2 / (4 * τ.im) := by positivity
      have hreal := (integrableOn_rpow_mul_exp_neg_div_sub_mul (-1) hV hβ).const_mul
        (1 / (4 * Real.pi))
      refine IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hreal)
        (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      dsimp only [f]; simp only [hk, ↓reduceIte, Complex.ofRealCLM_apply]
      have hs1 : ((-1 : ℝ) : ℂ) - 1 = ((-1 - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hs1, ← Complex.ofReal_cpow ht.le]; push_cast; ring
  have hF_sum : Summable fun k : ℤ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖f k t‖ := by
    let G : ℤ → ℝ → ℝ := fun k t ↦
      if k = 0 then 0 else
        1 / (4 * Real.pi) * (t ^ ((-1 : ℝ) - 1) *
          Real.exp (-((k : ℝ) ^ 2 / (4 * τ.im)) / t - V₀ * t))
    have hG_eq : ∀ k : ℤ, ∀ t ∈ Set.Ioi (0 : ℝ), ‖f k t‖ = G k t := by
      intro k t (ht : 0 < t)
      by_cases hk : k = 0
      · simp [f, G, hk]
      · dsimp only [f, G]; simp only [hk, ↓reduceIte]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.ofReal_re,
          Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hlint : ∫⁻ t in Set.Ioi (0 : ℝ), ∑' k : ℤ, ‖f k t‖ₑ ≠ ⊤ := by
      have h_ae : (fun t : ℝ ↦ ∑' k : ℤ, ‖f k t‖ₑ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
          fun t : ℝ ↦ ‖(t : ℂ) ^ ((0 : ℂ) - 1) * zeta4DualRemKernel τ V₀ t‖ₑ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hpos_t : ∀ k : ℤ, 0 ≤ G k t := fun k ↦ by
          by_cases hk : k = 0
          · simp [G, hk]
          · dsimp [G]; simp only [hk, ↓reduceIte]; positivity
        have hsum_k : Summable fun k : ℤ ↦ G k t := by
          have h0 := (summable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * τ.im * t))).mul_left
            (1 / (4 * Real.pi * t) * Real.exp (-V₀ * t) * t ^ (-1 : ℝ))
          refine (summable_ite_zero_of_nonneg h0 (fun _ ↦ by positivity) 0).congr fun k ↦ ?_
          by_cases hk : k = 0
          · simp [G, hk]
          · dsimp [G]; simp only [hk, ↓reduceIte]
            have htp : t ^ ((-1 : ℝ) - 1) = t ^ (-1 : ℝ) * t⁻¹ := by
              rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv]
            have hexp : Real.exp (-((k : ℝ) ^ 2 / (4 * τ.im)) / t - V₀ * t) =
                Real.exp (-V₀ * t) * Real.exp (-(1 / (4 * τ.im * t)) * (k : ℝ) ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [htp, hexp]; ring
        have htsum_eq : ∑' k : ℤ, G k t =
            ‖(t : ℂ) ^ ((0 : ℂ) - 1) * zeta4DualRemKernel τ V₀ t‖ := by
          have h1 : (∑' k : ℤ, G k t) = t ^ (-1 : ℝ) *
              (1 / (4 * Real.pi * t) * Real.exp (-V₀ * t) *
                ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t))) := by
            rw [← mul_assoc (t ^ (-1 : ℝ)), ← tsum_mul_left]
            refine tsum_congr fun k ↦ ?_
            by_cases hk : k = 0
            · simp [G, hk]
            · dsimp [G]; simp only [hk, ↓reduceIte]
              have htp : t ^ ((-1 : ℝ) - 1) = t ^ (-1 : ℝ) * t⁻¹ := by
                rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv]
              have hexp : Real.exp (-((k : ℝ) ^ 2 / (4 * τ.im)) / t - V₀ * t) =
                  Real.exp (-V₀ * t) * Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [htp, hexp]; ring
          rw [h1, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
            Complex.zero_re, Complex.one_re, zero_sub, zeta4DualRemKernel_def, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
              (tsum_nonneg fun k ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]))]
        have hcongr_e : (fun k : ℤ ↦ ‖f k t‖ₑ) = fun k : ℤ ↦ ENNReal.ofReal (G k t) := by
          ext k; rw [← ofReal_norm, hG_eq k t ht]
        rw [hcongr_e, ← ENNReal.ofReal_tsum_of_nonneg hpos_t hsum_k, htsum_eq, ofReal_norm]
      have hlint_tot : ∫⁻ t in Set.Ioi (0 : ℝ),
          ‖(t : ℂ) ^ ((0 : ℂ) - 1) * zeta4DualRemKernel τ V₀ t‖ₑ < ⊤ :=
        (integrableOn_zeta4DualRemMellin τ hV 0).2
      rw [← lintegral_congr_ae h_ae] at hlint_tot
      exact hlint_tot.ne
    have htsum_lint : ∑' k : ℤ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f k t‖ₑ ≠ ⊤ := by
      rw [← lintegral_tsum fun k ↦ (hf_int k).aestronglyMeasurable.eNorm]
      exact hlint
    have hl_eq : ∀ k : ℤ,
        ∫⁻ t in Set.Ioi (0 : ℝ), ‖f k t‖ₑ = ‖∫ t in Set.Ioi (0 : ℝ), ‖f k t‖‖ₑ := fun k ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf_int k),
        Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [hl_eq] at htsum_lint
    refine (NNReal.summable_coe.mpr
      (ENNReal.tsum_coe_ne_top_iff_summable.mp htsum_lint)).congr fun k ↦ ?_
    exact Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
  have hswap := integral_tsum_of_summable_integral_norm hf_int hF_sum
  have h_ae : (fun t : ℝ ↦ ∑' k : ℤ, f k t) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ (t : ℂ) ^ ((0 : ℂ) - 1) * zeta4DualRemKernel τ V₀ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have heq_f : ∀ k : ℤ, f k t =
        (((t ^ (-1 : ℝ) * (1 / (4 * Real.pi * t) * Real.exp (-V₀ * t))) *
          (if k = 0 then (0 : ℝ) else Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t))) : ℝ) : ℂ) := by
      intro k
      by_cases hk : k = 0
      · simp [f, hk]
      · dsimp only [f]; simp only [hk, ↓reduceIte]
        have hs1 : ((-1 : ℝ) : ℂ) - 1 = ((-1 - 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hs1, ← Complex.ofReal_cpow ht.le]
        have hreal : 1 / (4 * Real.pi) * (t ^ ((-1 : ℝ) - 1) *
            Real.exp (-((k : ℝ) ^ 2 / (4 * τ.im)) / t - V₀ * t)) =
            t ^ (-1 : ℝ) * (1 / (4 * Real.pi * t) * Real.exp (-V₀ * t)) *
              Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) := by
          have htp : t ^ ((-1 : ℝ) - 1) = t ^ (-1 : ℝ) * t⁻¹ := by
            rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv]
          have hexp : Real.exp (-((k : ℝ) ^ 2 / (4 * τ.im)) / t - V₀ * t) =
              Real.exp (-V₀ * t) * Real.exp (-(k : ℝ) ^ 2 / (4 * τ.im * t)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [htp, hexp]; ring
        have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
        rw [Complex.ofReal_mul, Complex.ofReal_mul] at hc
        exact hc
    simp_rw [heq_f, ← Complex.ofReal_tsum, tsum_mul_left, zeta4DualRemKernel_def]
    have hsc : (t : ℂ) ^ ((0 : ℂ) - 1) = ((t ^ (-1 : ℝ) : ℝ) : ℂ) := by
      have hs1 : (0 : ℂ) - 1 = ((-1 : ℝ) : ℂ) := by simp
      rw [hs1, ← Complex.ofReal_cpow ht.le]
    rw [hsc, ← Complex.ofReal_mul]; congr 1; ring
  let g : ℤ → ℝ := fun k ↦
    Real.sqrt (τ.im * V₀) / (Real.pi * |(k : ℝ)|) *
      Real.besselK 1 (|(k : ℝ)| * Real.sqrt (V₀ / τ.im))
  have heval : ∀ k : ℤ, (∫ t in Set.Ioi (0 : ℝ), f k t) =
      ((if k = 0 then (0 : ℝ) else g k : ℝ) : ℂ) := by
    intro k
    by_cases hk : k = 0
    · simp [f, hk]
    · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hβ : 0 < (k : ℝ) ^ 2 / (4 * τ.im) := by positivity
      dsimp only [f]; simp only [hk, ↓reduceIte]
      rw [integral_const_mul,
        integral_cpow_mul_exp_neg_div_sub_mul (-1) V₀ ((k : ℝ) ^ 2 / (4 * τ.im)) hV hβ,
        ← Complex.ofReal_mul]
      congr 1
      have harg : 2 * Real.sqrt ((k : ℝ) ^ 2 / (4 * τ.im) * V₀) =
          |(k : ℝ)| * Real.sqrt (V₀ / τ.im) := by
        rw [show (k : ℝ) ^ 2 / (4 * τ.im) * V₀ = ((k : ℝ) / 2) ^ 2 * (V₀ / τ.im) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      have hpref : 1 / (4 * Real.pi) * (2 * ((k : ℝ) ^ 2 / (4 * τ.im) / V₀) ^ ((-1 : ℝ) / 2)) =
          Real.sqrt (τ.im * V₀) / (Real.pi * |(k : ℝ)|) := by
        have hpos : 0 < 1 / (4 * Real.pi) *
            (2 * ((k : ℝ) ^ 2 / (4 * τ.im) / V₀) ^ ((-1 : ℝ) / 2)) := by positivity
        apply (sq_eq_sq₀ hpos.le (by positivity)).mp
        have hsq_pow : (((k : ℝ) ^ 2 / (4 * τ.im) / V₀) ^ ((-1 : ℝ) / 2)) ^ 2 =
            ((k : ℝ) ^ 2 / (4 * τ.im) / V₀) ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          norm_num
        simp only [mul_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ τ.im * V₀), sq_abs,
          hsq_pow, Real.rpow_neg_one]
        field_simp [Real.pi_ne_zero, hk', him.ne', hV.ne']
        ring
      rw [Real.besselK_neg_left, harg]
      dsimp only [g]
      rw [← hpref]; ring
  rw [zeta4DualRemMellin_def, ← integral_congr_ae h_ae, ← hswap]
  simp_rw [heval]
  rw [← Complex.ofReal_tsum]
  congr 1
  have hsum_nat := summable_zeta4DualRemMellin_zero τ hV
  have hsum_g : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hpos_g : Summable fun n : ℕ ↦ g (n : ℤ) := by
      rw [← summable_nat_add_iff 1]
      exact hsum_nat.congr fun n ↦ by
        dsimp only [g]; push_cast
        rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hneg_g : Summable fun n : ℕ ↦ g (-(n : ℤ)) :=
      hpos_g.congr fun n ↦ by dsimp only [g]; simp [abs_neg]
    exact ⟨hpos_g, hneg_g⟩
  rw [tsum_ite_zero_even_real hsum_g (fun k ↦ by
    dsimp only [g]
    by_cases hk : k = 0
    · simp [hk]
    · have hz : 0 < |(k : ℝ)| * Real.sqrt (V₀ / τ.im) := by
        have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
        positivity
      exact mul_nonneg (by positivity) (Real.besselK_pos 1 hz).le)
    (fun k ↦ by dsimp only [g]; simp [abs_neg])]
  congr 1; refine tsum_congr fun k ↦ ?_
  dsimp only [g]; push_cast
  rw [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]

end Papers.arxiv_1302_4497
