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

import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# One-Dimensional Spectral Zeta Function and Analytic Continuation

Section 2 of Jimenez and Vanegas, *Calculation of the determinant in the Wheeler-De Witt equation*:
the one-dimensional lattice zeta series `oneDimZeta`, identification of `zetaPiece2` and
`zetaPiece3`, the dual Mellin transform `oneDimDualMellin`, modified Bessel-`K` series
expansion, analytic continuation `oneDimZetaCont`, and exact evaluation and derivative at `s = 0`
under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology
open scoped UpperHalfPlane

namespace Papers.arxiv_1302_4497

/-! ### One-dimensional lattice zeta series -/

/-- One-dimensional lattice zeta series `∑'_{m ≠ 0} (π a m² + V₀) ^ (-s)`. -/
noncomputable def oneDimZeta (a V₀ : ℝ) (s : ℂ) : ℂ :=
  ∑' m : ℤ, if m = 0 then (0 : ℂ) else ((Real.pi * a * (m : ℝ) ^ 2 + V₀ : ℝ) : ℂ) ^ (-s)

theorem oneDimZeta_def (a V₀ : ℝ) (s : ℂ) :
    oneDimZeta a V₀ s =
      ∑' m : ℤ, if m = 0 then (0 : ℂ) else ((Real.pi * a * (m : ℝ) ^ 2 + V₀ : ℝ) : ℂ) ^ (-s) := by
  rw [oneDimZeta]

/-- Summability of the one-dimensional lattice zeta series for `0 < a`, `0 < V₀`, and
`1 / 2 < s.re`. -/
theorem summable_oneDimZeta {a V₀ : ℝ} (ha : 0 < a) (hV : 0 < V₀) {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable fun m : ℤ ↦
      if m = 0 then (0 : ℂ) else ((Real.pi * a * (m : ℝ) ^ 2 + V₀ : ℝ) : ℂ) ^ (-s) := by
  have hdom : Summable fun m : ℤ ↦ (Real.pi * a) ^ (-s.re) * |(m : ℝ)| ^ (-(2 * s.re)) :=
    (Real.summable_abs_int_rpow (by linarith)).mul_left _
  refine hdom.of_norm_bounded_eventually ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset fun m hm ↦ ?_
  simp only [Set.mem_singleton_iff] at hm ⊢
  by_contra hne
  apply hm
  have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
  have hpos : 0 < Real.pi * a * (m : ℝ) ^ 2 + V₀ := by positivity
  rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
    Complex.neg_re]
  have hle : Real.pi * a * |(m : ℝ)| ^ 2 ≤ Real.pi * a * (m : ℝ) ^ 2 + V₀ := by
    rw [sq_abs]; linarith
  calc (Real.pi * a * (m : ℝ) ^ 2 + V₀) ^ (-s.re)
      ≤ (Real.pi * a * |(m : ℝ)| ^ 2) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    _ = (Real.pi * a) ^ (-s.re) * (|(m : ℝ)| ^ (2 : ℝ)) ^ (-s.re) := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.rpow_two]
    _ = (Real.pi * a) ^ (-s.re) * |(m : ℝ)| ^ (-(2 * s.re)) := by
        rw [← Real.rpow_mul (abs_nonneg _)]; ring_nf

/-- Identification `zetaPiece2 τ V₀ s = oneDimZeta (paramAlpha τ) V₀ s`. -/
theorem zetaPiece2_eq_oneDimZeta (τ : ℍ) (V₀ : ℝ) (s : ℂ) :
    zetaPiece2 τ V₀ s = oneDimZeta (paramAlpha τ) V₀ s := by
  rw [zetaPiece2_def, oneDimZeta_def]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    rw [torusEigenvalue_def, paramAlpha_def, Int.cast_zero]
    have hnorm : ‖(0 : ℂ) - (m : ℂ) * (τ : ℂ)‖ ^ 2 = (m : ℝ) ^ 2 * ‖(τ : ℂ)‖ ^ 2 := by
      rw [zero_sub, norm_neg, norm_mul, mul_pow, Complex.norm_intCast, sq_abs]
    rw [hnorm]
    congr 2; ring

/-- Identification `zetaPiece3 τ V₀ s = oneDimZeta (paramGamma τ) V₀ s`. -/
theorem zetaPiece3_eq_oneDimZeta (τ : ℍ) (V₀ : ℝ) (s : ℂ) :
    zetaPiece3 τ V₀ s = oneDimZeta (paramGamma τ) V₀ s := by
  rw [zetaPiece3_def, oneDimZeta_def]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    rw [torusEigenvalue_def, paramGamma_def, Int.cast_zero]
    have hnorm : ‖(n : ℂ) - (0 : ℂ) * (τ : ℂ)‖ ^ 2 = (n : ℝ) ^ 2 := by
      rw [zero_mul, sub_zero, Complex.norm_intCast, sq_abs]
    rw [hnorm]
    congr 2; ring

/-! ### Dual kernel and Mellin transform -/

/-- Dual Poisson heat-kernel remainder `(a t)^(-1/2) e^{-V₀ t} ∑'_{k ≠ 0} e^{-π k² / (a t)}`. -/
noncomputable def oneDimDualKernel (a V₀ t : ℝ) : ℂ :=
  ((1 / Real.sqrt (a * t) * Real.exp (-V₀ * t) *
    ∑' k : ℤ,
      if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) : ℝ) : ℂ)

theorem oneDimDualKernel_def (a V₀ t : ℝ) :
    oneDimDualKernel a V₀ t =
      ((1 / Real.sqrt (a * t) * Real.exp (-V₀ * t) *
        ∑' k : ℤ, if k = 0 then (0 : ℝ) else
          Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) : ℝ) : ℂ) := by
  rw [oneDimDualKernel]

/-- Mellin transform of `oneDimDualKernel a V₀`. -/
noncomputable def oneDimDualMellin (a V₀ : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * oneDimDualKernel a V₀ t

theorem oneDimDualMellin_def (a V₀ : ℝ) (s : ℂ) :
    oneDimDualMellin a V₀ s =
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * oneDimDualKernel a V₀ t := by
  rw [oneDimDualMellin]

private lemma oneDimDualKernel_decay {a V₀ : ℝ} (ha : 0 < a) (hV : 0 < V₀) :
    ∃ C c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖oneDimDualKernel a V₀ t‖ ≤ C * Real.exp (-c₀ / t)) ∧
      (∀ t ∈ Set.Ioi (1 : ℝ), ‖oneDimDualKernel a V₀ t‖ ≤ C * Real.exp (-c₁ * t)) := by
  obtain ⟨C₀, _hC₀, hIoc⟩ := one_div_sqrt_mul_tsum_exp_le_Ioc ha
  let C₁ : ℝ := 1 + 2 / (1 - Real.exp (-Real.pi * a))
  have hpi : 0 < Real.pi * a := mul_pos Real.pi_pos ha
  have h1m : 0 < 1 - Real.exp (-Real.pi * a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨max C₀ C₁, Real.pi / (2 * a), V₀, by positivity, hV, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hnonneg : 0 ≤ 1 / Real.sqrt (a * t) * Real.exp (-V₀ * t) *
        ∑' k : ℤ,
          if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) := by
      refine mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (tsum_nonneg fun k ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
    rw [oneDimDualKernel_def, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    have hexp : Real.exp (-V₀ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    calc 1 / Real.sqrt (a * t) * Real.exp (-V₀ * t) *
          (∑' k : ℤ,
            if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)))
        ≤ 1 * (1 / Real.sqrt (a * t) *
            ∑' k : ℤ, if k = 0 then (0 : ℝ) else
              Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t))) := by
          rw [mul_comm (1 / Real.sqrt (a * t)), mul_assoc]
          have hsum_nonneg : 0 ≤ 1 / Real.sqrt (a * t) *
              ∑' k : ℤ, if k = 0 then (0 : ℝ) else
                Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) :=
            mul_nonneg (by positivity)
              (tsum_nonneg fun k ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
          exact mul_le_mul_of_nonneg_right hexp hsum_nonneg
      _ ≤ C₀ * Real.exp (-(Real.pi / (2 * a)) / t) := by rw [one_mul]; exact hIoc t ht
      _ ≤ max C₀ C₁ * Real.exp (-(Real.pi / (2 * a)) / t) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hnonneg : 0 ≤ 1 / Real.sqrt (a * t) * Real.exp (-V₀ * t) *
        ∑' k : ℤ,
          if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) := by
      refine mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (tsum_nonneg fun k ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
    rw [oneDimDualKernel_def, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    calc 1 / Real.sqrt (a * t) * Real.exp (-V₀ * t) *
          (∑' k : ℤ,
            if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)))
        = (1 / Real.sqrt (a * t) *
            ∑' k : ℤ, if k = 0 then (0 : ℝ) else
              Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t))) * Real.exp (-V₀ * t) := by ring
      _ ≤ C₁ * Real.exp (-V₀ * t) :=
          mul_le_mul_of_nonneg_right (one_div_sqrt_mul_tsum_exp_le_Ioi ha ht) (Real.exp_pos _).le
      _ ≤ max C₀ C₁ * Real.exp (-V₀ * t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma measurable_oneDimDualKernel (a V₀ : ℝ) :
    Measurable (oneDimDualKernel a V₀) := by
  have heq : oneDimDualKernel a V₀ = fun t : ℝ ↦
      ((1 / Real.sqrt (a * t) * Real.exp (-V₀ * t) *
        ∑' k : ℤ, if k = 0 then (0 : ℝ) else
          Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) : ℝ) : ℂ) :=
    funext (oneDimDualKernel_def a V₀)
  rw [heq]
  refine Complex.continuous_ofReal.measurable.comp ?_
  refine ((by fun_prop : Measurable fun t : ℝ ↦ 1 / Real.sqrt (a * t) * Real.exp (-V₀ * t)).mul ?_)
  exact Measurable.tsum fun k ↦ by
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]; fun_prop

/-- Integrability of the `oneDimDualMellin` integrand on `(0, ∞)` for every `s : ℂ`. -/
theorem integrableOn_oneDimDualMellin {a V₀ : ℝ} (ha : 0 < a) (hV : 0 < V₀) (s : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * oneDimDualKernel a V₀ t) (Set.Ioi 0) := by
  obtain ⟨C, c₀, c₁, hc₀, hc₁, h0, h1⟩ := oneDimDualKernel_decay ha hV
  exact integrableOn_cpow_mul_of_decay
    (measurable_oneDimDualKernel a V₀).aestronglyMeasurable hc₀ hc₁ h0 h1 s

/-- Entire complex analyticity of `oneDimDualMellin a V₀` for `0 < a` and `0 < V₀`. -/
theorem analyticOnNhd_oneDimDualMellin {a V₀ : ℝ} (ha : 0 < a) (hV : 0 < V₀) :
    AnalyticOnNhd ℂ (oneDimDualMellin a V₀) Set.univ := by
  obtain ⟨C, c₀, c₁, hc₀, hc₁, h0, h1⟩ := oneDimDualKernel_decay ha hV
  have hfn : oneDimDualMellin a V₀ = fun z : ℂ ↦
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * oneDimDualKernel a V₀ t :=
    funext (oneDimDualMellin_def a V₀)
  rw [hfn]
  exact analyticOnNhd_mellin_of_decay
    (measurable_oneDimDualKernel a V₀).aestronglyMeasurable hc₀ hc₁ h0 h1

/-! ### Modified Bessel-`K` expansion and value at `s = 0` -/

/-- Modified Bessel-`K` series representation of `oneDimDualMellin a V₀` for real `s`. -/
theorem oneDimDualMellin_eq_besselK_tsum {a V₀ : ℝ} (ha : 0 < a) (hV : 0 < V₀) (s : ℝ) :
    oneDimDualMellin a V₀ (s : ℂ) =
      ((2 / Real.sqrt a * ∑' k : ℤ, if k = 0 then (0 : ℝ) else
        (Real.pi * (k : ℝ) ^ 2 / (a * V₀)) ^ (s / 2 - 1 / 4) *
          Real.besselK (s - 1 / 2)
            (2 * Real.sqrt (Real.pi * (k : ℝ) ^ 2 * V₀ / a)) : ℝ) : ℂ) := by
  let f : ℤ → ℝ → ℂ := fun k t ↦
    if k = 0 then 0 else
      ((1 / Real.sqrt a : ℝ) : ℂ) * ((t : ℂ) ^ (((s - 1 / 2 : ℝ) : ℂ) - 1) *
        (Real.exp (-(Real.pi * (k : ℝ) ^ 2 / a) / t - V₀ * t) : ℂ))
  have hf_int : ∀ k : ℤ, Integrable (f k) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro k
    by_cases hk : k = 0
    · simp [f, hk]
    · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hβ : 0 < Real.pi * (k : ℝ) ^ 2 / a := by positivity
      have hreal := (integrableOn_rpow_mul_exp_neg_div_sub_mul (s - 1 / 2) hV hβ).const_mul
        (1 / Real.sqrt a)
      refine IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hreal)
        (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      dsimp only [f]; simp only [hk, ↓reduceIte, Complex.ofRealCLM_apply]
      have hs1 : ((s - 1 / 2 : ℝ) : ℂ) - 1 = ((s - 1 / 2 - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hs1, ← Complex.ofReal_cpow ht.le]; push_cast; ring
  have hF_sum : Summable fun k : ℤ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖f k t‖ := by
    let G : ℤ → ℝ → ℝ := fun k t ↦
      if k = 0 then 0 else
        1 / Real.sqrt a * (t ^ ((s - 1 / 2) - 1) *
          Real.exp (-(Real.pi * (k : ℝ) ^ 2 / a) / t - V₀ * t))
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
          fun t : ℝ ↦ ‖(t : ℂ) ^ ((s : ℂ) - 1) * oneDimDualKernel a V₀ t‖ₑ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hpos_t : ∀ k : ℤ, 0 ≤ G k t := fun k ↦ by
          by_cases hk : k = 0
          · simp [G, hk]
          · dsimp [G]; simp only [hk, ↓reduceIte]; positivity
        have hsum_k : Summable fun k : ℤ ↦ G k t := by
          have h0 := (summable_exp_neg_mul_sq (div_pos Real.pi_pos (mul_pos ha ht))).mul_left
            (1 / Real.sqrt (a * t) * Real.exp (-V₀ * t) * t ^ (s - 1))
          refine (summable_ite_zero_of_nonneg h0 (fun _ ↦ by positivity) 0).congr fun k ↦ ?_
          by_cases hk : k = 0
          · simp [G, hk]
          · dsimp [G]; simp only [hk, ↓reduceIte]
            rw [Real.sqrt_mul ha.le, one_div, mul_inv]
            have htp : t ^ ((s - 1 / 2) - 1) = t ^ (s - 1) * (Real.sqrt t)⁻¹ := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1; ring
            have hexp : Real.exp (-(Real.pi * (k : ℝ) ^ 2 / a) / t - V₀ * t) =
                Real.exp (-V₀ * t) * Real.exp (-(Real.pi / (a * t)) * (k : ℝ) ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [htp, hexp]; ring
        have htsum_eq : ∑' k : ℤ, G k t =
            ‖(t : ℂ) ^ ((s : ℂ) - 1) * oneDimDualKernel a V₀ t‖ := by
          have h1 : (∑' k : ℤ, G k t) = t ^ (s - 1) *
              (1 / Real.sqrt (a * t) * Real.exp (-V₀ * t) *
                ∑' k : ℤ, if k = 0 then (0 : ℝ) else
                  Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t))) := by
            rw [← mul_assoc (t ^ (s - 1)), ← tsum_mul_left]
            refine tsum_congr fun k ↦ ?_
            by_cases hk : k = 0
            · simp [G, hk]
            · dsimp [G]; simp only [hk, ↓reduceIte]
              have hsq : 1 / Real.sqrt (a * t) = (Real.sqrt a)⁻¹ * (Real.sqrt t)⁻¹ := by
                rw [Real.sqrt_mul ha.le, one_div, mul_inv]
              have htp : t ^ ((s - 1 / 2) - 1) = t ^ (s - 1) * (Real.sqrt t)⁻¹ := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1; ring
              have hexp : Real.exp (-(Real.pi * (k : ℝ) ^ 2 / a) / t - V₀ * t) =
                  Real.exp (-V₀ * t) * Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [hsq, htp, hexp, one_div]; ring
          rw [h1, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
            Complex.ofReal_re, Complex.one_re, oneDimDualKernel_def, Complex.norm_real,
            Real.norm_of_nonneg (by
              refine mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
                (tsum_nonneg fun k ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]))]
        have hcongr_e : (fun k : ℤ ↦ ‖f k t‖ₑ) = fun k : ℤ ↦ ENNReal.ofReal (G k t) := by
          ext k; rw [← ofReal_norm, hG_eq k t ht]
        rw [hcongr_e, ← ENNReal.ofReal_tsum_of_nonneg hpos_t hsum_k, htsum_eq,
          ofReal_norm]
      have hlint_tot : ∫⁻ t in Set.Ioi (0 : ℝ),
          ‖(t : ℂ) ^ ((s : ℂ) - 1) * oneDimDualKernel a V₀ t‖ₑ < ⊤ :=
        (integrableOn_oneDimDualMellin ha hV (s : ℂ)).2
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
    refine (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 htsum_lint)).congr
      fun k ↦ ?_
    rw [coe_nnNorm, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hswap := integral_tsum_of_summable_integral_norm hf_int hF_sum
  have h_ae : (fun t : ℝ ↦ ∑' k : ℤ, f k t) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ (t : ℂ) ^ ((s : ℂ) - 1) * oneDimDualKernel a V₀ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hsum_k : Summable fun k : ℤ ↦
        if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) :=
      summable_ite_zero_of_nonneg
        ((summable_exp_neg_mul_sq (div_pos Real.pi_pos (mul_pos ha ht))).congr fun k ↦ by
          congr 1; ring)
        (fun _ ↦ (Real.exp_pos _).le) 0
    have heq_f : ∀ k : ℤ, f k t =
        ((((t ^ (s - 1) * (1 / Real.sqrt (a * t) * Real.exp (-V₀ * t))) *
          (if k = 0 then (0 : ℝ) else
            Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t))) : ℝ) : ℂ)) := by
      intro k
      by_cases hk : k = 0
      · simp [f, hk]
      · dsimp only [f]; simp only [hk, ↓reduceIte]
        have hs1 : ((s - 1 / 2 : ℝ) : ℂ) - 1 = ((s - 1 / 2 - 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hs1, ← Complex.ofReal_cpow ht.le]
        have hreal : (1 / Real.sqrt a) * (t ^ (s - 1 / 2 - 1) *
            Real.exp (-(Real.pi * (k : ℝ) ^ 2 / a) / t - V₀ * t)) =
            t ^ (s - 1) * (1 / Real.sqrt (a * t) * Real.exp (-V₀ * t)) *
              Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) := by
          have htp : t ^ (s - 1 / 2 - 1) = t ^ (s - 1) * (Real.sqrt t)⁻¹ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1; ring
          have hsq : 1 / Real.sqrt (a * t) = (Real.sqrt a)⁻¹ * (Real.sqrt t)⁻¹ := by
            rw [Real.sqrt_mul ha.le, one_div, mul_inv]
          have hexp : Real.exp (-(Real.pi * (k : ℝ) ^ 2 / a) / t - V₀ * t) =
              Real.exp (-V₀ * t) * Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [htp, hsq, hexp, one_div]; ring
        have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
        rw [Complex.ofReal_mul, Complex.ofReal_mul] at hc
        exact hc
    simp_rw [heq_f, ← Complex.ofReal_tsum, tsum_mul_left, oneDimDualKernel_def]
    have hsc : (t : ℂ) ^ ((s : ℂ) - 1) = ((t ^ (s - 1) : ℝ) : ℂ) := by
      have hs1 : ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hs1, ← Complex.ofReal_cpow ht.le]
    rw [hsc, ← Complex.ofReal_mul]; congr 1; ring
  rw [oneDimDualMellin_def, ← integral_congr_ae h_ae, ← hswap]
  have heval : ∀ k : ℤ, (∫ t in Set.Ioi (0 : ℝ), f k t) =
      ((2 / Real.sqrt a * (if k = 0 then (0 : ℝ) else
        (Real.pi * (k : ℝ) ^ 2 / (a * V₀)) ^ (s / 2 - 1 / 4) *
          Real.besselK (s - 1 / 2)
            (2 * Real.sqrt (Real.pi * (k : ℝ) ^ 2 * V₀ / a))) : ℝ) : ℂ) := by
    intro k
    by_cases hk : k = 0
    · simp [f, hk]
    · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hβ : 0 < Real.pi * (k : ℝ) ^ 2 / a := by positivity
      dsimp only [f]; simp only [hk, ↓reduceIte]
      rw [integral_const_mul,
        integral_cpow_mul_exp_neg_div_sub_mul (s - 1 / 2) V₀ (Real.pi * (k : ℝ) ^ 2 / a) hV hβ]
      rw [← Complex.ofReal_mul]; congr 1
      have hdiv : Real.pi * (k : ℝ) ^ 2 / a / V₀ = Real.pi * (k : ℝ) ^ 2 / (a * V₀) := by ring
      have hmul : Real.pi * (k : ℝ) ^ 2 / a * V₀ = Real.pi * (k : ℝ) ^ 2 * V₀ / a := by ring
      rw [hdiv, hmul, show (s - 1 / 2) / 2 = s / 2 - 1 / 4 by ring]; ring
  simp_rw [heval]
  rw [← Complex.ofReal_tsum, tsum_mul_left, Complex.ofReal_mul]

/-- Summability of the `s = 0` dual series
`∑' k : ℕ, (k + 1)⁻¹ * exp (-2 (k + 1) √(π V₀ / a))`. -/
theorem summable_oneDimDualMellin_zero {a V₀ : ℝ} (ha : 0 < a) (hV : 0 < V₀) :
    Summable fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * Real.sqrt (Real.pi * V₀ / a)) := by
  let r : ℝ := Real.exp (-2 * Real.sqrt (Real.pi * V₀ / a))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by
    have hs : 0 < Real.sqrt (Real.pi * V₀ / a) := Real.sqrt_pos.mpr (by positivity)
    linarith)
  refine (summable_geometric_of_lt_one hr_pos.le hr_lt).of_nonneg_of_le
    (fun k ↦ by positivity) (fun k ↦ ?_)
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hexp : Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * Real.sqrt (Real.pi * V₀ / a)) ≤ r ^ k := by
    rw [show r ^ k = Real.exp ((k : ℝ) * (-2 * Real.sqrt (Real.pi * V₀ / a))) by
      rw [← Real.exp_nat_mul]]
    apply Real.exp_le_exp.mpr
    have hs : 0 ≤ Real.sqrt (Real.pi * V₀ / a) := Real.sqrt_nonneg _
    nlinarith [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le hinv).trans hexp

/-- Closed form of `oneDimDualMellin a V₀ 0` via `besselK_one_half`. -/
theorem oneDimDualMellin_zero_eq {a V₀ : ℝ} (ha : 0 < a) (hV : 0 < V₀) :
    oneDimDualMellin a V₀ 0 =
      ((2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * Real.sqrt (Real.pi * V₀ / a)) : ℝ) : ℂ) := by
  have h0 := oneDimDualMellin_eq_besselK_tsum ha hV 0
  simp only [Complex.ofReal_zero] at h0
  rw [h0]
  congr 1
  let g : ℤ → ℝ := fun k ↦
    |(k : ℝ)|⁻¹ * Real.exp (-2 * |(k : ℝ)| * Real.sqrt (Real.pi * V₀ / a))
  have hsimp : ∀ k : ℤ, k ≠ 0 →
      2 / Real.sqrt a *
        ((Real.pi * (k : ℝ) ^ 2 / (a * V₀)) ^ ((0 : ℝ) / 2 - 1 / 4) *
          Real.besselK ((0 : ℝ) - 1 / 2)
            (2 * Real.sqrt (Real.pi * (k : ℝ) ^ 2 * V₀ / a))) = g k := by
    intro k hk
    have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hz : 0 < 2 * Real.sqrt (Real.pi * (k : ℝ) ^ 2 * V₀ / a) := by positivity
    rw [zero_sub, Real.besselK_neg_left, Real.besselK_one_half hz]
    have hsqrt_z : 2 * Real.sqrt (Real.pi * (k : ℝ) ^ 2 * V₀ / a) =
        2 * |(k : ℝ)| * Real.sqrt (Real.pi * V₀ / a) := by
      rw [show Real.pi * (k : ℝ) ^ 2 * V₀ / a = (k : ℝ) ^ 2 * (Real.pi * V₀ / a) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]; ring
    rw [hsqrt_z]
    have hpref : 2 / Real.sqrt a * (Real.pi * (k : ℝ) ^ 2 / (a * V₀)) ^ ((0 : ℝ) / 2 - 1 / 4) *
        Real.sqrt (Real.pi / (2 * (2 * |(k : ℝ)| * Real.sqrt (Real.pi * V₀ / a)))) =
        |(k : ℝ)|⁻¹ := by
      have hpos : 0 < 2 / Real.sqrt a *
          (Real.pi * (k : ℝ) ^ 2 / (a * V₀)) ^ ((0 : ℝ) / 2 - 1 / 4) *
          Real.sqrt (Real.pi / (2 * (2 * |(k : ℝ)| * Real.sqrt (Real.pi * V₀ / a)))) := by
        positivity
      apply (sq_eq_sq₀ hpos.le (by positivity)).mp
      have hsq_pow : ((Real.pi * (k : ℝ) ^ 2 / (a * V₀)) ^ ((0 : ℝ) / 2 - 1 / 4)) ^ 2 =
          (Real.pi * (k : ℝ) ^ 2 / (a * V₀)) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt (by positivity), inv_pow,
        sq_abs, hsq_pow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs,
        show Real.sqrt (Real.pi * V₀ / a) = Real.sqrt (Real.pi * V₀) / Real.sqrt a from
          Real.sqrt_div (by positivity) a]
      field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hV).ne',
        (Real.sqrt_pos.mpr Real.pi_pos).ne', abs_ne_zero.mpr hk']
      rw [Real.sq_sqrt ha.le, Real.sqrt_mul Real.pi_pos.le, sq_abs]
      calc a * Real.sqrt V₀ * Real.pi * (k : ℝ) ^ 2
          = a * Real.sqrt V₀ * (Real.sqrt Real.pi * Real.sqrt Real.pi) * (k : ℝ) ^ 2 := by
            rw [Real.mul_self_sqrt Real.pi_pos.le]
        _ = a * Real.sqrt Real.pi * (k : ℝ) ^ 2 * (Real.sqrt Real.pi * Real.sqrt V₀) := by ring
    dsimp only [g]
    calc 2 / Real.sqrt a * ((Real.pi * (k : ℝ) ^ 2 / (a * V₀)) ^ ((0 : ℝ) / 2 - 1 / 4) *
          (Real.sqrt (Real.pi / (2 * (2 * |(k : ℝ)| * Real.sqrt (Real.pi * V₀ / a)))) *
            Real.exp (-(2 * |(k : ℝ)| * Real.sqrt (Real.pi * V₀ / a)))))
        = (2 / Real.sqrt a * (Real.pi * (k : ℝ) ^ 2 / (a * V₀)) ^ ((0 : ℝ) / 2 - 1 / 4) *
            Real.sqrt (Real.pi / (2 * (2 * |(k : ℝ)| * Real.sqrt (Real.pi * V₀ / a))))) *
            Real.exp (-(2 * |(k : ℝ)| * Real.sqrt (Real.pi * V₀ / a))) := by ring
      _ = |(k : ℝ)|⁻¹ * Real.exp (-2 * |(k : ℝ)| * Real.sqrt (Real.pi * V₀ / a)) := by
          rw [hpref]; congr 2; ring
  have hsum_nat := summable_oneDimDualMellin_zero ha hV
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
  have htsum_eq : (2 / Real.sqrt a * ∑' k : ℤ, if k = 0 then (0 : ℝ) else
      (Real.pi * (k : ℝ) ^ 2 / (a * V₀)) ^ ((0 : ℝ) / 2 - 1 / 4) *
        Real.besselK ((0 : ℝ) - 1 / 2)
          (2 * Real.sqrt (Real.pi * (k : ℝ) ^ 2 * V₀ / a))) =
      ∑' k : ℤ, if k = 0 then (0 : ℝ) else g k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, hsimp k hk]
  rw [htsum_eq, tsum_ite_zero_even_real hsum_g (fun _ ↦ by dsimp [g]; positivity)
    (fun k ↦ by dsimp [g]; simp [abs_neg])]
  congr 1; refine tsum_congr fun k ↦ ?_
  dsimp only [g]; push_cast
  rw [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]

/-! ### Analytic continuation and evaluation at `s = 0` -/

/-- Analytic continuation of `oneDimZeta a V₀` to `ℂ \ {1/2 - n | n : ℕ}`. -/
noncomputable def oneDimZetaCont (a V₀ : ℝ) (s : ℂ) : ℂ :=
  -(V₀ : ℂ) ^ (-s) +
    ((1 / Real.sqrt a : ℝ) : ℂ) * (V₀ : ℂ) ^ ((1 / 2 : ℂ) - s) *
      ((Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1 / 2)) +
    (Complex.Gamma s)⁻¹ * oneDimDualMellin a V₀ s

theorem oneDimZetaCont_def (a V₀ : ℝ) (s : ℂ) :
    oneDimZetaCont a V₀ s =
      -(V₀ : ℂ) ^ (-s) +
        ((1 / Real.sqrt a : ℝ) : ℂ) * (V₀ : ℂ) ^ ((1 / 2 : ℂ) - s) *
          ((Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1 / 2)) +
        (Complex.Gamma s)⁻¹ * oneDimDualMellin a V₀ s := by
  rw [oneDimZetaCont]

/-- Agreement `oneDimZeta a V₀ s = oneDimZetaCont a V₀ s` on the half-plane `1 / 2 < s.re`. -/
theorem oneDimZeta_eq_oneDimZetaCont {a V₀ : ℝ} (ha : 0 < a) (hV : 0 < V₀) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    oneDimZeta a V₀ s = oneDimZetaCont a V₀ s := by
  have hs0 : 0 < s.re := by linarith
  have hs2 : 0 < (s - 1 / 2).re := by simp; linarith
  have hGne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let F : ℤ → ℝ → ℂ := fun m t ↦
    if m = 0 then 0 else
      (t : ℂ) ^ (s - 1) * (Real.exp (-(Real.pi * a * (m : ℝ) ^ 2 + V₀) * t) : ℂ)
  have hF_int : ∀ m : ℤ, Integrable (F m) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro m
    by_cases hm : m = 0
    · simp [F, hm]
    · have hmu : 0 < Real.pi * a * (m : ℝ) ^ 2 + V₀ := by positivity
      have hconv : MellinConvergent (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s := by
        rw [MellinConvergent]
        simpa [smul_eq_mul, mul_comm] using Complex.GammaIntegral_convergent hs0
      have hm0 := (MellinConvergent.comp_mul_left
        (f := fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (s := s) hmu).mpr hconv
      refine IntegrableOn.congr_fun hm0 (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only [F]; simp only [hm, ↓reduceIte, smul_eq_mul]
      congr 3; ring
  have hF_sum : Summable fun m : ℤ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F m t‖ := by
    have hs1d := (summable_oneDimZeta ha hV hs).norm.mul_right (Real.Gamma s.re)
    refine hs1d.congr fun m ↦ ?_
    by_cases hm : m = 0
    · simp [F, hm]
    · have hmu : 0 < Real.pi * a * (m : ℝ) ^ 2 + V₀ := by positivity
      dsimp only [F]; simp only [hm, ↓reduceIte]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hmu, Complex.neg_re]
      have hcongr : Set.EqOn
          (fun t : ℝ ↦ ‖(t : ℂ) ^ (s - 1) *
            (Real.exp (-(Real.pi * a * (m : ℝ) ^ 2 + V₀) * t) : ℂ)‖)
          (fun t : ℝ ↦ (Real.pi * a * (m : ℝ) ^ 2 + V₀) ^ (1 - s.re) *
            (((Real.pi * a * (m : ℝ) ^ 2 + V₀) * t) ^ (s.re - 1) *
              Real.exp (-((Real.pi * a * (m : ℝ) ^ 2 + V₀) * t)))) (Set.Ioi (0 : ℝ)) := by
        intro t (ht : 0 < t); dsimp only
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Complex.sub_re, Complex.one_re,
          Real.mul_rpow hmu.le ht.le, neg_mul]
        have hpow : (Real.pi * a * (m : ℝ) ^ 2 + V₀) ^ (1 - s.re) *
            (Real.pi * a * (m : ℝ) ^ 2 + V₀) ^ (s.re - 1) = 1 := by
          rw [← Real.rpow_add hmu]; norm_num
        calc t ^ (s.re - 1) * Real.exp (-((Real.pi * a * (m : ℝ) ^ 2 + V₀) * t))
            = ((Real.pi * a * (m : ℝ) ^ 2 + V₀) ^ (1 - s.re) *
                (Real.pi * a * (m : ℝ) ^ 2 + V₀) ^ (s.re - 1)) *
                (t ^ (s.re - 1) *
                  Real.exp (-((Real.pi * a * (m : ℝ) ^ 2 + V₀) * t))) := by
              rw [hpow, one_mul]
          _ = _ := by ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        MeasureTheory.integral_comp_mul_left_Ioi
          (fun u : ℝ ↦ u ^ (s.re - 1) * Real.exp (-u)) 0 hmu, mul_zero, smul_eq_mul]
      have hI : (∫ u in Set.Ioi (0 : ℝ), u ^ (s.re - 1) * Real.exp (-u)) =
          Real.Gamma s.re := by
        rw [Real.Gamma_eq_integral hs0]
        exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
      rw [hI, ← mul_assoc, ← Real.rpow_neg_one (Real.pi * a * (m : ℝ) ^ 2 + V₀),
        ← Real.rpow_add hmu]; ring_nf
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hmodes : (∑' m : ℤ, ∫ t in Set.Ioi (0 : ℝ), F m t) =
      oneDimZeta a V₀ s * Complex.Gamma s := by
    have heq : ∀ m : ℤ, (∫ t in Set.Ioi (0 : ℝ), F m t) =
        (if m = 0 then (0 : ℂ) else
          ((Real.pi * a * (m : ℝ) ^ 2 + V₀ : ℝ) : ℂ) ^ (-s)) * Complex.Gamma s := by
      intro m
      by_cases hm : m = 0
      · simp [F, hm]
      · have hmu : 0 < Real.pi * a * (m : ℝ) ^ 2 + V₀ := by positivity
        have hm' := mellin_comp_mul_left (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s hmu
        have hG : mellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s = Complex.Gamma s := by
          rw [mellin, Complex.Gamma_eq_integral hs0, Complex.GammaIntegral]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          simp [smul_eq_mul, mul_comm]
        rw [hG, smul_eq_mul, mellin] at hm'
        simp_rw [smul_eq_mul] at hm'
        simp only [hm, ↓reduceIte]
        rw [← hm']
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        dsimp only [F]; simp only [hm, ↓reduceIte]
        congr 3; ring
    simp_rw [heq, tsum_mul_right, oneDimZeta_def]
  let gA : ℝ → ℂ := fun t ↦
    ((1 / Real.sqrt a : ℝ) : ℂ) * ((t : ℂ) ^ ((s - 1 / 2) - 1) * (Real.exp (-V₀ * t) : ℂ))
  let gB : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) * (Real.exp (-V₀ * t) : ℂ)
  let gC : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) * oneDimDualKernel a V₀ t
  have hgA : IntegrableOn gA (Set.Ioi (0 : ℝ)) := by
    have hconv : MellinConvergent (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (s - 1 / 2) := by
      rw [MellinConvergent]
      simpa [smul_eq_mul, mul_comm] using Complex.GammaIntegral_convergent hs2
    have hm := (MellinConvergent.comp_mul_left
      (f := fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (s := s - 1 / 2) hV).mpr hconv
    have hm_int : IntegrableOn
        (fun t : ℝ ↦ (t : ℂ) ^ ((s - 1 / 2) - 1) * (Real.exp (-V₀ * t) : ℂ))
        (Set.Ioi (0 : ℝ)) := by
      refine IntegrableOn.congr_fun hm (fun t _ ↦ ?_) measurableSet_Ioi
      simp only [smul_eq_mul]; congr 3; ring
    exact hm_int.const_mul _
  have hgB : IntegrableOn gB (Set.Ioi (0 : ℝ)) := by
    have hconv : MellinConvergent (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s := by
      rw [MellinConvergent]
      simpa [smul_eq_mul, mul_comm] using Complex.GammaIntegral_convergent hs0
    have hm := (MellinConvergent.comp_mul_left
      (f := fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (s := s) hV).mpr hconv
    refine IntegrableOn.congr_fun hm (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [gB]; simp only [smul_eq_mul]; congr 3; ring
  have hgC : IntegrableOn gC (Set.Ioi (0 : ℝ)) := integrableOn_oneDimDualMellin ha hV s
  have h_ae : (fun t : ℝ ↦ ∑' m : ℤ, F m t) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ (gA t - gB t) + gC t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hat : 0 < a * t := mul_pos ha ht
    have hsum_m := summable_exp_neg_pi_mul_add_sq hat 0
    simp only [add_zero] at hsum_m
    have hsum_k : Summable fun k : ℤ ↦ Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) := by
      refine (summable_exp_neg_mul_sq (div_pos Real.pi_pos hat)).congr fun k ↦ ?_
      congr 1; ring
    have hps := tsum_exp_neg_pi_mul_add_sq hat 0
    simp only [add_zero, mul_zero, Real.cos_zero, one_mul] at hps
    have hps' : (∑' m : ℤ, if m = 0 then (0 : ℝ) else
        Real.exp (-Real.pi * a * (m : ℝ) ^ 2 * t)) =
        (1 / Real.sqrt (a * t) - 1) +
          1 / Real.sqrt (a * t) *
            ∑' k : ℤ, if k = 0 then (0 : ℝ) else
              Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) := by
      have hL : (∑' m : ℤ, Real.exp (-Real.pi * (a * t) * (m : ℝ) ^ 2)) =
          1 + ∑' m : ℤ, if m = 0 then (0 : ℝ) else
            Real.exp (-Real.pi * a * (m : ℝ) ^ 2 * t) := by
        rw [hsum_m.tsum_eq_add_tsum_ite 0]
        simp [mul_assoc, mul_left_comm, mul_comm]
      have hR : (∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t))) =
          1 + ∑' k : ℤ, if k = 0 then (0 : ℝ) else
            Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) := by
        rw [hsum_k.tsum_eq_add_tsum_ite 0]; simp
      have hps_rw : (∑' m : ℤ, Real.exp (-Real.pi * (a * t) * (m : ℝ) ^ 2)) =
          1 / Real.sqrt (a * t) * ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) := by
        rw [hps]
      rw [hL, hR] at hps_rw; linarith
    have heq_m : ∀ m : ℤ, F m t =
        (t : ℂ) ^ (s - 1) * (Real.exp (-V₀ * t) : ℂ) *
          ((if m = 0 then (0 : ℝ) else
            Real.exp (-Real.pi * a * (m : ℝ) ^ 2 * t) : ℝ) : ℂ) := by
      intro m; by_cases hm : m = 0
      · simp [F, hm]
      · dsimp only [F]; simp only [hm, ↓reduceIte]
        rw [mul_assoc ((t : ℂ) ^ (s - 1)), ← Complex.ofReal_mul, ← Real.exp_add]
        congr 3; ring
    have hsum_mc : Summable fun m : ℤ ↦
        ((if m = 0 then (0 : ℝ) else Real.exp (-Real.pi * a * (m : ℝ) ^ 2 * t) : ℝ) : ℂ) := by
      refine Complex.ofRealCLM.summable ?_
      refine summable_ite_zero_of_nonneg ?_ (fun _ ↦ (Real.exp_pos _).le) 0
      exact hsum_m.congr fun m ↦ by congr 1; ring
    simp_rw [heq_m, hsum_mc.tsum_mul_left, ← Complex.ofReal_tsum, hps']
    have hpow_half : (t : ℂ) ^ ((s - 1 / 2) - 1) =
        (t : ℂ) ^ (s - 1) * ((Real.sqrt t : ℝ)⁻¹ : ℂ) := by
      have ht_sqrt : ((Real.sqrt t : ℝ)⁻¹ : ℂ) = (t : ℂ) ^ (-1 / 2 : ℂ) := by
        have h12 : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [h12, ← Complex.ofReal_cpow ht.le, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
          Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
        push_cast; rfl
      rw [ht_sqrt, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
      congr 1; ring
    dsimp only [gA, gB, gC]
    rw [hpow_half, oneDimDualKernel_def]
    have hsqrt_at : 1 / Real.sqrt (a * t) = 1 / Real.sqrt a * (Real.sqrt t)⁻¹ := by
      rw [Real.sqrt_mul ha.le, one_div, one_div, mul_inv, mul_comm]
    push_cast [hsqrt_at]
    ring
  have hint_add : (∫ t in Set.Ioi (0 : ℝ), (gA t - gB t) + gC t) =
      (∫ t in Set.Ioi (0 : ℝ), gA t) - (∫ t in Set.Ioi (0 : ℝ), gB t) +
        (∫ t in Set.Ioi (0 : ℝ), gC t) := by
    rw [integral_add (f := fun t ↦ gA t - gB t) (hgA.sub hgB) hgC, integral_sub hgA hgB]
  rw [integral_congr_ae h_ae, hint_add] at hswap
  have hintA : (∫ t in Set.Ioi (0 : ℝ), gA t) =
      ((1 / Real.sqrt a : ℝ) : ℂ) * (V₀ : ℂ) ^ ((1 / 2 : ℂ) - s) *
        Complex.Gamma (s - 1 / 2) := by
    have hm := mellin_comp_mul_left (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (s - 1 / 2) hV
    have hG : mellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (s - 1 / 2) =
        Complex.Gamma (s - 1 / 2) := by
      rw [mellin, Complex.Gamma_eq_integral hs2, Complex.GammaIntegral]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; simp [smul_eq_mul, mul_comm]
    rw [hG, smul_eq_mul] at hm
    have hI : (∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ ((s - 1 / 2) - 1) * (Real.exp (-V₀ * t) : ℂ)) =
        (V₀ : ℂ) ^ (-(s - 1 / 2)) * Complex.Gamma (s - 1 / 2) := by
      simpa [mellin, smul_eq_mul, neg_mul] using hm
    dsimp only [gA]
    rw [integral_const_mul, hI, show -(s - 1 / 2) = (1 / 2 : ℂ) - s by ring, mul_assoc]
  have hintB : (∫ t in Set.Ioi (0 : ℝ), gB t) = (V₀ : ℂ) ^ (-s) * Complex.Gamma s := by
    have h1 := zetaPiece1_eq_mellin hV hs0
    rw [zetaPiece1_def] at h1
    have hmul := congrArg (Complex.Gamma s * ·) h1
    rw [← mul_assoc, mul_inv_cancel₀ hGne, one_mul] at hmul
    exact hmul.symm.trans (mul_comm _ _)
  have hintC : (∫ t in Set.Ioi (0 : ℝ), gC t) = oneDimDualMellin a V₀ s :=
    (oneDimDualMellin_def a V₀ s).symm
  rw [hmodes, hintA, hintB, hintC] at hswap
  have hmul := congrArg ((Complex.Gamma s)⁻¹ * ·) hswap
  rw [← mul_assoc, mul_comm (Complex.Gamma s)⁻¹, mul_assoc, inv_mul_cancel₀ hGne,
    mul_one] at hmul
  rw [hmul, oneDimZetaCont_def]
  field_simp [hGne]
  ring

/-- Local analyticity of `oneDimZetaCont a V₀` at `s = 0`. -/
theorem analyticAt_oneDimZetaCont_zero {a V₀ : ℝ} (ha : 0 < a) (hV : 0 < V₀) :
    AnalyticAt ℂ (oneDimZetaCont a V₀) 0 := by
  have hfn : oneDimZetaCont a V₀ = fun s : ℂ ↦
      -(V₀ : ℂ) ^ (-s) +
        ((1 / Real.sqrt a : ℝ) : ℂ) * (V₀ : ℂ) ^ ((1 / 2 : ℂ) - s) *
          ((Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1 / 2)) +
        (Complex.Gamma s)⁻¹ * oneDimDualMellin a V₀ s :=
    funext (oneDimZetaCont_def a V₀)
  rw [hfn]
  have hV_slit : (V₀ : ℂ) ∈ slitPlane := Or.inl (by simpa using hV)
  have h1 : AnalyticAt ℂ (fun s : ℂ ↦ -(V₀ : ℂ) ^ (-s)) 0 :=
    ((analyticAt_const.cpow (analyticAt_id.neg) hV_slit)).neg
  have h2 : AnalyticAt ℂ (fun s : ℂ ↦
      ((1 / Real.sqrt a : ℝ) : ℂ) * (V₀ : ℂ) ^ ((1 / 2 : ℂ) - s)) 0 :=
    analyticAt_const.mul (analyticAt_const.cpow (analyticAt_const.sub analyticAt_id) hV_slit)
  have hne : ∀ n : ℕ, (0 : ℂ) - 1 / 2 ≠ -(n : ℂ) := fun n h ↦ by
    have hre : (2⁻¹ : ℝ) = (n : ℝ) := by simpa using congrArg Complex.re h
    rcases n with _ | n
    · norm_num at hre
    · have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
  have hGhalf : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gamma (s - 1 / 2)) 0 :=
    (Complex.analyticAt_Gamma hne).comp (f := fun s : ℂ ↦ s - 1 / 2)
      (analyticAt_id.sub analyticAt_const)
  have h3 := analyticAt_inv_gamma_mul hGhalf
  have h4 := analyticAt_inv_gamma_mul (analyticOnNhd_oneDimDualMellin ha hV 0 trivial)
  exact (h1.add (h2.mul h3)).add h4

/-- Value `oneDimZetaCont a V₀ 0 = -1` for `0 < a` and `0 < V₀`. -/
theorem oneDimZetaCont_zero {a V₀ : ℝ} (_ha : 0 < a) (_hV : 0 < V₀) :
    oneDimZetaCont a V₀ 0 = -1 := by
  simp [oneDimZetaCont_def]

/-- Derivative of `oneDimZetaCont a V₀` at `s = 0`. -/
theorem hasDerivAt_oneDimZetaCont_zero {a V₀ : ℝ} (ha : 0 < a) (hV : 0 < V₀) :
    HasDerivAt (oneDimZetaCont a V₀)
      (((Real.log V₀ - 2 * Real.sqrt (Real.pi * V₀ / a) : ℝ) : ℂ) +
        oneDimDualMellin a V₀ 0) 0 := by
  have hVne : (V₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  have h1 : HasDerivAt (fun s : ℂ ↦ -(V₀ : ℂ) ^ (-s)) (Real.log V₀ : ℂ) 0 := by
    have hd := ((hasDerivAt_neg 0).const_cpow (Or.inl hVne)).neg
    refine hd.congr_deriv ?_
    rw [neg_zero, Complex.cpow_zero, one_mul, mul_neg_one, neg_neg, Complex.ofReal_log hV.le]
  have h2a : HasDerivAt (fun s : ℂ ↦
      ((1 / Real.sqrt a : ℝ) : ℂ) * (V₀ : ℂ) ^ ((1 / 2 : ℂ) - s))
      (((1 / Real.sqrt a : ℝ) : ℂ) *
        ((V₀ : ℂ) ^ (1 / 2 : ℂ) * Complex.log (V₀ : ℂ) * (-1))) 0 := by
    have hd := ((hasDerivAt_id (0 : ℂ)).const_sub (1 / 2 : ℂ)).const_cpow (Or.inl hVne)
    simpa [sub_zero] using hd.const_mul ((1 / Real.sqrt a : ℝ) : ℂ)
  have h2 := h2a.mul hasDerivAt_inv_gamma_mul_gamma_sub_half_zero
  have h3 := hasDerivAt_inv_gamma_mul_zero
    ((analyticOnNhd_oneDimDualMellin ha hV 0 trivial).differentiableAt)
  have hfn : oneDimZetaCont a V₀ = fun s : ℂ ↦
      -(V₀ : ℂ) ^ (-s) +
        ((1 / Real.sqrt a : ℝ) : ℂ) * (V₀ : ℂ) ^ ((1 / 2 : ℂ) - s) *
          ((Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1 / 2)) +
        (Complex.Gamma s)⁻¹ * oneDimDualMellin a V₀ s :=
    funext (oneDimZetaCont_def a V₀)
  rw [hfn]
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [Complex.Gamma_zero, inv_zero, zero_mul, sub_zero]
  have hsqrtV : (V₀ : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt V₀ : ℂ) := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, ← Complex.ofReal_cpow hV.le, ← Real.sqrt_eq_rpow]
  have hsq : (Real.sqrt (Real.pi * V₀ / a) : ℂ) =
      ((1 / Real.sqrt a : ℝ) : ℂ) * (Real.sqrt V₀ : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le]
    push_cast; ring
  rw [hsqrtV, gamma_neg_one_half]
  push_cast [hsq]
  ring

end Papers.arxiv_1302_4497
