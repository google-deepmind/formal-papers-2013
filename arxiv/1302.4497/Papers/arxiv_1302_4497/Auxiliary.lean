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

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import TauCeti.Analysis.SpecialFunctions.Gamma.Order

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Auxiliary Analytic Tools for the Wheeler–DeWitt Torus Determinant

Auxiliary analytic lemmas used in the zeta-regularization computation of `arXiv:1302.4497v1`
(Section 2), proved under standard Lean axioms:

1. **Shifted Gaussian Poisson summation**: summability and theta-transformation identities
   for shifted lattice Gaussians (`tsum_cexp_neg_pi_mul_add_sq`, `tsum_exp_neg_pi_mul_add_sq`).
2. **Modified Bessel-$K$ Mellin/Laplace integral**: real and complex evaluation of
   `∫ x in Set.Ioi 0, x ^ (ν - 1) * exp (-β / x - α * x)` via the Basset–Macdonald integral.
3. **Uniform $K_1$ bound**: `z * Real.besselK 1 z ≤ 1` for `0 < z`, via monotonicity from
   the derivative `-z * Real.besselK 0 z` and the small-argument asymptotic at `0⁺`.
4. **Mellin analyticity and reciprocal Gamma identities**: integrability, differentiation under
   the integral sign, entire analyticity of Mellin transforms of rapidly decaying kernels, and
   derivative formulas for `(Complex.Gamma s)⁻¹ * M s` at `s = 0`.
-/

public section

open MeasureTheory Filter Topology

namespace Papers.arxiv_1302_4497

/-! ### Shifted Gaussian Poisson Summation -/

private lemma summable_cexp_neg_quadratic {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    Summable fun n : ℤ ↦
      Complex.exp (-(Real.pi : ℂ) * a * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (n : ℂ)) := by
  have ha' : (-(Real.pi : ℂ) * a).re < 0 := by
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    exact neg_lt_zero.mpr (mul_pos Real.pi_pos ha)
  have hO := (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact ha'
    (2 * (Real.pi : ℂ) * b) (-2)).isBigO.comp_tendsto Int.tendsto_coe_cofinite
  refine summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) ?_
  simpa [Function.comp_def, mul_assoc] using hO

private lemma summable_cexp_neg_pi_mul_add_sq {t : ℝ} (ht : 0 < t) (v : ℝ) :
    Summable fun n : ℤ ↦
      Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * ((n : ℂ) + (v : ℂ)) ^ 2) := by
  have ha : 0 < (t : ℂ).re := by simpa using ht
  have h0 := (summable_cexp_neg_quadratic ha (-(t : ℂ) * (v : ℂ))).mul_left
    (Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (v : ℂ) ^ 2))
  refine h0.congr fun n ↦ ?_
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma summable_cexp_two_pi_I_mul_sub {t : ℝ} (ht : 0 < t) (v : ℝ) :
    Summable fun n : ℤ ↦
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (v : ℂ) -
        (Real.pi : ℂ) * (n : ℂ) ^ 2 / (t : ℂ)) := by
  have ha : 0 < ((1 / t : ℝ) : ℂ).re := by simpa using div_pos one_pos ht
  have h0 := summable_cexp_neg_quadratic ha (Complex.I * (v : ℂ))
  refine h0.congr fun n ↦ ?_
  congr 1
  push_cast
  ring

private lemma cexp_two_pi_I_mul_sub_re {t v : ℝ} (n : ℤ) :
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (v : ℂ) -
      (Real.pi : ℂ) * (n : ℂ) ^ 2 / (t : ℂ))).re =
      Real.cos (2 * Real.pi * (n : ℝ) * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) := by
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (v : ℂ) -
      (Real.pi : ℂ) * (n : ℂ) ^ 2 / (t : ℂ) =
      ((-Real.pi * (n : ℝ) ^ 2 / t : ℝ) : ℂ) +
        ((2 * Real.pi * (n : ℝ) * v : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsplit, Complex.exp_re]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring_nf

/-- Summability of the shifted Gaussian lattice series `∑' n : ℤ, exp (-π * t * (n + v)^2)`
for `0 < t`. -/
theorem summable_exp_neg_pi_mul_add_sq {t : ℝ} (ht : 0 < t) (v : ℝ) :
    Summable fun n : ℤ ↦ Real.exp (-Real.pi * t * ((n : ℝ) + v) ^ 2) := by
  have h := Complex.reCLM.summable (summable_cexp_neg_pi_mul_add_sq ht v)
  refine h.congr fun n ↦ ?_
  have harg : -(Real.pi : ℂ) * (t : ℂ) * ((n : ℂ) + (v : ℂ)) ^ 2 =
      ((-Real.pi * t * ((n : ℝ) + v) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  change (Complex.exp _).re = _
  rw [harg, Complex.exp_ofReal_re]

/-- Summability of the dual Fourier-Gaussian series
`∑' n : ℤ, cos (2 * π * n * v) * exp (-π * n^2 / t)` for `0 < t`. -/
theorem summable_cos_mul_exp_neg_pi_sq_div {t : ℝ} (ht : 0 < t) (v : ℝ) :
    Summable fun n : ℤ ↦
      Real.cos (2 * Real.pi * (n : ℝ) * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) := by
  have h := Complex.reCLM.summable (summable_cexp_two_pi_I_mul_sub ht v)
  refine h.congr fun n ↦ ?_
  change (Complex.exp _).re = _
  exact cexp_two_pi_I_mul_sub_re n

/-- Shifted Gaussian Poisson summation in complex exponential form for `0 < t`. -/
theorem tsum_cexp_neg_pi_mul_add_sq {t : ℝ} (ht : 0 < t) (v : ℝ) :
    (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * ((n : ℂ) + (v : ℂ)) ^ 2)) =
      (1 / Real.sqrt t : ℂ) * ∑' n : ℤ,
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (v : ℂ) -
          (Real.pi : ℂ) * (n : ℂ) ^ 2 / (t : ℂ)) := by
  have ha : 0 < (1 / (t : ℂ)).re := by
    have h1 : (1 / (t : ℂ)) = ((1 / t : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.ofReal_re]
    exact div_pos one_pos ht
  have hps := Complex.tsum_exp_neg_quadratic ha (-Complex.I * (v : ℂ))
  have hlhs : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (1 / (t : ℂ)) * (n : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * (-Complex.I * (v : ℂ)) * (n : ℂ))) =
      ∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (v : ℂ) -
        (Real.pi : ℂ) * (n : ℂ) ^ 2 / (t : ℂ)) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    congr 1
    simp only [Equiv.neg_apply, Int.cast_neg]
    ring
  have hsqrt : (1 / (t : ℂ)) ^ (1 / 2 : ℂ) = (1 / Real.sqrt t : ℂ) := by
    have h1 : (1 / (t : ℂ)) = ((1 / t : ℝ) : ℂ) := by push_cast; rfl
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2, ← Complex.ofReal_cpow (div_pos one_pos ht).le, ← Real.sqrt_eq_rpow,
      Real.sqrt_div one_pos.le, Real.sqrt_one]
    push_cast; rfl
  have hrhs : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / (1 / (t : ℂ)) *
      ((n : ℂ) + Complex.I * (-Complex.I * (v : ℂ))) ^ 2)) =
      ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * ((n : ℂ) + (v : ℂ)) ^ 2) := by
    refine tsum_congr fun n ↦ ?_
    congr 1
    have hI : Complex.I * (-Complex.I * (v : ℂ)) = (v : ℂ) := by
      calc Complex.I * (-Complex.I * (v : ℂ)) = -(Complex.I * Complex.I) * (v : ℂ) := by ring
        _ = (v : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hI, div_div_eq_mul_div, div_one]
  rw [hlhs, hsqrt, hrhs] at hps
  have hsqne : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  calc (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * ((n : ℂ) + (v : ℂ)) ^ 2))
      = (1 / Real.sqrt t : ℂ) *
          ((1 / (1 / Real.sqrt t : ℂ)) *
            ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * ((n : ℂ) + (v : ℂ)) ^ 2)) := by
        field_simp [hsqne]
    _ = (1 / Real.sqrt t : ℂ) * ∑' n : ℤ,
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (v : ℂ) -
            (Real.pi : ℂ) * (n : ℂ) ^ 2 / (t : ℂ)) := by
        rw [← hps]

/-- Shifted Gaussian Poisson summation in real cosine form for `0 < t`. -/
theorem tsum_exp_neg_pi_mul_add_sq {t : ℝ} (ht : 0 < t) (v : ℝ) :
    (∑' n : ℤ, Real.exp (-Real.pi * t * ((n : ℝ) + v) ^ 2)) =
      (1 / Real.sqrt t) * ∑' n : ℤ,
        Real.cos (2 * Real.pi * (n : ℝ) * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) := by
  have h := congrArg Complex.re (tsum_cexp_neg_pi_mul_add_sq ht v)
  have hL : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * ((n : ℂ) + (v : ℂ)) ^ 2)).re =
      ∑' n : ℤ, Real.exp (-Real.pi * t * ((n : ℝ) + v) ^ 2) := by
    change Complex.reCLM (∑' n : ℤ, _) = _
    rw [Complex.reCLM.map_tsum (summable_cexp_neg_pi_mul_add_sq ht v)]
    refine tsum_congr fun n ↦ ?_
    have harg : -(Real.pi : ℂ) * (t : ℂ) * ((n : ℂ) + (v : ℂ)) ^ 2 =
        ((-Real.pi * t * ((n : ℝ) + v) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [Complex.reCLM_apply, harg, Complex.exp_ofReal_re]
  have hR : ((1 / Real.sqrt t : ℂ) * ∑' n : ℤ,
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (v : ℂ) -
        (Real.pi : ℂ) * (n : ℂ) ^ 2 / (t : ℂ))).re =
      (1 / Real.sqrt t) * ∑' n : ℤ,
        Real.cos (2 * Real.pi * (n : ℝ) * v) * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) := by
    have hcoeff : (1 / Real.sqrt t : ℂ) = ((1 / Real.sqrt t : ℝ) : ℂ) := by push_cast; rfl
    rw [hcoeff, Complex.re_ofReal_mul]
    congr 1
    change Complex.reCLM (∑' n : ℤ, _) = _
    rw [Complex.reCLM.map_tsum (summable_cexp_two_pi_I_mul_sub ht v)]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.reCLM_apply]
    exact cexp_two_pi_I_mul_sub_re n
  linarith

/-! ### Modified Bessel-$K$ Mellin/Laplace Integral -/

private lemma scale_besselK_exponent {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) (_hu : 0 < u) :
    -β / (Real.sqrt (β / α) * u) - α * (Real.sqrt (β / α) * u) =
      -((2 * Real.sqrt (β * α)) / 2) * (u + u⁻¹) := by
  have hk : 0 < Real.sqrt (β / α) := Real.sqrt_pos.mpr (div_pos hβ hα)
  have h1 : β / Real.sqrt (β / α) = Real.sqrt (β * α) := by
    rw [← Real.sqrt_sq (div_pos hβ hk).le, div_pow, Real.sq_sqrt (div_pos hβ hα).le]
    congr 1; field_simp [hα.ne', hβ.ne']
  have h2 : α * Real.sqrt (β / α) = Real.sqrt (β * α) := by
    rw [← Real.sqrt_sq (mul_pos hα hk).le, mul_pow, Real.sq_sqrt (div_pos hβ hα).le]
    congr 1; field_simp [hα.ne', hβ.ne']
  calc -β / (Real.sqrt (β / α) * u) - α * (Real.sqrt (β / α) * u)
      = -(β / Real.sqrt (β / α)) * u⁻¹ - (α * Real.sqrt (β / α)) * u := by
        rw [neg_div, div_mul_eq_div_div, div_eq_mul_inv]; ring
    _ = -((2 * Real.sqrt (β * α)) / 2) * (u + u⁻¹) := by
        rw [h1, h2]; ring

/-- Integrability of `x ↦ x ^ (ν - 1) * exp (-β / x - α * x)` on `(0, ∞)` for `0 < α, β`. -/
theorem integrableOn_rpow_mul_exp_neg_div_sub_mul (ν : ℝ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ x ^ (ν - 1) * Real.exp (-β / x - α * x)) (Set.Ioi 0) := by
  set k : ℝ := Real.sqrt (β / α)
  set z : ℝ := 2 * Real.sqrt (β * α)
  have hk : 0 < k := Real.sqrt_pos.mpr (div_pos hβ hα)
  have hz : 0 < z := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hβ hα))
  have hiff := integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ x ^ (ν - 1) * Real.exp (-β / x - α * x)) 0 hk
  rw [mul_zero] at hiff
  refine hiff.mp ?_
  refine IntegrableOn.congr_fun ((Real.integrableOn_bassetMacdonald ν hz).const_mul (k ^ (ν - 1)))
    (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow hk.le hu.le, scale_besselK_exponent hα hβ hu, mul_assoc]

/-- Gradshteyn–Ryzhik Mellin/Laplace integral representation for `Real.besselK`:
`∫ x in Ioi 0, x ^ (ν - 1) * exp (-β / x - α * x) = 2 * (β / α) ^ (ν / 2) * K_ν(2 √(β α))`. -/
theorem integral_rpow_mul_exp_neg_div_sub_mul (ν : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (ν - 1) * Real.exp (-β / x - α * x) =
      2 * (β / α) ^ (ν / 2) * Real.besselK ν (2 * Real.sqrt (β * α)) := by
  set k : ℝ := Real.sqrt (β / α)
  set z : ℝ := 2 * Real.sqrt (β * α)
  have hk : 0 < k := Real.sqrt_pos.mpr (div_pos hβ hα)
  have hz : 0 < z := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hβ hα))
  have hsub := integral_comp_mul_left_Ioi'
    (fun x : ℝ ↦ x ^ (ν - 1) * Real.exp (-β / x - α * x)) 0 hk
  rw [mul_zero, smul_eq_mul] at hsub
  rw [← hsub]
  have hcongr : (∫ x in Set.Ioi (0 : ℝ),
      (k * x) ^ (ν - 1) * Real.exp (-β / (k * x) - α * (k * x))) =
      k ^ (ν - 1) * ∫ u in Set.Ioi (0 : ℝ),
        u ^ (ν - 1) * Real.exp (-(z / 2) * (u + u⁻¹)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [Real.mul_rpow hk.le hu.le, scale_besselK_exponent hα hβ hu, mul_assoc]
  rw [hcongr]
  have hK := Real.besselK_eq_basset_integral ν hz
  have hpow : k * k ^ (ν - 1) = (β / α) ^ (ν / 2) := by
    calc k * k ^ (ν - 1) = k ^ (1 : ℝ) * k ^ (ν - 1) := by rw [Real.rpow_one]
      _ = k ^ (1 + (ν - 1)) := (Real.rpow_add hk _ _).symm
      _ = (Real.sqrt (β / α)) ^ ν := by rw [show 1 + (ν - 1) = ν by ring]
      _ = ((β / α) ^ (1 / 2 : ℝ)) ^ ν := by rw [Real.sqrt_eq_rpow]
      _ = (β / α) ^ (ν / 2) := by rw [← Real.rpow_mul (div_pos hβ hα).le]; ring_nf
  calc k * (k ^ (ν - 1) * ∫ u in Set.Ioi (0 : ℝ),
        u ^ (ν - 1) * Real.exp (-(z / 2) * (u + u⁻¹)))
      = (k * k ^ (ν - 1)) * (2 * Real.besselK ν z) := by rw [hK]; ring
    _ = 2 * (β / α) ^ (ν / 2) * Real.besselK ν z := by rw [hpow]; ring

/-- Complex-valued Gradshteyn–Ryzhik Mellin/Laplace integral for real order `s : ℝ`. -/
theorem integral_cpow_mul_exp_neg_div_sub_mul (s α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ ((s : ℂ) - 1) * (Real.exp (-β / x - α * x) : ℂ) =
      ((2 * (β / α) ^ (s / 2) * Real.besselK s (2 * Real.sqrt (β * α)) : ℝ) : ℂ) := by
  have hcongr : (∫ x in Set.Ioi (0 : ℝ),
      (x : ℂ) ^ ((s : ℂ) - 1) * (Real.exp (-β / x - α * x) : ℂ)) =
      ∫ x in Set.Ioi (0 : ℝ),
        ((x ^ (s - 1) * Real.exp (-β / x - α * x) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hs1 : ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hs1, ← Complex.ofReal_cpow hx.le, Complex.ofReal_mul]
  rw [hcongr, integral_complex_ofReal, integral_rpow_mul_exp_neg_div_sub_mul s hα hβ]

/-! ### Bessel $K_1$ Uniform Bound -/

/-- Derivative of `x ↦ x * K₁(x)` on `(0, ∞)` is `-x * K₀(x)`. -/
theorem hasDerivAt_mul_besselK_one {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x : ℝ ↦ x * Real.besselK 1 x) (-z * Real.besselK 0 z) z := by
  have hd := (hasDerivAt_id z).mul (Real.hasDerivAt_besselK 1 hz)
  have hrec := Real.besselK_add_one_sub_besselK_sub_one 1 hz
  norm_num at hrec
  refine hd.congr_deriv ?_
  norm_num
  field_simp [hz.ne'] at hrec ⊢
  linarith

/-- Uniform bound `z * K₁(z) ≤ 1` for all `0 < z`. -/
theorem mul_besselK_one_le_one {z : ℝ} (hz : 0 < z) : z * Real.besselK 1 z ≤ 1 := by
  have hant : AntitoneOn (fun x : ℝ ↦ x * Real.besselK 1 x) (Set.Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (f' := fun x ↦ -x * Real.besselK 0 x) ?_ ?_ ?_
    · exact fun x (hx : 0 < x) ↦ (hasDerivAt_mul_besselK_one hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [isOpen_Ioi.interior_eq] at hx
      exact (hasDerivAt_mul_besselK_one hx).hasDerivWithinAt
    · intro x hx
      rw [isOpen_Ioi.interior_eq] at hx
      have hx' : 0 < x := hx
      have hk0 : 0 < Real.besselK 0 x := Real.besselK_pos 0 hx'
      nlinarith
  have hlim : Tendsto (fun x : ℝ ↦ x * Real.besselK 1 x) (𝓝[>] 0) (𝓝 1) := by
    have h0 := Real.tendsto_rpow_mul_besselK_nhdsGT_zero one_pos
    simpa using h0
  have hev : ∀ᶠ x in 𝓝[>] 0, z * Real.besselK 1 z ≤ x * Real.besselK 1 x := by
    filter_upwards [Ioo_mem_nhdsGT hz] with x hx
    exact hant hx.1 hz hx.2.le
  exact ge_of_tendsto hlim hev

/-! ### Analyticity and $0$-Derivative of Mellin Transforms -/

private lemma aestronglyMeasurable_ofReal_cpow (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ c) (volume.restrict (Set.Ioi 0)) :=
  ContinuousOn.aestronglyMeasurable
    (fun t (ht : 0 < t) ↦
      (Complex.continuousAt_ofReal_cpow_const t c (Or.inr ht.ne')).continuousWithinAt)
    measurableSet_Ioi

private lemma aestronglyMeasurable_ofReal_log_mul_cpow (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (Real.log t : ℂ) * (t : ℂ) ^ c)
      (volume.restrict (Set.Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  have hlog : ContinuousAt (fun x : ℝ ↦ (Real.log x : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht.ne')
  have hcpow : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ c) t :=
    Complex.continuousAt_ofReal_cpow_const t c (Or.inr ht.ne')
  exact (hlog.mul hcpow).continuousWithinAt

private lemma norm_le_mul_exp_neg_div_sub_mul {g : ℝ → ℂ} {C c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h0 : ∀ t ∈ Set.Ioc 0 1, ‖g t‖ ≤ C * Real.exp (-c₀ / t))
    (h1 : ∀ t ∈ Set.Ioi 1, ‖g t‖ ≤ C * Real.exp (-c₁ * t))
    {t : ℝ} (ht : 0 < t) :
    ‖g t‖ ≤ max C 0 * Real.exp (max c₀ c₁) * Real.exp (-c₀ / t - c₁ * t) := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have hg := h0 t ⟨ht, ht1⟩
    have hC : C * Real.exp (-c₀ / t) ≤ max C 0 * Real.exp (-c₀ / t) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    have hpow : 1 ≤ Real.exp (max c₀ c₁ - c₁ * t) := by
      rw [Real.one_le_exp_iff]
      have : c₁ * t ≤ c₁ := mul_le_of_le_one_right hc₁.le ht1
      linarith [le_max_right c₀ c₁]
    have heq : Real.exp (-c₀ / t) * Real.exp (max c₀ c₁ - c₁ * t) =
        Real.exp (max c₀ c₁) * Real.exp (-c₀ / t - c₁ * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc ‖g t‖ ≤ max C 0 * Real.exp (-c₀ / t) := hg.trans hC
      _ ≤ max C 0 * (Real.exp (-c₀ / t) * Real.exp (max c₀ c₁ - c₁ * t)) :=
          mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_right (Real.exp_pos _).le hpow) (le_max_right _ _)
      _ = max C 0 * Real.exp (max c₀ c₁) * Real.exp (-c₀ / t - c₁ * t) := by
          rw [heq]; ring
  · have hg := h1 t ht1
    have hC : C * Real.exp (-c₁ * t) ≤ max C 0 * Real.exp (-c₁ * t) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    have hpow : 1 ≤ Real.exp (max c₀ c₁ - c₀ / t) := by
      rw [Real.one_le_exp_iff]
      have : c₀ / t ≤ c₀ := div_le_self hc₀.le ht1.le
      linarith [le_max_left c₀ c₁]
    have heq : Real.exp (-c₁ * t) * Real.exp (max c₀ c₁ - c₀ / t) =
        Real.exp (max c₀ c₁) * Real.exp (-c₀ / t - c₁ * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc ‖g t‖ ≤ max C 0 * Real.exp (-c₁ * t) := hg.trans hC
      _ ≤ max C 0 * (Real.exp (-c₁ * t) * Real.exp (max c₀ c₁ - c₀ / t)) :=
          mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_right (Real.exp_pos _).le hpow) (le_max_right _ _)
      _ = max C 0 * Real.exp (max c₀ c₁) * Real.exp (-c₀ / t - c₁ * t) := by
          rw [heq]; ring

private lemma abs_log_mul_rpow_le {t a b : ℝ} (ht : 0 < t) (ha : a - 1 ≤ b) (hb : b ≤ a + 1) :
    |Real.log t| * t ^ (b - 1) ≤ t ^ ((a - 2) - 1) + t ^ ((a + 2) - 1) := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have hlog : |Real.log t| ≤ t ^ (-1 : ℝ) := by
      rw [abs_of_nonpos (Real.log_nonpos ht.le ht1), ← Real.log_inv, Real.rpow_neg_one]
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr ht)]
    have hrpow : t ^ (b - 1) ≤ t ^ (a - 2) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
    have hmul : |Real.log t| * t ^ (b - 1) ≤ t ^ ((a - 2) - 1) := by
      calc |Real.log t| * t ^ (b - 1)
          ≤ t ^ (-1 : ℝ) * t ^ (a - 2) :=
            mul_le_mul hlog hrpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _)
        _ = t ^ (-1 + (a - 2)) := (Real.rpow_add ht _ _).symm
        _ = t ^ ((a - 2) - 1) := by ring_nf
    exact hmul.trans (le_add_of_nonneg_right (Real.rpow_nonneg ht.le _))
  · have hlog : |Real.log t| ≤ t ^ (1 : ℝ) := by
      rw [abs_of_nonneg (Real.log_nonneg ht1.le), Real.rpow_one]
      linarith [Real.log_le_sub_one_of_pos ht]
    have hrpow : t ^ (b - 1) ≤ t ^ a :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hmul : |Real.log t| * t ^ (b - 1) ≤ t ^ ((a + 2) - 1) := by
      calc |Real.log t| * t ^ (b - 1)
          ≤ t ^ (1 : ℝ) * t ^ a :=
            mul_le_mul hlog hrpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _)
        _ = t ^ (1 + a) := (Real.rpow_add ht _ _).symm
        _ = t ^ ((a + 2) - 1) := by ring_nf
    exact hmul.trans (le_add_of_nonneg_left (Real.rpow_nonneg ht.le _))

/-- Integrability of the Mellin integrand `t ↦ t ^ (s - 1) * g t` on `(0, ∞)` for every `s : ℂ`
when `g` decays exponentially as `t → 0⁺` and `t → ∞`. -/
theorem integrableOn_cpow_mul_of_decay {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    {C c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h0 : ∀ t ∈ Set.Ioc 0 1, ‖g t‖ ≤ C * Real.exp (-c₀ / t))
    (h1 : ∀ t ∈ Set.Ioi 1, ‖g t‖ ≤ C * Real.exp (-c₁ * t)) (s : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * g t) (Set.Ioi 0) := by
  set M : ℝ := max C 0 * Real.exp (max c₀ c₁)
  have hdom : IntegrableOn
      (fun t : ℝ ↦ M * (t ^ (s.re - 1) * Real.exp (-c₀ / t - c₁ * t))) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_div_sub_mul s.re hc₁ hc₀).const_mul M
  refine hdom.mono' ((aestronglyMeasurable_ofReal_cpow (s - 1)).mul hg_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  have hg := norm_le_mul_exp_neg_div_sub_mul hc₀ hc₁ h0 h1 ht
  calc t ^ (s.re - 1) * ‖g t‖
      ≤ t ^ (s.re - 1) * (M * Real.exp (-c₀ / t - c₁ * t)) :=
        mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg ht.le _)
    _ = M * (t ^ (s.re - 1) * Real.exp (-c₀ / t - c₁ * t)) := by ring

/-- Derivative under the integral sign for Mellin transforms of rapidly decaying kernels. -/
theorem hasDerivAt_mellin_of_decay {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    {C c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h0 : ∀ t ∈ Set.Ioc 0 1, ‖g t‖ ≤ C * Real.exp (-c₀ / t))
    (h1 : ∀ t ∈ Set.Ioi 1, ‖g t‖ ≤ C * Real.exp (-c₁ * t)) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * g t)
      (∫ t in Set.Ioi (0 : ℝ), (Real.log t : ℂ) * (t : ℂ) ^ (s - 1) * g t) s := by
  set M : ℝ := max C 0 * Real.exp (max c₀ c₁)
  let F : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ (z - 1) * g t
  let F' : ℂ → ℝ → ℂ := fun z t ↦ (Real.log t : ℂ) * (t : ℂ) ^ (z - 1) * g t
  let bound : ℝ → ℝ := fun t ↦
    M * ((t ^ ((s.re - 2) - 1) + t ^ ((s.re + 2) - 1)) * Real.exp (-c₀ / t - c₁ * t))
  have hb_int : IntegrableOn bound (Set.Ioi 0) := by
    have hA := integrableOn_rpow_mul_exp_neg_div_sub_mul (s.re - 2) hc₁ hc₀
    have hB := integrableOn_rpow_mul_exp_neg_div_sub_mul (s.re + 2) hc₁ hc₀
    refine IntegrableOn.congr_fun ((hA.add hB).const_mul M) (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [bound, Pi.add_apply]; ring
  have hF_meas : ∀ᶠ z in 𝓝 s,
      AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) :=
    Eventually.of_forall fun z ↦ (aestronglyMeasurable_ofReal_cpow (z - 1)).mul hg_meas
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (Set.Ioi 0)) :=
    (aestronglyMeasurable_ofReal_log_mul_cpow (s - 1)).mul hg_meas
  have hbound : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      ∀ z ∈ Metric.ball s 1, ‖F' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
    have hdist : ‖z - s‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
    have hre : |z.re - s.re| ≤ 1 := (Complex.abs_re_le_norm (z - s)).trans hdist.le
    have ha : s.re - 1 ≤ z.re := by linarith [(abs_le.mp hre).1]
    have hb : z.re ≤ s.re + 1 := by linarith [(abs_le.mp hre).2]
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
    have h1' := abs_log_mul_rpow_le ht ha hb
    have h2' := norm_le_mul_exp_neg_div_sub_mul hc₀ hc₁ h0 h1 ht
    calc |Real.log t| * t ^ (z.re - 1) * ‖g t‖
        ≤ (t ^ ((s.re - 2) - 1) + t ^ ((s.re + 2) - 1)) *
            (M * Real.exp (-c₀ / t - c₁ * t)) :=
          mul_le_mul h1' h2' (norm_nonneg _) (by positivity)
      _ = M * ((t ^ ((s.re - 2) - 1) + t ^ ((s.re + 2) - 1)) *
            Real.exp (-c₀ / t - c₁ * t)) := by ring
  have hdiff : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      ∀ z ∈ Metric.ball s 1, HasDerivAt (F · t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z _
    have hcp := (((hasDerivAt_id z).sub_const 1).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))).mul_const (g t)
    refine hcp.congr_deriv ?_
    dsimp only [F']
    simp only [id_eq]
    rw [← Complex.ofReal_log ht.le]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s zero_lt_one) hF_meas
    (integrableOn_cpow_mul_of_decay hg_meas hc₀ hc₁ h0 h1 s)
    hF'_meas hbound hb_int hdiff).2

/-- Entire complex analyticity of Mellin transforms of rapidly decaying kernels. -/
theorem analyticOnNhd_mellin_of_decay {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    {C c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h0 : ∀ t ∈ Set.Ioc 0 1, ‖g t‖ ≤ C * Real.exp (-c₀ / t))
    (h1 : ∀ t ∈ Set.Ioi 1, ‖g t‖ ≤ C * Real.exp (-c₁ * t)) :
    AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * g t) Set.univ := by
  refine DifferentiableOn.analyticOnNhd (fun s _ ↦ ?_) isOpen_univ
  exact (hasDerivAt_mellin_of_decay hg_meas hc₀ hc₁ h0 h1 s).differentiableAt.differentiableWithinAt

/-- Derivative of `(Complex.Gamma s)⁻¹ * M s` at `s = 0` equals `M 0` whenever `M` is
differentiable at `0`. -/
theorem hasDerivAt_inv_gamma_mul_zero {M : ℂ → ℂ} (hM : DifferentiableAt ℂ M 0) :
    HasDerivAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹ * M s) (M 0) 0 := by
  have hG := Complex.hasDerivAt_inv_Gamma_neg_nat 0
  simp only [Nat.cast_zero, neg_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at hG
  refine (hG.mul hM.hasDerivAt).congr_deriv ?_
  rw [Complex.Gamma_zero, inv_zero, zero_mul, add_zero, one_mul]

/-- Local analyticity of `(Complex.Gamma z)⁻¹ * M z` wherever `M` is analytic. -/
theorem analyticAt_inv_gamma_mul {M : ℂ → ℂ} {s : ℂ} (hM : AnalyticAt ℂ M s) :
    AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹ * M z) s :=
  (Complex.differentiable_one_div_Gamma.analyticAt s).mul hM

/-- Gamma-shift cancellation `(Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1) = (s - 1)⁻¹` away
from the poles `s = 1 - n` (`n : ℕ`) of `Complex.Gamma (s - 1)`. -/
theorem inv_gamma_mul_gamma_sub_one_eq {s : ℂ} (hs : ∀ n : ℕ, s - 1 ≠ -(n : ℂ)) :
    (Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1) = (s - 1)⁻¹ := by
  have hs1 : s - 1 ≠ 0 := by simpa using hs 0
  have hG1 : Complex.Gamma (s - 1) ≠ 0 := Complex.Gamma_ne_zero hs
  have hrec : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    simpa [sub_add_cancel] using Complex.Gamma_add_one (s - 1) hs1
  rw [hrec, mul_inv, mul_assoc, inv_mul_cancel₀ hG1, mul_one]

/-- Gamma-shift cancellation `(Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1) = (s - 1)⁻¹` on the
half-plane `1 < s.re`. -/
theorem inv_gamma_mul_gamma_sub_one_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1) = (s - 1)⁻¹ := by
  refine inv_gamma_mul_gamma_sub_one_eq fun n h ↦ ?_
  have hre : s.re - 1 = -(n : ℝ) := by
    simpa [Complex.sub_re, Complex.one_re, Complex.neg_re] using congrArg Complex.re h
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- Explicit value `Complex.Gamma (-1 / 2) = -2 * √Real.pi`. -/
theorem gamma_neg_one_half : Complex.Gamma (-1 / 2) = -2 * (Real.sqrt Real.pi : ℂ) := by
  have hrec := Complex.Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
  have hhalf : (-1 / 2 : ℂ) + 1 = 1 / 2 := by ring
  rw [hhalf, Complex.Gamma_one_half_eq] at hrec
  have hsqrt : ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt Real.pi : ℂ) := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  rw [hsqrt] at hrec
  calc Complex.Gamma (-1 / 2) = -2 * ((-1 / 2 : ℂ) * Complex.Gamma (-1 / 2)) := by ring
    _ = -2 * (Real.sqrt Real.pi : ℂ) := by rw [← hrec]

/-- Derivative of `(Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1 / 2)` at `s = 0` equals
`Complex.Gamma (-1 / 2)`. -/
theorem hasDerivAt_inv_gamma_mul_gamma_sub_half_zero :
    HasDerivAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1 / 2))
      (Complex.Gamma (-1 / 2)) 0 := by
  have hne : ∀ n : ℕ, (0 : ℂ) - 1 / 2 ≠ -(n : ℂ) := by
    intro n h
    have hre : (2⁻¹ : ℝ) = (n : ℝ) := by simpa using congrArg Complex.re h
    rcases n with _ | n
    · norm_num at hre
    · have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
  have hsub : AnalyticAt ℂ (fun s : ℂ ↦ s - 1 / 2) 0 :=
    (analyticAt_id (𝕜 := ℂ) (E := ℂ) (z := (0 : ℂ))).sub
      (analyticAt_const (v := (1 / 2 : ℂ)))
  have hA : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gamma (s - 1 / 2)) 0 :=
    (Complex.analyticAt_Gamma hne).comp (f := fun s : ℂ ↦ s - 1 / 2) hsub
  have hd := hasDerivAt_inv_gamma_mul_zero hA.differentiableAt
  rwa [show (0 : ℂ) - 1 / 2 = -1 / 2 by ring] at hd

end Papers.arxiv_1302_4497
