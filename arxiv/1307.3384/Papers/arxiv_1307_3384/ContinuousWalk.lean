module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutaka Shikano, "From Discrete Time Quantum
   Walk to Continuous Time Quantum Walk in Limit Distribution", arXiv:1307.3384 (v1),
   https://arxiv.org/abs/1307.3384v1, DOI: https://doi.org/10.1166/jctn.2013.3097. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.Distributions.Arcsine.PDF

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Arcsine.Cdf

/-!
# Continuous Time Quantum Walk and Arcsine Weak Limit

Formalization of Section 5.1 (`shikano3.tex:462-540`) of Yutaka Shikano,
"From Discrete Time Quantum Walk to Continuous Time Quantum Walk in Limit Distribution"
(`arXiv:1307.3384v1`), proved under standard Lean axioms.

## Main declarations

* `ctqwAmp`, `ctqwAmp_zero`, `hasDerivAt_ctqwAmp`, `ctqwAmp_pde`, `hasSum_normSq_ctqwAmp`:
  wavefunction `Ψ_t^{(C)}(x)`, discretized Schrödinger PDE (Equation (30)), and `ℓ²` norm.
* `ctqwFourier`, `hasDerivAt_ctqwFourier`, `ctqwFourier_ode`, `hasSum_ctqwAmp_fourier`,
  `ctqwAmp_eq_fourierIntegral`: spatial Fourier solution `exp(i |γ| t cos(k + arg γ))`.
* `ctqwPMF`, `ctqwRealMeasure`, `ctqwRealMeasure_singleton_int`, `charFun_ctqwRealMeasure`:
  position law of `X_t^{(C)}` and its characteristic function.
* `symmetricArcsineMeasure`, `symmetricArcsineDensityReal`, `cdf_symmetricArcsineMeasure`,
  `symmetricArcsineMeasure_eq_withDensity`, `symmetricArcsineMeasure_Iic`,
  `charFun_symmetricArcsineMeasure`, `ctqw_arcsine_cdf_typo_counterexample`: arcsine law
  `Z(γ)`, density (Equation (32)), repaired CDF, Equation (33) `|γ| ≤ 1` branch typo note, and
  `J_0(|γ| τ)`.
* `ctqw_charFun_tendsto`, `ctqw_weak_limit`: Konno's CTQW weak limit (Theorem 5.1).
-/

public section

noncomputable section

open Complex MeasureTheory Filter ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_1307_3384

/-! ### CTQW Wavefunction and Discretized Schrödinger Equation -/

private lemma two_pi_ne_zero_complex : (2 * Real.pi : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- Exact wavefunction `Ψ_t^{(C)}(x) = e^{i x arg γ} i^{|x|} J_{|x|}(|γ| t)` of the
one-dimensional continuous time quantum walk on `ℤ` with hopping parameter `γ : ℂ`. -/
def ctqwAmp (γ : ℂ) (t : ℝ) (x : ℤ) : ℂ :=
  Complex.exp (Complex.I * (x : ℂ) * (Complex.arg γ : ℂ)) * Complex.I ^ x.natAbs *
    (Real.besselJ x.natAbs (‖γ‖ * t) : ℂ)

/-- Unfolding formula for `ctqwAmp`. -/
theorem ctqwAmp_def :
    ctqwAmp = fun (γ : ℂ) (t : ℝ) (x : ℤ) =>
      Complex.exp (Complex.I * (x : ℂ) * (Complex.arg γ : ℂ)) * Complex.I ^ x.natAbs *
        (Real.besselJ x.natAbs (‖γ‖ * t) : ℂ) := by rfl

/-- Evaluation formula for `ctqwAmp`. -/
@[simp] theorem ctqwAmp_apply (γ : ℂ) (t : ℝ) (x : ℤ) :
    ctqwAmp γ t x =
      Complex.exp (Complex.I * (x : ℂ) * (Complex.arg γ : ℂ)) * Complex.I ^ x.natAbs *
        (Real.besselJ x.natAbs (‖γ‖ * t) : ℂ) := by rfl

/-- Initial condition `Ψ_0^{(C)}(x) = δ_{x, 0}` (`shikano3.tex:475`). -/
theorem ctqwAmp_zero (γ : ℂ) (x : ℤ) :
    ctqwAmp γ 0 x = if x = 0 then 1 else 0 := by
  rw [ctqwAmp_apply, mul_zero, Real.besselJ_zero]; by_cases hx : x = 0 <;> simp [hx]

/-- Modulus of the CTQW wavefunction at `(t, x)`: `|Ψ_t^{(C)}(x)| = |J_{|x|}(|γ| t)|`. -/
theorem norm_ctqwAmp (γ : ℂ) (t : ℝ) (x : ℤ) :
    ‖ctqwAmp γ t x‖ = |Real.besselJ x.natAbs (‖γ‖ * t)| := by
  rw [ctqwAmp_apply, norm_mul, norm_mul, Complex.norm_exp]; simp [Real.norm_eq_abs]

private lemma besselJ_natAbs_sq_eq (x : ℤ) (r : ℝ) :
    Real.besselJ x.natAbs r ^ 2 = Real.besselJ (x : ℝ) r ^ 2 := by
  rcases Int.natAbs_eq x with hx | hx
  · conv_rhs => rw [hx, Int.cast_natCast]
  · conv_rhs => rw [hx, Int.cast_neg, Int.cast_natCast]
    have hneg : Real.besselJ (-(x.natAbs : ℝ)) r =
        (-1 : ℝ) ^ (x.natAbs : ℤ) * Real.besselJ (x.natAbs : ℝ) r := by
      simpa using Real.besselJ_neg_int (x.natAbs : ℤ) r
    rw [hneg, mul_pow, show ((-1 : ℝ) ^ (x.natAbs : ℤ)) ^ 2 = 1 by
      rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul]; norm_num, one_mul]

private lemma besselJ_natAbs_sub_one_mul (x : ℤ) (r : ℝ) :
    Complex.I ^ x.natAbs *
        ((Real.besselJ ((x.natAbs : ℝ) - 1) r - Real.besselJ ((x.natAbs : ℝ) + 1) r) / 2 : ℂ) =
      Complex.I *
        ((Complex.I ^ (x - 1).natAbs * (Real.besselJ (x - 1).natAbs r : ℂ) +
          Complex.I ^ (x + 1).natAbs * (Real.besselJ (x + 1).natAbs r : ℂ)) / 2) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hm1 : Real.besselJ (-1 : ℝ) r = -Real.besselJ (1 : ℝ) r := by
      simpa using Real.besselJ_neg_int 1 r
    rw [Int.natAbs_zero, Nat.cast_zero, zero_sub, zero_add, pow_zero, one_mul, hm1,
      Complex.ofReal_neg, show (0 - 1 : ℤ).natAbs = 1 from rfl,
      show (0 + 1 : ℤ).natAbs = 1 from rfl, pow_one, Nat.cast_one]
    ring_nf; rw [Complex.I_sq]; ring
  · set n := x.natAbs - 1
    have hnat0 : x.natAbs = n + 1 := by omega
    have hI2 : Complex.I ^ (n + 2) = -Complex.I ^ n := by rw [pow_add, Complex.I_sq]; ring
    rw [show ((x.natAbs : ℝ) - 1) = (n : ℝ) by rw [hnat0]; push_cast; ring,
      show ((x.natAbs : ℝ) + 1) = ((n + 2 : ℕ) : ℝ) by rw [hnat0]; push_cast; ring, hnat0]
    have hsub : ((x - 1).natAbs = n + 2 ∧ (x + 1).natAbs = n) ∨
        ((x - 1).natAbs = n ∧ (x + 1).natAbs = n + 2) := by omega
    rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, pow_succ Complex.I n, hI2] <;> ring

private lemma star_eq_norm_mul_exp_neg_arg (γ : ℂ) :
    star γ = (‖γ‖ : ℂ) * Complex.exp (-Complex.I * (Complex.arg γ : ℂ)) := by
  have h := congrArg (starRingEnd ℂ) (Complex.norm_mul_exp_arg_mul_I γ)
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I] at h
  rw [Complex.star_def, ← h]; congr 2; ring

private lemma mul_exp_arg_eq (γ : ℂ) (x : ℤ) :
    γ * Complex.exp (Complex.I * ((x - 1 : ℤ) : ℂ) * (Complex.arg γ : ℂ)) =
      (‖γ‖ : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (Complex.arg γ : ℂ)) := by
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I γ]
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma star_mul_exp_arg_eq (γ : ℂ) (x : ℤ) :
    star γ * Complex.exp (Complex.I * ((x + 1 : ℤ) : ℂ) * (Complex.arg γ : ℂ)) =
      (‖γ‖ : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (Complex.arg γ : ℂ)) := by
  rw [star_eq_norm_mul_exp_neg_arg, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Exact time derivative of `ctqwAmp γ t x`: `Ψ_t^{(C)}(x)` solves the discretized Schrödinger
equation (Equation (30), `shikano3.tex:472-473`) for all `γ : ℂ`, `t : ℝ`, `x : ℤ`. -/
theorem hasDerivAt_ctqwAmp (γ : ℂ) (t : ℝ) (x : ℤ) :
    HasDerivAt (fun s : ℝ => ctqwAmp γ s x)
      (Complex.I * ((γ * ctqwAmp γ t (x - 1) + star γ * ctqwAmp γ t (x + 1)) / 2)) t := by
  have hreal : HasDerivAt (fun s : ℝ => Real.besselJ (x.natAbs : ℤ) (‖γ‖ * s))
      (((Real.besselJ ((x.natAbs : ℝ) - 1) (‖γ‖ * t) -
          Real.besselJ ((x.natAbs : ℝ) + 1) (‖γ‖ * t)) / 2) * ‖γ‖) t :=
    (Real.hasDerivAt_besselJ_int (x.natAbs : ℤ) (‖γ‖ * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul ‖γ‖)
  have hC : HasDerivAt (fun s : ℝ => (Real.besselJ x.natAbs (‖γ‖ * s) : ℂ))
      (((Real.besselJ ((x.natAbs : ℝ) - 1) (‖γ‖ * t) -
          Real.besselJ ((x.natAbs : ℝ) + 1) (‖γ‖ * t)) / 2 * ‖γ‖ : ℝ) : ℂ) t := by
    simpa only [Int.cast_natCast] using hreal.ofReal_comp
  convert hC.const_mul
      (Complex.exp (Complex.I * (x : ℂ) * (Complex.arg γ : ℂ)) * Complex.I ^ x.natAbs) using 1
  · ext s; simp [ctqwAmp_apply]
  · symm; simp only [ctqwAmp_apply, ← mul_assoc, mul_exp_arg_eq, star_mul_exp_arg_eq,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
    rw [show Complex.exp (Complex.I * (x : ℂ) * (Complex.arg γ : ℂ)) * Complex.I ^ x.natAbs *
        (((Real.besselJ ((x.natAbs : ℝ) - 1) (‖γ‖ * t) : ℂ) -
            (Real.besselJ ((x.natAbs : ℝ) + 1) (‖γ‖ * t) : ℂ)) / 2) * (‖γ‖ : ℂ) =
          (‖γ‖ : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (Complex.arg γ : ℂ)) *
            (Complex.I ^ x.natAbs * (((Real.besselJ ((x.natAbs : ℝ) - 1) (‖γ‖ * t) : ℂ) -
              (Real.besselJ ((x.natAbs : ℝ) + 1) (‖γ‖ * t) : ℂ)) / 2)) by ring,
      besselJ_natAbs_sub_one_mul]; ring

/-- Discretized Schrödinger equation (Equation (30), `shikano3.tex:472-473`):
`-i ∂_t Ψ_t^{(C)}(x) = (γ Ψ_t^{(C)}(x - 1) + \overline{γ} Ψ_t^{(C)}(x + 1)) / 2`. -/
theorem ctqwAmp_pde (γ : ℂ) (t : ℝ) (x : ℤ) :
    -Complex.I * deriv (fun s : ℝ => ctqwAmp γ s x) t =
      (γ * ctqwAmp γ t (x - 1) + star γ * ctqwAmp γ t (x + 1)) / 2 := by
  rw [(hasDerivAt_ctqwAmp γ t x).deriv, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- `ℓ²` normalization of the CTQW wavefunction: `∑_{x ∈ ℤ} |Ψ_t^{(C)}(x)|² = 1`. -/
theorem hasSum_normSq_ctqwAmp (γ : ℂ) (t : ℝ) :
    HasSum (fun x : ℤ => ‖ctqwAmp γ t x‖ ^ 2) 1 := by
  refine (Real.hasSum_besselJ_sq (‖γ‖ * t)).congr_fun fun x => ?_
  rw [norm_ctqwAmp, sq_abs, besselJ_natAbs_sq_eq]

/-! ### Spatial Fourier-Space Solution and Inverse Fourier Integral -/

/-- Exact spatial Fourier transform `\hat{Ψ}_t(k) = exp(i |γ| t cos(k + arg γ))`
(`shikano3.tex:519`). -/
def ctqwFourier (γ : ℂ) (t k : ℝ) : ℂ :=
  Complex.exp (Complex.I * ‖γ‖ * t * Real.cos (k + Complex.arg γ))

/-- Unfolding formula for `ctqwFourier`. -/
theorem ctqwFourier_def :
    ctqwFourier = fun (γ : ℂ) (t k : ℝ) =>
      Complex.exp (Complex.I * ‖γ‖ * t * Real.cos (k + Complex.arg γ)) := by rfl

/-- Evaluation formula for `ctqwFourier`. -/
@[simp] theorem ctqwFourier_apply (γ : ℂ) (t k : ℝ) :
    ctqwFourier γ t k = Complex.exp (Complex.I * ‖γ‖ * t * Real.cos (k + Complex.arg γ)) := by rfl

/-- At `t = 0`, the spatial Fourier transform satisfies `\hat{Ψ}_0(k) = 1`. -/
theorem ctqwFourier_zero (γ : ℂ) (k : ℝ) : ctqwFourier γ 0 k = 1 := by
  simp [ctqwFourier_apply]

private lemma continuous_ctqwFourier (γ : ℂ) (t : ℝ) : Continuous (ctqwFourier γ t) := by
  simp_rw [ctqwFourier_def]; fun_prop

/-- Derivative of `ctqwFourier γ · k`, verifying the momentum-space Schrödinger ODE. -/
theorem hasDerivAt_ctqwFourier (γ : ℂ) (t k : ℝ) :
    HasDerivAt (fun s : ℝ => ctqwFourier γ s k)
      (Complex.I * ((γ * Complex.exp (Complex.I * k) * ctqwFourier γ t k +
        star γ * Complex.exp (-Complex.I * k) * ctqwFourier γ t k) / 2)) t := by
  have hlin : HasDerivAt
      (fun s : ℝ => Complex.I * (‖γ‖ : ℂ) * (s : ℂ) * (Real.cos (k + Complex.arg γ) : ℂ))
      (Complex.I * (‖γ‖ : ℂ) * (Real.cos (k + Complex.arg γ) : ℂ)) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
      (Complex.I * (‖γ‖ : ℂ))).mul_const (Real.cos (k + Complex.arg γ) : ℂ)
  convert hlin.cexp using 1
  · ext s; simp [ctqwFourier_apply]
  · have hγ : γ * Complex.exp (Complex.I * k) + star γ * Complex.exp (-Complex.I * k) =
        2 * (‖γ‖ : ℂ) * (Real.cos (k + Complex.arg γ) : ℂ) := by
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I γ]
      rw [star_eq_norm_mul_exp_neg_arg, mul_assoc, ← Complex.exp_add, mul_assoc,
        ← Complex.exp_add, show (Complex.arg γ : ℂ) * Complex.I + Complex.I * (k : ℂ) =
          ((k + Complex.arg γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -Complex.I * (Complex.arg γ : ℂ) + -Complex.I * (k : ℂ) =
          (-((k + Complex.arg γ : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.ofReal_cos, Complex.cos]; ring
    simp only [ctqwFourier_apply]
    linear_combination (Complex.I * Complex.exp (Complex.I * ‖γ‖ * t *
      Real.cos (k + Complex.arg γ)) / 2) * hγ

/-- Momentum-space Schrödinger equation (`shikano3.tex:514`):
`-i ∂_t \hat{Ψ}_t(k) = (γ e^{i k} \hat{Ψ}_t(k) + \overline{γ} e^{-i k} \hat{Ψ}_t(k)) / 2`. -/
theorem ctqwFourier_ode (γ : ℂ) (t k : ℝ) :
    -Complex.I * deriv (fun s : ℝ => ctqwFourier γ s k) t =
      (γ * Complex.exp (Complex.I * k) * ctqwFourier γ t k +
        star γ * Complex.exp (-Complex.I * k) * ctqwFourier γ t k) / 2 := by
  rw [(hasDerivAt_ctqwFourier γ t k).deriv, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg,
    one_mul]

private lemma ctqwAmp_mul_cexp_eq_besselJ (γ : ℂ) (t k : ℝ) (x : ℤ) :
    ctqwAmp γ t x * Complex.exp (Complex.I * (x : ℂ) * k) =
      Complex.besselJ (x : ℂ) ((‖γ‖ * t : ℝ) : ℂ) *
        Complex.exp (Complex.I * (x : ℂ) * ((k + Complex.arg γ + Real.pi / 2 : ℝ) : ℂ)) := by
  have hpi2 : Complex.exp (Complex.I * (x : ℂ) * (Real.pi / 2 : ℂ)) = Complex.I ^ x := by
    rw [mul_comm Complex.I (x : ℂ), mul_assoc, Complex.exp_int_mul,
      show Complex.exp (Complex.I * (Real.pi / 2 : ℂ)) = Complex.I by
        rw [mul_comm, Complex.exp_mul_I]; simp]
  rw [show Complex.exp (Complex.I * (x : ℂ) * ((k + Complex.arg γ + Real.pi / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (x : ℂ) * (Complex.arg γ : ℂ)) *
        Complex.exp (Complex.I * (x : ℂ) * k) * Complex.I ^ x by
      rw [← hpi2, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring,
    ctqwAmp_apply, show (Real.besselJ x.natAbs (‖γ‖ * t) : ℂ) =
      Complex.besselJ (x.natAbs : ℂ) ((‖γ‖ * t : ℝ) : ℂ) by
      simpa using Real.ofReal_besselJ_intCast (x.natAbs : ℤ) (‖γ‖ * t)]
  rcases Int.natAbs_eq x with hx | hx
  · rw [show (x : ℂ) = (x.natAbs : ℂ) by conv_lhs => rw [hx, Int.cast_natCast],
      show Complex.I ^ x = Complex.I ^ x.natAbs by conv_lhs => rw [hx, zpow_natCast]]; ring
  · have hcx : (x : ℂ) = -(x.natAbs : ℂ) := by
      conv_lhs => rw [hx, Int.cast_neg, Int.cast_natCast]
    have hsq : (-1 : ℂ) ^ x.natAbs * (-1 : ℂ) ^ x.natAbs = 1 := by rw [← mul_pow]; norm_num
    rw [show Complex.besselJ (x : ℂ) ((‖γ‖ * t : ℝ) : ℂ) =
          (-1 : ℂ) ^ x.natAbs * Complex.besselJ (x.natAbs : ℂ) ((‖γ‖ * t : ℝ) : ℂ) by
        rw [hcx, ← Int.cast_natCast x.natAbs, Complex.besselJ_neg_int (x.natAbs : ℤ),
          zpow_natCast, Int.cast_natCast],
      show Complex.I ^ x = (-1 : ℂ) ^ x.natAbs * Complex.I ^ x.natAbs by
        nth_rw 1 [hx]; rw [zpow_neg, zpow_natCast, ← inv_pow, Complex.inv_I, neg_pow]]
    linear_combination (Complex.exp (Complex.I * (x : ℂ) * (Complex.arg γ : ℂ)) *
      Complex.I ^ x.natAbs * Complex.besselJ (x.natAbs : ℂ) ((‖γ‖ * t : ℝ) : ℂ) *
      Complex.exp (Complex.I * (x : ℂ) * k)) * hsq.symm

/-- Spatial Fourier series identity (`shikano3.tex:510,519`):
`∑_{x ∈ ℤ} Ψ_t^{(C)}(x) e^{i k x} = exp(i |γ| t cos(k + arg γ))`. -/
theorem hasSum_ctqwAmp_fourier (γ : ℂ) (t k : ℝ) :
    HasSum (fun x : ℤ => ctqwAmp γ t x * Complex.exp (Complex.I * (x : ℂ) * k))
      (ctqwFourier γ t k) := by
  have h := Complex.hasSum_jacobiAnger ((‖γ‖ * t : ℝ) : ℂ) (k + Complex.arg γ + Real.pi / 2)
  rw [Real.sin_add_pi_div_two,
    show Complex.exp (Complex.I * ((‖γ‖ * t : ℝ) : ℂ) * (Real.cos (k + Complex.arg γ) : ℂ)) =
      ctqwFourier γ t k by rw [ctqwFourier_apply]; congr 1; push_cast; ring] at h
  exact h.congr_fun (ctqwAmp_mul_cexp_eq_besselJ γ t k)

private lemma ctqwFourier_mul_periodic (γ : ℂ) (t : ℝ) (x : ℤ) :
    Function.Periodic (fun k : ℝ => ctqwFourier γ t k * Complex.exp (-Complex.I * (x : ℂ) * k))
      (2 * Real.pi) := fun k => by
  dsimp only
  rw [ctqwFourier_apply, ctqwFourier_apply,
    show k + 2 * Real.pi + Complex.arg γ = (k + Complex.arg γ) + 2 * Real.pi by ring,
    Real.cos_add_two_pi,
    show -Complex.I * (x : ℂ) * ((k + 2 * Real.pi : ℝ) : ℂ) =
      -Complex.I * (x : ℂ) * k + (-x : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Inverse spatial Fourier integral representation of `ctqwAmp γ t x` on `[-π, π]`. -/
theorem ctqwAmp_eq_fourierIntegral (γ : ℂ) (t : ℝ) (x : ℤ) :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ k in (-Real.pi)..Real.pi, ctqwFourier γ t k * Complex.exp (-Complex.I * (x : ℂ) * k) =
      ctqwAmp γ t x := by
  let ϕ : ℝ := Complex.arg γ + Real.pi / 2
  let h : ℝ → ℂ := fun θ =>
    Complex.exp (Complex.I * (((‖γ‖ * t : ℝ) : ℂ) * (Real.sin θ : ℂ) - (x : ℂ) * (θ : ℂ)))
  have hper : Function.Periodic h (2 * Real.pi) := fun θ => by
    dsimp only [h]
    rw [Real.sin_add_two_pi, show Complex.I * (((‖γ‖ * t : ℝ) : ℂ) * (Real.sin θ : ℂ) -
        (x : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) = Complex.I * (((‖γ‖ * t : ℝ) : ℂ) *
          (Real.sin θ : ℂ) - (x : ℂ) * (θ : ℂ)) + (-x : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hint : (∫ k in (-Real.pi)..Real.pi, h (k + ϕ)) = ∫ θ in (-Real.pi)..Real.pi, h θ := by
    rw [intervalIntegral.integral_comp_add_right h ϕ]
    simpa [show -Real.pi + ϕ + 2 * Real.pi = Real.pi + ϕ by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      hper.intervalIntegral_add_eq (-Real.pi + ϕ) (-Real.pi)
  have hmul : Complex.exp (Complex.I * (x : ℂ) * (ϕ : ℂ)) *
      Complex.besselJ (x : ℂ) ((‖γ‖ * t : ℝ) : ℂ) = ctqwAmp γ t x := by
    have h0 := ctqwAmp_mul_cexp_eq_besselJ γ t 0 x
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_add] at h0
    rw [h0]; dsimp only [ϕ]; ring
  rw [← hmul, Complex.besselJ_int_eq_integral, mul_left_comm, ← hint]
  congr 1; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun k _ => ?_
  dsimp only [h, ϕ]; rw [ctqwFourier_apply,
    show k + (Complex.arg γ + Real.pi / 2) = (k + Complex.arg γ) + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two]
  simp_rw [← Complex.exp_add]; congr 1; push_cast; ring

/-! ### CTQW Position Probability Measure and Characteristic Function -/

private lemma hasSum_ctqw_normSq_ennreal (γ : ℂ) (t : ℝ) :
    HasSum (fun x : ℤ => ENNReal.ofReal (‖ctqwAmp γ t x‖ ^ 2)) 1 := by
  have hnn : HasSum (fun x : ℤ => (‖ctqwAmp γ t x‖ ^ 2).toNNReal) 1 := by
    rw [← NNReal.hasSum_coe]
    simpa only [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_one] using hasSum_normSq_ctqwAmp γ t
  simpa only [ENNReal.ofReal, ENNReal.coe_one] using ENNReal.hasSum_coe.mpr hnn

/-- Position probability mass function `Pr(X_t^{(C)} = x) = |Ψ_t^{(C)}(x)|²` on `ℤ`. -/
def ctqwPMF (γ : ℂ) (t : ℝ) : PMF ℤ :=
  ⟨fun x => ENNReal.ofReal (‖ctqwAmp γ t x‖ ^ 2), hasSum_ctqw_normSq_ennreal γ t⟩

/-- Unfolding formula for `ctqwPMF` as a function `ℤ → ℝ≥0∞`. -/
theorem ctqwPMF_def (γ : ℂ) (t : ℝ) :
    (ctqwPMF γ t : ℤ → ℝ≥0∞) = fun x => ENNReal.ofReal (‖ctqwAmp γ t x‖ ^ 2) := by rfl

/-- Entry formula for `ctqwPMF`. -/
@[simp] theorem ctqwPMF_apply (γ : ℂ) (t : ℝ) (x : ℤ) :
    ctqwPMF γ t x = ENNReal.ofReal (‖ctqwAmp γ t x‖ ^ 2) := by rfl

/-- Real Borel probability measure of the CTQW position `X_t^{(C)}` on `ℝ`. -/
def ctqwRealMeasure (γ : ℂ) (t : ℝ) : Measure ℝ :=
  (ctqwPMF γ t).toMeasure.map Int.cast

/-- Unfolding formula for `ctqwRealMeasure`. -/
theorem ctqwRealMeasure_def (γ : ℂ) (t : ℝ) :
    ctqwRealMeasure γ t = (ctqwPMF γ t).toMeasure.map Int.cast := by rfl

/-- `ctqwRealMeasure γ t` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_ctqwRealMeasure (γ : ℂ) (t : ℝ) :
    IsProbabilityMeasure (ctqwRealMeasure γ t) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Exact single-site position probability `Pr(X_t^{(C)} = x) = J_{|x|}(|γ| t)²`
(`shikano3.tex:479`). -/
theorem ctqwRealMeasure_singleton_int (γ : ℂ) (t : ℝ) (x : ℤ) :
    (ctqwRealMeasure γ t).real {(x : ℝ)} = Real.besselJ x.natAbs (‖γ‖ * t) ^ 2 := by
  rw [ctqwRealMeasure_def, map_measureReal_apply Measurable.of_discrete
      (measurableSet_singleton (x : ℝ)),
    show (Int.cast : ℤ → ℝ) ⁻¹' {(x : ℝ)} = {x} by ext y; simp,
    measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton x),
    ctqwPMF_apply, ENNReal.toReal_ofReal (sq_nonneg _), norm_ctqwAmp, sq_abs]

private lemma summable_norm_ctqwAmp (γ : ℂ) (t : ℝ) :
    Summable fun x : ℤ => ‖ctqwAmp γ t x‖ := by
  have hnat : Summable fun n : ℕ => ‖ctqwAmp γ t (n : ℤ)‖ := by
    by_cases hr : ‖γ‖ * t = 0
    · refine ((hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n => ?_).summable
      rw [norm_ctqwAmp, hr, Real.besselJ_zero]; by_cases hn : n = 0 <;> simp [hn]
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (Real.summable_pow_div_factorial (|‖γ‖ * t| / 2))
      rw [norm_ctqwAmp, Int.natAbs_natCast, show |Real.besselJ (n : ℝ) (‖γ‖ * t)| =
          |Real.besselJ (n : ℝ) (|‖γ‖ * t|)| by
        rcases abs_cases (‖γ‖ * t) with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]
        · rw [h1]; simp [Real.besselJ_natCast_neg]]
      simpa [Real.Gamma_nat_eq_factorial, Nat.cast_add, Nat.cast_one] using
        Real.abs_besselJ_le_div_Gamma (ν := (n : ℝ)) (x := |‖γ‖ * t|)
          (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (abs_pos.mpr hr)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, hnat.congr fun n => by
    simp only [norm_ctqwAmp, Int.natAbs_neg, Int.natAbs_natCast]⟩

private lemma integral_ctqwFourier_shift_cexp (γ : ℂ) (t ξ : ℝ) (x : ℤ) :
    ∫ k in (0 : ℝ)..(2 * Real.pi),
        ctqwFourier γ t (k + ξ) * Complex.exp (-Complex.I * (x : ℂ) * k) =
      (2 * Real.pi : ℂ) * Complex.exp (Complex.I * (x : ℂ) * ξ) * ctqwAmp γ t x := by
  let h : ℝ → ℂ := fun u => ctqwFourier γ t u * Complex.exp (-Complex.I * (x : ℂ) * u)
  have hshift := (ctqwFourier_mul_periodic γ t x).intervalIntegral_add_eq ξ (-Real.pi)
  rw [show ξ + 2 * Real.pi = 2 * Real.pi + ξ by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  rw [show (∫ k in (0 : ℝ)..(2 * Real.pi),
        ctqwFourier γ t (k + ξ) * Complex.exp (-Complex.I * (x : ℂ) * k)) =
      Complex.exp (Complex.I * (x : ℂ) * ξ) * ∫ u in (0 + ξ)..(2 * Real.pi + ξ), h u by
      rw [← intervalIntegral.integral_comp_add_right h ξ, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun k _ => ?_
      dsimp only [h]; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring,
    zero_add, hshift,
    show (∫ u in (-Real.pi)..Real.pi, h u) = (2 * Real.pi : ℂ) * ctqwAmp γ t x by
      rw [← ctqwAmp_eq_fourierIntegral γ t x, ← mul_assoc,
        mul_inv_cancel₀ two_pi_ne_zero_complex, one_mul]]; ring

/-- Characteristic-function circle-integral formula for the CTQW position distribution
(`shikano3.tex:523-527`):
`𝔼[e^{i ξ X_t^{(C)}}] = (2π)⁻¹ ∫₀^{2π} exp(i |γ| t (cos(k + arg γ + ξ) - cos(k + arg γ))) dk`.
-/
theorem charFun_ctqwRealMeasure (γ : ℂ) (t ξ : ℝ) :
    charFun (ctqwRealMeasure γ t) ξ =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ k in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ‖γ‖ * t *
            (Real.cos (k + Complex.arg γ + ξ) - Real.cos (k + Complex.arg γ))) := by
  let K : ℤ → ℝ → ℂ := fun x k =>
    star (ctqwAmp γ t x) * (ctqwFourier γ t (k + ξ) * Complex.exp (-Complex.I * (x : ℂ) * k))
  have hchar : charFun (ctqwRealMeasure γ t) ξ =
      ∑' x : ℤ, Complex.exp (Complex.I * (ξ : ℂ) * x) * (‖ctqwAmp γ t x‖ ^ 2 : ℂ) := by
    rw [ctqwRealMeasure_def, charFun_apply_real,
      integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_intCast]
    rw [PMF.integral_eq_tsum _ _ (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      1 (ae_of_all _ fun x => by simp [Complex.norm_exp]))]
    exact tsum_congr fun x => by
      rw [ctqwPMF_apply, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul,
        Complex.ofReal_pow, mul_comm]; congr 2; ring
  have hdom : HasSum (fun x : ℤ => ∫ k in (0 : ℝ)..(2 * Real.pi), K x k)
      (∫ k in (0 : ℝ)..(2 * Real.pi), star (ctqwFourier γ t k) * ctqwFourier γ t (k + ξ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun x _ => ‖ctqwAmp γ t x‖)
      (fun x => (continuous_const.mul (((continuous_ctqwFourier γ t).comp
        (by fun_prop)).mul (by fun_prop))).aestronglyMeasurable)
      (fun x => ae_of_all _ fun k _ => ?_) (ae_of_all _ fun _ _ => summable_norm_ctqwAmp γ t)
      intervalIntegrable_const (ae_of_all _ fun k _ => by
        refine ((hasSum_ctqwAmp_fourier γ t k).star.mul_right (ctqwFourier γ t (k + ξ))).congr_fun
          fun x => ?_
        dsimp only [K]; simp only [Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_I,
          map_intCast, Complex.conj_ofReal]; ring)
    dsimp only [K]
    rw [norm_mul, norm_mul, norm_star, ctqwFourier_apply, Complex.norm_exp, Complex.norm_exp]
    simp [-Complex.ofReal_cos]
  have hterm : ∀ x : ℤ, (∫ k in (0 : ℝ)..(2 * Real.pi), K x k) =
      (2 * Real.pi : ℂ) * (Complex.exp (Complex.I * (ξ : ℂ) * x) * (‖ctqwAmp γ t x‖ ^ 2 : ℂ)) :=
    fun x => by
      dsimp only [K]
      rw [intervalIntegral.integral_const_mul, integral_ctqwFourier_shift_cexp,
        show Complex.I * (x : ℂ) * ξ = Complex.I * (ξ : ℂ) * x by ring,
        show star (ctqwAmp γ t x) * ((2 * Real.pi : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * x) * ctqwAmp γ t x) =
            (2 * Real.pi : ℂ) * (Complex.exp (Complex.I * (ξ : ℂ) * x) *
              (star (ctqwAmp γ t x) * ctqwAmp γ t x)) by ring,
        Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj']
  have hsum := hdom.tsum_eq
  simp_rw [hterm] at hsum; rw [tsum_mul_left] at hsum
  rw [show (∫ k in (0 : ℝ)..(2 * Real.pi), star (ctqwFourier γ t k) * ctqwFourier γ t (k + ξ)) =
      ∫ k in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ‖γ‖ * t *
        (Real.cos (k + Complex.arg γ + ξ) - Real.cos (k + Complex.arg γ))) from
      intervalIntegral.integral_congr fun k _ => by
        rw [ctqwFourier_apply, ctqwFourier_apply, Complex.star_def, ← Complex.exp_conj,
          show (starRingEnd ℂ) (Complex.I * ‖γ‖ * t * Real.cos (k + Complex.arg γ)) =
            -(Complex.I * ‖γ‖ * t * Real.cos (k + Complex.arg γ)) by
            simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring,
          ← Complex.exp_add]; congr 1; push_cast; ring_nf] at hsum
  rw [hchar, ← hsum, ← mul_assoc, inv_mul_cancel₀ two_pi_ne_zero_complex, one_mul]

/-! ### Symmetric Arcsine Limit Measure, Density, CDF, and Branch Typo Counterexample -/

/-- Symmetric arcsine probability measure `Z(γ)` on `(-|γ|, |γ|)`, constructed as the affine
pushforward `u ↦ |γ| (2u - 1)` of `TauCeti.Probability.arcsineMeasure`. -/
def symmetricArcsineMeasure (γ : ℂ) : Measure ℝ :=
  arcsineMeasure.map (fun u : ℝ => ‖γ‖ * (2 * u - 1))

/-- Unfolding formula for `symmetricArcsineMeasure`. -/
theorem symmetricArcsineMeasure_def (γ : ℂ) :
    symmetricArcsineMeasure γ = arcsineMeasure.map (fun u : ℝ => ‖γ‖ * (2 * u - 1)) := by rfl

/-- `symmetricArcsineMeasure γ` is a Borel probability measure on `ℝ` for every `γ : ℂ`. -/
instance isProbabilityMeasure_symmetricArcsineMeasure (γ : ℂ) :
    IsProbabilityMeasure (symmetricArcsineMeasure γ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Real probability density `f(x; γ)` of the symmetric arcsine law (`shikano3.tex:492`). -/
def symmetricArcsineDensityReal (γ : ℂ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo (-‖γ‖) ‖γ‖ then (Real.pi * Real.sqrt (‖γ‖ ^ 2 - x ^ 2))⁻¹ else 0

/-- Unfolding formula for `symmetricArcsineDensityReal`. -/
theorem symmetricArcsineDensityReal_def :
    symmetricArcsineDensityReal = fun (γ : ℂ) (x : ℝ) =>
      if x ∈ Set.Ioo (-‖γ‖) ‖γ‖ then (Real.pi * Real.sqrt (‖γ‖ ^ 2 - x ^ 2))⁻¹ else 0 := by rfl

/-- Evaluation formula for `symmetricArcsineDensityReal`. -/
@[simp] theorem symmetricArcsineDensityReal_apply (γ : ℂ) (x : ℝ) :
    symmetricArcsineDensityReal γ x =
      if x ∈ Set.Ioo (-‖γ‖) ‖γ‖ then (Real.pi * Real.sqrt (‖γ‖ ^ 2 - x ^ 2))⁻¹ else 0 := by rfl

/-- Nonnegativity of `symmetricArcsineDensityReal`. -/
theorem symmetricArcsineDensityReal_nonneg (γ : ℂ) (x : ℝ) :
    0 ≤ symmetricArcsineDensityReal γ x := by
  rw [symmetricArcsineDensityReal_apply]; split_ifs <;> positivity

/-- Radon–Nikodym density of `symmetricArcsineMeasure γ` for `γ ≠ 0` (`shikano3.tex:492`):
`Z(γ)` has Lebesgue density `f(x; γ) = 1_{(-|γ|, |γ|)}(x) / (π √(|γ|² - x²))`. -/
theorem symmetricArcsineMeasure_eq_withDensity {γ : ℂ} (hγ : γ ≠ 0) :
    symmetricArcsineMeasure γ =
      volume.withDensity (fun x => ENNReal.ofReal (symmetricArcsineDensityReal γ x)) := by
  have hr : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  let f : ℝ → ℝ := fun u => ‖γ‖ * (2 * u - 1)
  let g : ℝ → ℝ := fun x => (x / ‖γ‖ + 1) / 2
  have hfg : ∀ u : ℝ, g (f u) = u := fun u => by dsimp [f, g]; field_simp [hr.ne']; ring
  have hmap_vol : Measure.map f volume = ENNReal.ofReal (2 * ‖γ‖)⁻¹ • volume := by
    have hm1 : Measurable (fun y : ℝ => y + (-‖γ‖)) := by fun_prop
    rw [show f = (fun y => y + (-‖γ‖)) ∘ (fun u => (2 * ‖γ‖) * u) by ext u; dsimp [f]; ring,
      ← Measure.map_map hm1 (by fun_prop : Measurable fun u : ℝ => (2 * ‖γ‖) * u),
      Real.map_volume_mul_left (by positivity : (2 * ‖γ‖) ≠ 0),
      abs_of_pos (by positivity : 0 < (2 * ‖γ‖)⁻¹), Measure.map_smul,
      (measurePreserving_add_right (volume : Measure ℝ) (-‖γ‖)).map_eq]
    exact hm1.aemeasurable
  have hdens : ∀ x : ℝ, ENNReal.ofReal (2 * ‖γ‖)⁻¹ * arcsinePDF (g x) =
      ENNReal.ofReal (symmetricArcsineDensityReal γ x) := fun x => by
    rw [arcsinePDF_eq_ofReal, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * ‖γ‖)⁻¹)]
    congr 1; by_cases hx : x ∈ Set.Ioo (-‖γ‖) ‖γ‖
    · have hgx : g x ∈ Set.Ioo (0 : ℝ) 1 := by
        dsimp [g]
        exact ⟨by linarith [(lt_div_iff₀ hr).mpr (by linarith [hx.1] : (-1 : ℝ) * ‖γ‖ < x)],
          by linarith [(div_lt_iff₀ hr).mpr (by linarith [hx.2] : x < (1 : ℝ) * ‖γ‖)]⟩
      have hsq : 0 < ‖γ‖ ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
      rw [arcsinePDFReal_of_mem hgx, symmetricArcsineDensityReal_apply,
        ite_eq_left_iff.mpr (fun h => absurd hx h),
        show Real.sqrt (g x * (1 - g x)) = Real.sqrt (‖γ‖ ^ 2 - x ^ 2) / (2 * ‖γ‖) by
          rw [show g x * (1 - g x) = (‖γ‖ ^ 2 - x ^ 2) / (4 * ‖γ‖ ^ 2) by
              dsimp [g]; field_simp [hr.ne']; ring, Real.sqrt_div hsq.le,
            show (4 * ‖γ‖ ^ 2 : ℝ) = (2 * ‖γ‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
      field_simp [hr.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr hsq).ne']
    · have hgx : g x ∉ Set.Ioo (0 : ℝ) 1 := fun ⟨h1, h2⟩ => hx (by
        dsimp [g] at h1 h2
        exact ⟨by linarith [(lt_div_iff₀ hr).mp (by linarith : -1 < x / ‖γ‖)],
          by linarith [(div_lt_iff₀ hr).mp (by linarith : x / ‖γ‖ < 1)]⟩)
      rw [arcsinePDFReal_of_notMem hgx, symmetricArcsineDensityReal_apply,
        ite_eq_right_iff.mpr (fun h => absurd h hx), mul_zero]
  ext s hs
  let φ : ℝ → ℝ≥0∞ := s.indicator fun x => arcsinePDF (g x)
  have hφ : Measurable φ := (measurable_arcsinePDF.comp (by fun_prop : Measurable g)).indicator hs
  rw [symmetricArcsineMeasure_def, Measure.map_apply (by fun_prop) hs,
    arcsineMeasure_eq_withDensity, withDensity_apply _ (hs.preimage (by fun_prop)),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage (by fun_prop)),
    ← lintegral_indicator hs, show (∫⁻ u, (f ⁻¹' s).indicator arcsinePDF u) = ∫⁻ u, φ (f u) from
      lintegral_congr fun u => by dsimp [φ]; by_cases hu : f u ∈ s <;> simp [hu, hfg u],
    ← lintegral_map hφ (by fun_prop), hmap_vol, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ hφ]
  refine lintegral_congr fun x => ?_; dsimp only [φ]
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, hdens]
  · simp [hxs]

private lemma arcsin_sqrt_half_one_add {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.arcsin (Real.sqrt ((y + 1) / 2)) = Real.arcsin y / 2 + Real.pi / 4 := by
  set α : ℝ := Real.arcsin y / 2 + Real.pi / 4
  have hlo : 0 ≤ α := by dsimp [α]; linarith [Real.neg_pi_div_two_le_arcsin y]
  have hhi : α ≤ Real.pi / 2 := by dsimp [α]; linarith [Real.arcsin_le_pi_div_two y]
  rw [show (y + 1) / 2 = Real.sin α ^ 2 by
      rw [Real.sin_sq_eq_half_sub, show 2 * α = Real.arcsin y + Real.pi / 2 by dsimp [α]; ring,
        Real.cos_add_pi_div_two, Real.sin_arcsin hy.1.le hy.2.le]; ring,
    Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hlo (by linarith [Real.pi_pos, hhi]))]
  exact Real.arcsin_sin (by linarith [Real.pi_pos, hlo]) hhi

/-- Exact cumulative distribution function of `symmetricArcsineMeasure γ` for `γ ≠ 0`
(`shikano3.tex:498-501`, with the upper branch corrected to `‖γ‖ ≤ x`). -/
theorem cdf_symmetricArcsineMeasure {γ : ℂ} (hγ : γ ≠ 0) (x : ℝ) :
    cdf (symmetricArcsineMeasure γ) x =
      if x ≤ -‖γ‖ then 0
      else if x < ‖γ‖ then (Real.pi)⁻¹ * Real.arcsin (x / ‖γ‖) + 1 / 2
      else 1 := by
  have hr : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have hpre : (fun u : ℝ => ‖γ‖ * (2 * u - 1)) ⁻¹' Set.Iic x = Set.Iic ((x / ‖γ‖ + 1) / 2) := by
    ext u; simp only [Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun h => by linarith [(le_div_iff₀' hr).mpr h],
      fun h => (le_div_iff₀' hr).mp (by linarith)⟩
  rw [symmetricArcsineMeasure_def, Measure.cdf_map _ _ (by fun_prop), hpre, ← cdf_eq_real]
  by_cases hlo : x ≤ -‖γ‖
  · rw [ite_eq_left_iff.mpr (fun h => absurd hlo h)]
    exact cdf_arcsineMeasure_of_nonpos
      (by linarith [(div_le_iff₀ hr).mpr (by linarith : x ≤ -1 * ‖γ‖)])
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hlo)]; push Not at hlo
    by_cases hhi : x < ‖γ‖
    · rw [ite_eq_left_iff.mpr (fun h => absurd hhi h), cdf_arcsineMeasure_eq,
        arcsin_sqrt_half_one_add ⟨(lt_div_iff₀ hr).mpr (by linarith),
          (div_lt_iff₀ hr).mpr (by linarith)⟩]
      field_simp [Real.pi_ne_zero]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hhi)]; push Not at hhi
      exact cdf_arcsineMeasure_of_one_le
        (by linarith [(le_div_iff₀ hr).mpr (by linarith : 1 * ‖γ‖ ≤ x)])

/-- Exact measure of the half-line `(-∞, x]` under `symmetricArcsineMeasure γ` for `γ ≠ 0`. -/
theorem symmetricArcsineMeasure_Iic {γ : ℂ} (hγ : γ ≠ 0) (x : ℝ) :
    symmetricArcsineMeasure γ (Set.Iic x) =
      ENNReal.ofReal
        (if x ≤ -‖γ‖ then 0
        else if x < ‖γ‖ then (Real.pi)⁻¹ * Real.arcsin (x / ‖γ‖) + 1 / 2
        else 1) := by
  rw [← cdf_symmetricArcsineMeasure hγ x, cdf_eq_real, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **CDF branch typo counterexample (Equation (33), `shikano3.tex:501`)**:
Equation (33) writes the `1` branch of the CDF of `Z(γ)` as `|γ| ≤ 1` instead of `|γ| ≤ x`.
At `γ = 1 / 2`, `x = -2`, we have `‖γ‖ ≤ 1` yet `Z(1/2)((-∞, -2]) = 0 ≠ 1`; conversely, at
`γ = 2`, `x = 3`, we have `¬ ‖γ‖ ≤ 1` yet `Z(2)((-∞, 3]) = 1`. -/
theorem ctqw_arcsine_cdf_typo_counterexample :
    ‖(1 / 2 : ℂ)‖ ≤ 1 ∧
      symmetricArcsineMeasure (1 / 2) (Set.Iic (-2)) = 0 ∧
      symmetricArcsineMeasure (1 / 2) (Set.Iic (-2)) ≠ 1 ∧
      ¬ ‖(2 : ℂ)‖ ≤ 1 ∧
      symmetricArcsineMeasure 2 (Set.Iic 3) = 1 := by
  have hc1 := symmetricArcsineMeasure_Iic (γ := (1 / 2 : ℂ)) (by norm_num) (-2)
  have hc2 := symmetricArcsineMeasure_Iic (γ := (2 : ℂ)) (by norm_num) 3
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, ite_eq_left_iff.mpr (by norm_num),
    ENNReal.ofReal_zero] at hc1
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num, ite_eq_right_iff.mpr (by norm_num),
    ite_eq_right_iff.mpr (by norm_num), ENNReal.ofReal_one] at hc2
  exact ⟨by norm_num, hc1, by rw [hc1]; exact zero_ne_one, by norm_num, hc2⟩

/-- Exact characteristic function of `symmetricArcsineMeasure γ` (`shikano3.tex:530-533`):
`𝔼[e^{i τ Z(γ)}] = J_0(|γ| τ)`. -/
theorem charFun_symmetricArcsineMeasure (γ : ℂ) (τ : ℝ) :
    charFun (symmetricArcsineMeasure γ) τ = (Real.besselJ 0 (‖γ‖ * τ) : ℂ) := by
  let F : ℝ → ℂ := fun u => (arcsinePDFReal u : ℂ) *
    Complex.exp ((τ : ℂ) * ((‖γ‖ * (2 * u - 1) : ℝ) : ℂ) * Complex.I)
  let u : ℝ → ℝ := fun φ => (1 + Real.sin φ) / 2
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := -Real.pi / 2) (b := Real.pi / 2) (g := F) (by fun_prop : Continuous u).continuousOn
    (fun φ _ => by
      simpa [u] using ((hasDerivAt_const φ (1 : ℝ)).add (Real.hasDerivAt_sin φ)).div_const 2)
    (fun φ hφ => by
      rw [min_eq_left (by linarith [Real.pi_pos]),
        max_eq_right (by linarith [Real.pi_pos])] at hφ
      linarith [(Real.cos_pos_of_mem_Ioo (by rwa [neg_div] at hφ)).le])
  rw [show u (-Real.pi / 2) = 0 by
        dsimp [u]; rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]; ring,
      show u (Real.pi / 2) = 1 by dsimp [u]; rw [Real.sin_pi_div_two]; ring] at hsub
  rw [symmetricArcsineMeasure_def, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    arcsineMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
      measurable_arcsinePDF (ae_of_all _ fun v => by
        rw [arcsinePDF_eq_ofReal]; exact ENNReal.ofReal_lt_top),
    show (∫ v, (arcsinePDF v).toReal •
        Complex.exp ((τ : ℂ) * ((‖γ‖ * (2 * v - 1) : ℝ) : ℂ) * Complex.I)) = ∫ v, F v from
      integral_congr_ae (ae_of_all _ fun v => by simp [F, toReal_arcsinePDF, Complex.real_smul]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (0 : ℝ) 1) (fun v hv => by
      simp [F, arcsinePDFReal_of_notMem (fun h => hv ⟨h.1, h.2.le⟩)]),
    ← intervalIntegral.integral_of_le zero_le_one, ← hsub]
  change (∫ φ in (-Real.pi / 2)..(Real.pi / 2), (Real.cos φ / 2) • F (u φ)) = _
  let g : ℝ → ℂ := fun θ => Complex.exp (Complex.I * ((‖γ‖ * τ : ℝ) : ℂ) * Real.sin θ)
  have hcongr : (∫ φ in (-Real.pi / 2)..(Real.pi / 2), (Real.cos φ / 2) • F (u φ)) =
      (Real.pi : ℂ)⁻¹ * ∫ φ in (-Real.pi / 2)..(Real.pi / 2), g φ := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (by rwa [neg_div] at hφ)
    have hu : u φ ∈ Set.Ioo (0 : ℝ) 1 := by
      have : Real.sin φ ^ 2 < 1 := by nlinarith [Real.cos_sq_add_sin_sq φ, sq_pos_of_pos hcos]
      dsimp [u]; constructor <;> nlinarith
    dsimp only [F, g]
    rw [arcsinePDFReal_of_mem hu, show Real.sqrt (u φ * (1 - u φ)) = Real.cos φ / 2 by
        rw [show u φ * (1 - u φ) = (Real.cos φ / 2) ^ 2 by
          dsimp [u]; linear_combination -(Real.cos_sq_add_sin_sq φ) / 4,
          Real.sqrt_sq (by linarith)],
      Complex.real_smul, show 2 * u φ - 1 = Real.sin φ by dsimp [u]; ring, ← mul_assoc,
      show ((Real.cos φ / 2 : ℝ) : ℂ) * ((1 / (Real.pi * (Real.cos φ / 2)) : ℝ) : ℂ) =
        (Real.pi : ℂ)⁻¹ by exact_mod_cast (by field_simp [hcos.ne', Real.pi_ne_zero])]
    congr 2; push_cast; ring
  have hhalf : (∫ φ in (-Real.pi / 2)..(Real.pi / 2), g φ) =
      (Real.pi : ℂ) * (Real.besselJ 0 (‖γ‖ * τ) : ℂ) := by
    have hper : Function.Periodic g (2 * Real.pi) := fun θ => by
      dsimp only [g]; rw [Real.sin_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi / 2) 0
    rw [show -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 by ring, zero_add] at hshift
    have hsym : (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), g θ) =
        ∫ φ in (-Real.pi / 2)..(Real.pi / 2), g φ := by
      have h := intervalIntegral.integral_comp_sub_left g Real.pi
        (a := -Real.pi / 2) (b := Real.pi / 2)
      rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
        show Real.pi - -Real.pi / 2 = 3 * Real.pi / 2 by ring] at h
      rw [← h]; exact intervalIntegral.integral_congr fun φ _ => by
        dsimp only [g]; rw [Real.sin_pi_sub]
    refine mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) ?_
    rw [two_mul]; nth_rw 2 [← hsym]
    rw [intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous g).intervalIntegrable _ _)
        ((by fun_prop : Continuous g).intervalIntegrable _ _), hshift,
      show (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((‖γ‖ * τ : ℝ) : ℂ) * Real.cos (θ - Real.pi / 2)) from
        intervalIntegral.integral_congr fun θ _ => by
          dsimp only [g]; rw [Real.cos_sub_pi_div_two],
      Real.integral_exp_I_mul_cos_sub (‖γ‖ * τ) (Real.pi / 2)]; ring
  rw [hcongr, hhalf, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]

/-! ### Konno's CTQW Weak Limit Theorem (Theorem 5.1) -/

private lemma tendsto_scaled_cos_diff (θ τ : ℝ) :
    Tendsto (fun t : ℝ => t * (Real.cos (θ + τ / t) - Real.cos θ))
      atTop (𝓝 (-τ * Real.sin θ)) := by
  by_cases hτ : τ = 0
  · subst hτ; simp
  · have hhalf : Tendsto (fun t : ℝ => τ / (2 * t)) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_nhds (x := τ)).div_atTop
        (Filter.Tendsto.const_mul_atTop (zero_lt_two : (0 : ℝ) < 2) tendsto_id),
        eventually_atTop.mpr ⟨1, fun t ht => div_ne_zero hτ (by linarith)⟩⟩
    have hsinc : Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
      simpa [slope, Real.sin_zero, vsub_eq_sub, sub_zero, smul_eq_mul, div_eq_inv_mul] using
        (Real.hasDerivAt_sin 0).tendsto_slope_zero
    have harg : Tendsto (fun t : ℝ => θ + τ / (2 * t)) atTop (𝓝 θ) := by
      simpa using (tendsto_const_nhds (x := θ)).add (tendsto_nhdsWithin_iff.mp hhalf).1
    have hprod := (tendsto_const_nhds (x := -τ)).mul
      ((Real.continuous_sin.continuousAt.tendsto.comp harg).mul (hsinc.comp hhalf))
    simp only [mul_one] at hprod
    refine hprod.congr' (eventually_atTop.mpr ⟨1, fun t ht => ?_⟩)
    have ht0 : t ≠ 0 := by linarith
    have hcos := Real.cos_sub_cos (θ + τ / t) θ
    rw [show (θ + τ / t + θ) / 2 = θ + τ / (2 * t) by field_simp [ht0]; ring,
      show (θ + τ / t - θ) / 2 = τ / (2 * t) by field_simp [ht0]; ring] at hcos
    simp only [Function.comp_apply]; rw [hcos]; field_simp [ht0, hτ]

/-- Pointwise convergence of characteristic functions for the ballistically scaled CTQW
(`shikano3.tex:523-533`). -/
theorem ctqw_charFun_tendsto (γ : ℂ) (τ : ℝ) :
    Tendsto (fun t : ℝ => charFun ((ctqwRealMeasure γ t).map (· / t)) τ)
      atTop (𝓝 (charFun (symmetricArcsineMeasure γ) τ)) := by
  let F : ℝ → ℝ → ℂ := fun t k => Complex.exp (Complex.I * ‖γ‖ *
    ((t * (Real.cos (k + Complex.arg γ + τ / t) - Real.cos (k + Complex.arg γ)) : ℝ) : ℂ))
  let F₀ : ℝ → ℂ := fun k =>
    Complex.exp (Complex.I * ‖γ‖ * ((-τ * Real.sin (k + Complex.arg γ) : ℝ) : ℂ))
  have hchar : ∀ t : ℝ, charFun ((ctqwRealMeasure γ t).map (· / t)) τ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ k in (0 : ℝ)..(2 * Real.pi), F t k := fun t => by
    rw [show (fun x : ℝ => x / t) = (t⁻¹ * ·) by ext x; rw [div_eq_inv_mul],
      charFun_map_mul, mul_comm t⁻¹ τ, charFun_ctqwRealMeasure]
    exact congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun k _ => by
      dsimp only [F]; rw [div_eq_mul_inv]; congr 1; push_cast; ring)
  have hdom : Tendsto (fun t : ℝ => ∫ k in (0 : ℝ)..(2 * Real.pi), F t k)
      atTop (𝓝 (∫ k in (0 : ℝ)..(2 * Real.pi), F₀ k)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun t => (by fun_prop : Continuous (F t)).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun k _ => by
        dsimp only [F]; rw [Complex.norm_exp]; simp [-Complex.ofReal_cos])
      intervalIntegrable_const (Eventually.of_forall fun k _ =>
        (by fun_prop : Continuous fun r : ℝ =>
          Complex.exp (Complex.I * ‖γ‖ * (r : ℂ))).continuousAt.tendsto.comp
          (tendsto_scaled_cos_diff (k + Complex.arg γ) τ))
  have hlim : (2 * Real.pi : ℂ)⁻¹ * (∫ k in (0 : ℝ)..(2 * Real.pi), F₀ k) =
      charFun (symmetricArcsineMeasure γ) τ := by
    rw [show (∫ k in (0 : ℝ)..(2 * Real.pi), F₀ k) = ∫ k in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((‖γ‖ * τ : ℝ) : ℂ) *
            Real.cos (k - (-Complex.arg γ - Real.pi / 2))) from
        intervalIntegral.integral_congr fun k _ => by
          dsimp only [F₀]; rw [show k - (-Complex.arg γ - Real.pi / 2) =
            (k + Complex.arg γ) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
          congr 1; push_cast; ring,
      Real.integral_exp_I_mul_cos_sub (‖γ‖ * τ) (-Complex.arg γ - Real.pi / 2),
      charFun_symmetricArcsineMeasure, ← mul_assoc, inv_mul_cancel₀ two_pi_ne_zero_complex,
      one_mul]
  simp_rw [hchar, ← hlim]; exact hdom.const_mul (2 * Real.pi : ℂ)⁻¹

/-- The rescaled CTQW position distribution `(ctqwRealMeasure γ t).map (· / t)` is a
probability measure for every `γ : ℂ` and `t : ℝ`. -/
theorem isProbabilityMeasure_ctqwRealMeasure_div (γ : ℂ) (t : ℝ) :
    IsProbabilityMeasure ((ctqwRealMeasure γ t).map (· / t)) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- **Konno's CTQW weak limit theorem (Theorem 5.1, `shikano3.tex:485-494`)**:
as `t → ∞`, the ballistically rescaled position `X_t^{(C)} / t` converges weakly to the
symmetric arcsine distribution `Z(γ)`. -/
theorem ctqw_weak_limit (γ : ℂ) :
    Tendsto
      (fun t : ℝ =>
        @Measure.toProbabilityMeasure ℝ _ ((ctqwRealMeasure γ t).map (· / t))
          (isProbabilityMeasure_ctqwRealMeasure_div γ t))
      atTop (𝓝 (symmetricArcsineMeasure γ).toProbabilityMeasure) :=
  Filter.tendsto_of_seq_tendsto fun _ hu =>
    ProbabilityMeasure.tendsto_of_tendsto_charFun fun τ => (ctqw_charFun_tendsto γ τ).comp hu

end Papers.arxiv_1307_3384
