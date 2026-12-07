module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Haltmeier, "Exact reconstruction
   formulas for a Radon transform over cones", arXiv:1310.0239 (v1, arXiv:1310.0239v1),
   https://arxiv.org/abs/1310.0239, DOI: https://doi.org/10.1088/0266-5611/30/3/035001. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1310_0239.FubiniIntegrability

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Exact Filtered Back-Projection Reconstruction Formulas for the Conical Radon Transform

This module formalizes Theorem 1.1 (Eq. (1.3) and Eq. (1.4)) and
its complete proof from Sections 2.2 and 2.3 of Haltmeier (`arXiv:1310.0239v1`), establishing exact
filtered back-projection inversion of the conical Radon transform `ℛ^{(p)}` on smooth compactly
supported functions `f : 𝓓(upperHalfSpace d, ℝ)` for all dimensions `d ≥ 2` and weights `p ∈ ℝ`.

## Main declarations

* `Papers.arxiv_1310_0239.fourier_hankel_inversion_rpowMulTestFun`: horizontal physics-Fourier
  and vertical Hankel inversion for `(y ^ ((d - 3) / 2) f)(x, y)` (`cone.tex:635-645`).
* `Papers.arxiv_1310_0239.aux1_fourier_bessel_identity`: auxiliary angular-frequency integral
  identity Eq. (2.4) (`cone.tex:663-674`).
* `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp_zero`: spherical filtered back-projection
  inversion at weight `p = 0` (`cone.tex:715-738`).
* `Papers.arxiv_1310_0239.integrableOn_conicalRadon_inversion_fbp`: outer `L¹(0, π / 2)`
  integrability of the spherical back-projection integral for all `p ∈ ℝ`.
* `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp`,
  `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp_real`: first exact reconstruction formula
  Eq. (1.3) in `ℂ`-valued and `ℝ`-valued forms (`cone.tex:252-260`, `cone.tex:742-757`).
* `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp2`,
  `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp2_real`: second exact reconstruction formula
  Eq. (1.4) in `ℂ`-valued and `ℝ`-valued forms (`cone.tex:263-274`, `cone.tex:760-803`).
* `Papers.arxiv_1310_0239.exists_conicalRadon_inversion_pos`: non-vacuity witness on the intended
  domain for every `d ≥ 2` and `p ∈ ℝ`.

## Source correspondence

Source: Markus Haltmeier, `arXiv:1310.0239v1` (`cone.tex`).

* Theorem 1.1, Eq. (1.3) (`thm:fbp`, `eq:fbp`, `cone.tex:248-260`, `cone.tex:628-757`):
  `fourier_hankel_inversion_rpowMulTestFun`, `aux1_fourier_bessel_identity` (`eq:aux1`),
  `conicalRadon_inversion_fbp_zero`, `integrableOn_conicalRadon_inversion_fbp`,
  `conicalRadon_inversion_fbp`, `conicalRadon_inversion_fbp_real`.
* Theorem 1.1, Eq. (1.4) (`thm:fbp`, `eq:fbp2`, `cone.tex:262-278`, `cone.tex:760-803`):
  `conicalRadon_inversion_fbp2`, `conicalRadon_inversion_fbp2_real`.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Distributions Real RealInnerProductSpace FourierTransform ENNReal SchwartzMap

namespace Papers.arxiv_1310_0239

private lemma cos_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩

private lemma sin_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) : 0 < Real.sin θ :=
  Real.sin_pos_of_mem_Ioo ⟨hθ.1, lt_trans hθ.2 (half_lt_self Real.pi_pos)⟩

private lemma tan_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) : 0 < Real.tan θ := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (sin_pos_Ioo hθ) (cos_pos_Ioo hθ)

private lemma norm_cexp_I_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x k : E) : ‖Complex.exp (Complex.I * (⟪x, k⟫ : ℂ))‖ = 1 := by
  rw [show Complex.I * (⟪x, k⟫ : ℂ) = ((⟪x, k⟫ : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma restrict_compl_singleton_eq_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (z : E) : (volume : Measure E).restrict ({z}ᶜ : Set E) = volume :=
  Measure.restrict_eq_self_of_ae_mem <| by
    rw [ae_iff]
    simp

private lemma image_mul_tan_Ioo_pi_div_two {c : ℝ} (hc : 0 < c) :
    (fun θ : ℝ ↦ c * Real.tan θ) '' Ioo (0 : ℝ) (π / 2) = Ioi (0 : ℝ) := by
  ext r
  simp only [mem_image, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact mul_pos hc (tan_pos_Ioo hθ)
  · intro hr
    refine ⟨Real.arctan (r / c),
      ⟨Real.arctan_pos.mpr (div_pos hr hc), Real.arctan_lt_pi_div_two _⟩, ?_⟩
    rw [Real.tan_arctan, mul_div_cancel₀ _ hc.ne']

private lemma injOn_mul_tan_Ioo_pi_div_two {c : ℝ} (hc : 0 < c) :
    InjOn (fun θ : ℝ ↦ c * Real.tan θ) (Ioo (0 : ℝ) (π / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have htan : Real.tan θ₁ = Real.tan θ₂ := mul_left_cancel₀ hc.ne' heq
  rw [← Real.arctan_tan (by linarith [Real.pi_pos, hθ₁.1]) hθ₁.2,
    ← Real.arctan_tan (by linarith [Real.pi_pos, hθ₂.1]) hθ₂.2, htan]

private lemma integral_toSphere_neg_eq_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : sphere (0 : E) 1 → F) :
    (∫ n : sphere (0 : E) 1, h (⟨-(n : E), by simp⟩) ∂(volume : Measure E).toSphere) =
      ∫ n : sphere (0 : E) 1, h n ∂(volume : Measure E).toSphere := by
  let g_fn : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) fun u hu ↦ by simpa using hu
  let g : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
    { toFun := g_fn
      invFun := g_fn
      left_inv := fun n ↦ by ext; simp [g_fn, Subtype.map]
      right_inv := fun n ↦ by ext; simp [g_fn, Subtype.map]
      continuous_toFun := (LinearIsometryEquiv.neg ℝ).continuous.subtype_map _
      continuous_invFun := (LinearIsometryEquiv.neg ℝ).continuous.subtype_map _ }
  have hmap : ((volume : Measure E).toSphere).map g = (volume : Measure E).toSphere := by
    change ((volume : Measure E).toSphere).map g_fn = (volume : Measure E).toSphere
    have h1 := (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).map_toSphere volume
    have hvol : (volume : Measure E).map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) = volume :=
      (LinearIsometryEquiv.neg ℝ).measurePreserving.map_eq
    simpa only [g_fn, hvol] using h1
  conv_rhs => rw [← hmap, g.measurableEmbedding.integral_map]
  rfl

section FourierHankelInversion

/-- Horizontal physics-Fourier and vertical Hankel inversion for `(y ^ ((d - 3) / 2) f)(x, y)`
(`cone.tex:635-645`). -/
theorem fourier_hankel_inversion_rpowMulTestFun {d : ℕ} (hd : 2 ≤ d)
    (f : 𝓓(upperHalfSpace d, ℝ)) (x : EuclideanSpace ℝ (Fin (d - 1))) {y : ℝ} (hy : 0 < y) :
    ((y ^ (((d : ℝ) - 3) / 2) * f (x, y) : ℝ) : ℂ) =
      (((2 * π) ^ (1 - (d : ℝ)) : ℝ) : ℂ) *
        ∫ k : EuclideanSpace ℝ (Fin (d - 1)),
          (∫ lam in Ioi (0 : ℝ),
            hankelSecond d
                (fun p ↦ fourierFirst
                  (fun q ↦ ((rpowMulTestFun (((d : ℝ) - 3) / 2) f q : ℝ) : ℂ)) p.1 p.2)
                k lam *
              (Real.besselJ (((d : ℝ) - 3) / 2) (lam * y) : ℂ) * (lam : ℂ)) *
            Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let ν : ℝ := ((d : ℝ) - 3) / 2
  let f_ν : 𝓓(upperHalfSpace d, ℝ) := rpowMulTestFun ν f
  let φ : E → ℂ := fun z ↦ ((f_ν (z, y) : ℝ) : ℂ)
  have hφ_smooth : ContDiff ℝ ∞ φ :=
    Complex.ofRealCLM.contDiff.comp (f_ν.contDiff.comp (contDiff_id.prodMk contDiff_const))
  obtain ⟨R, _, _, _, _, _, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Icc f_ν
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R)
      fun z hz ↦ ?_
    have hnz : f_ν (z, y) ≠ 0 := by simpa [φ] using hz
    exact (hsupp (subset_tsupport _ hnz)).1
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  have hFφ_int : Integrable (𝓕 φ) volume := by
    let φS : 𝓢(E, ℂ) := hφ_supp.toSchwartzMap hφ_smooth
    have hcoe : ⇑(𝓕 φS : 𝓢(E, ℂ)) = 𝓕 φ := by
      ext η
      rw [SchwartzMap.fourier_coe]
      rfl
    rw [← hcoe]
    exact (𝓕 φS : 𝓢(E, ℂ)).integrable
  have hfour_inv : φ x =
      (((2 * π) ^ (1 - (d : ℝ)) : ℝ) : ℂ) *
        ∫ k : E, fourierFirst (fun q ↦ ((f_ν q : ℝ) : ℂ)) k y *
          Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) := by
    have h0 := (MeasureTheory.rieszNegOrder_zero_order hφ_cont hφ_int hFφ_int x).symm
    rw [MeasureTheory.rieszNegOrder_eq_fourierPhys_integral, finrank_euclideanSpace_fin] at h0
    have hcast : -((d - 1 : ℕ) : ℝ) = 1 - (d : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      ring
    rw [hcast, Complex.real_smul] at h0
    refine h0.trans ?_
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [Real.rpow_zero, Complex.ofReal_one, one_smul, smul_eq_mul, fourierFirst_def, mul_comm]
  have hd1 : 1 ≤ d - 1 := by omega
  have hν_eq : (((d - 1 : ℕ) : ℝ) - 2) / 2 = ν := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    dsimp only [ν]
    ring
  have hhankel_inv : ∀ k : E,
      fourierFirst (fun q ↦ ((f_ν q : ℝ) : ℂ)) k y =
        ∫ lam in Ioi (0 : ℝ),
          hankelSecond d (fun p ↦ fourierFirst (fun q ↦ ((f_ν q : ℝ) : ℂ)) p.1 p.2) k lam *
            (Real.besselJ ν (lam * y) : ℂ) * (lam : ℂ) := fun k ↦ by
    have hh := MeasureTheory.integral_Ioi_unweightedHankel_mul_besselJ hd1
      (contDiff_fourierFirst_testFun f_ν k) (hasCompactSupport_fourierFirst_testFun f_ν k)
      (tsupport_fourierFirst_testFun_subset_Ioi f_ν k) hy
    rw [hν_eq] at hh
    refine hh.symm.trans ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
    rw [hankelSecond_def]
  have hφx : φ x = ((y ^ ν * f (x, y) : ℝ) : ℂ) := by
    simp [φ, f_ν, rpowMulTestFun_apply]
  rw [← hφx, hfour_inv]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [hhankel_inv k]

/-- Eq. (2.4) (`eq:aux1`, `cone.tex:662-674`): auxiliary angular-frequency integral identity for
`d ≥ 2`, `f : 𝓓(upperHalfSpace d, ℝ)`, `x : ℝ^{d - 1}`, and `y > 0`,
`y ^ ((d - 3) / 2) f(x, y) = (2π)^(3(1 - d)/2) ∫_{0}^{π/2} (tan(θ)^((3 - d)/2) / cos θ)
  ∫_{ℝ^{d - 1}} ‖k‖^((d + 1)/2) (ℱ ℛ^{(0)} f)(k, θ) J_{(d - 3)/2}(‖k‖ tan θ y) exp(i ⟪x, k⟫)
  dk dθ`. -/
theorem aux1_fourier_bessel_identity {d : ℕ} (hd : 2 ≤ d)
    (f : 𝓓(upperHalfSpace d, ℝ)) (x : EuclideanSpace ℝ (Fin (d - 1))) {y : ℝ} (hy : 0 < y) :
    ((y ^ (((d : ℝ) - 3) / 2) * f (x, y) : ℝ) : ℂ) =
      (((2 * π) ^ (3 * (1 - (d : ℝ)) / 2) : ℝ) : ℂ) *
        ∫ θ in Ioo (0 : ℝ) (π / 2),
          ((Real.tan θ ^ ((3 - (d : ℝ)) / 2) / Real.cos θ : ℝ) : ℂ) *
            ∫ k : EuclideanSpace ℝ (Fin (d - 1)),
              ((‖k‖ ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ) *
                fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ *
                (Real.besselJ (((d : ℝ) - 3) / 2) (‖k‖ * Real.tan θ * y) : ℂ) *
                Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have _hne : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := inferInstance
  let ν : ℝ := ((d : ℝ) - 3) / 2
  let F : E × ℝ → ℂ := fun q ↦
    hankelSecond d
        (fun p ↦ fourierFirst (fun r ↦ ((rpowMulTestFun ν f r : ℝ) : ℂ)) p.1 p.2)
        q.1 (‖q.1‖ * Real.tan q.2) *
      (Real.besselJ ν (‖q.1‖ * Real.tan q.2 * y) : ℂ) *
      Complex.exp (Complex.I * (⟪x, q.1⟫ : ℂ)) *
      ((‖q.1‖ ^ 2 * Real.tan q.2 / Real.cos q.2 ^ 2 : ℝ) : ℂ)
  have hsub_k : ∀ k ∈ ({0}ᶜ : Set E),
      (∫ lam in Ioi (0 : ℝ),
          hankelSecond d (fun p ↦ fourierFirst (fun q ↦ ((rpowMulTestFun ν f q : ℝ) : ℂ)) p.1 p.2)
              k lam *
            (Real.besselJ ν (lam * y) : ℂ) * (lam : ℂ)) *
        Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) =
      ∫ θ in Ioo (0 : ℝ) (π / 2), F (k, θ) := fun k hk ↦ by
    have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    rw [← integral_mul_const]
    let g_lam : ℝ → ℂ := fun lam ↦
      (hankelSecond d (fun p ↦ fourierFirst (fun q ↦ ((rpowMulTestFun ν f q : ℝ) : ℂ)) p.1 p.2)
          k lam *
        (Real.besselJ ν (lam * y) : ℂ) * (lam : ℂ)) *
      Complex.exp (Complex.I * (⟪x, k⟫ : ℂ))
    change (∫ lam in Ioi (0 : ℝ), g_lam lam) = _
    rw [← image_mul_tan_Ioo_pi_div_two hk_pos]
    have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (π / 2),
        HasDerivWithinAt (fun t : ℝ ↦ ‖k‖ * Real.tan t) (‖k‖ / Real.cos θ ^ 2)
          (Ioo (0 : ℝ) (π / 2)) θ := fun θ hθ ↦ by
      simpa [div_eq_mul_inv] using
        ((Real.hasDerivAt_tan (cos_pos_Ioo hθ).ne').const_mul ‖k‖).hasDerivWithinAt
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
      (injOn_mul_tan_Ioo_pi_div_two hk_pos) g_lam]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hjac : 0 < ‖k‖ / Real.cos θ ^ 2 := div_pos hk_pos (pow_pos (cos_pos_Ioo hθ) 2)
    dsimp only [g_lam, F]
    rw [abs_of_pos hjac, Complex.real_smul]
    have hcomb : ((‖k‖ / Real.cos θ ^ 2 : ℝ) : ℂ) * ((‖k‖ * Real.tan θ : ℝ) : ℂ) =
        ((‖k‖ ^ 2 * Real.tan θ / Real.cos θ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    calc ((‖k‖ / Real.cos θ ^ 2 : ℝ) : ℂ) *
          (hankelSecond d (fun p ↦ fourierFirst (fun q ↦ ((rpowMulTestFun ν f q : ℝ) : ℂ)) p.1 p.2)
              k (‖k‖ * Real.tan θ) *
            (Real.besselJ ν (‖k‖ * Real.tan θ * y) : ℂ) * ((‖k‖ * Real.tan θ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)))
        = hankelSecond d (fun p ↦ fourierFirst (fun q ↦ ((rpowMulTestFun ν f q : ℝ) : ℂ)) p.1 p.2)
              k (‖k‖ * Real.tan θ) *
            (Real.besselJ ν (‖k‖ * Real.tan θ * y) : ℂ) *
            Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) *
            (((‖k‖ / Real.cos θ ^ 2 : ℝ) : ℂ) * ((‖k‖ * Real.tan θ : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hcomb]
  have hint_prod : Integrable F
      ((volume : Measure E).prod (volume.restrict (Ioo (0 : ℝ) (π / 2)))) := by
    have hmeas_eq : (volume : Measure E).prod (volume.restrict (Ioo (0 : ℝ) (π / 2))) =
        (volume : Measure (E × ℝ)).restrict (univ ×ˢ Ioo (0 : ℝ) (π / 2)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hmeas_eq]
    exact integrableOn_fourier_hankel_bessel_prod hd f x hy
  have hstep1 :
      (∫ k : E,
          (∫ lam in Ioi (0 : ℝ),
            hankelSecond d
                (fun p ↦ fourierFirst (fun q ↦ ((rpowMulTestFun ν f q : ℝ) : ℂ)) p.1 p.2)
                k lam *
              (Real.besselJ ν (lam * y) : ℂ) * (lam : ℂ)) *
            Complex.exp (Complex.I * (⟪x, k⟫ : ℂ))) =
        ∫ θ in Ioo (0 : ℝ) (π / 2), ∫ k : E, F (k, θ) := by
    conv_lhs => rw [← restrict_compl_singleton_eq_self (0 : E)]
    rw [setIntegral_congr_fun (measurableSet_singleton (0 : E)).compl hsub_k,
      restrict_compl_singleton_eq_self (0 : E)]
    exact integral_integral_swap hint_prod
  rw [fourier_hankel_inversion_rpowMulTestFun hd f x hy, hstep1]
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hinner_θ : ∀ θ ∈ Ioo (0 : ℝ) (π / 2),
      (∫ k : E, F (k, θ)) =
        (((2 * π) ^ ((1 - (d : ℝ)) / 2) *
          (Real.tan θ ^ ((3 - (d : ℝ)) / 2) / Real.cos θ) : ℝ) : ℂ) *
          ∫ k : E,
            ((‖k‖ ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ) *
              fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ *
              (Real.besselJ ν (‖k‖ * Real.tan θ * y) : ℂ) *
              Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) := fun θ hθ ↦ by
    have hcos_pos : 0 < Real.cos θ := cos_pos_Ioo hθ
    have htan_pos : 0 < Real.tan θ := tan_pos_Ioo hθ
    conv_lhs => rw [← restrict_compl_singleton_eq_self (0 : E)]
    conv_rhs => rw [← restrict_compl_singleton_eq_self (0 : E), ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_singleton (0 : E)).compl fun k hk ↦ ?_
    have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hfs := fourierslice_zero hd f hk hθ
    dsimp only [F]
    rw [hfs]
    let H_val : ℂ := hankelSecond d
      (fun p ↦ fourierFirst (fun q ↦ ((rpowMulTestFun ν f q : ℝ) : ℂ)) p.1 p.2)
      k (‖k‖ * Real.tan θ)
    have hreal_eq :
        ‖k‖ ^ 2 * Real.tan θ / Real.cos θ ^ 2 =
          ((2 * π) ^ ((1 - (d : ℝ)) / 2) * (Real.tan θ ^ ((3 - (d : ℝ)) / 2) / Real.cos θ)) *
            ‖k‖ ^ (((d : ℝ) + 1) / 2) *
            ((2 * π) ^ (((d : ℝ) - 1) / 2) * (Real.tan θ ^ (((d : ℝ) - 1) / 2) / Real.cos θ) *
              ‖k‖ ^ ((3 - (d : ℝ)) / 2)) := by
      have hp1 : (2 * π) ^ ((1 - (d : ℝ)) / 2) * (2 * π) ^ (((d : ℝ) - 1) / 2) = 1 := by
        rw [← Real.rpow_add h2pi_pos, show (1 - (d : ℝ)) / 2 + ((d : ℝ) - 1) / 2 = 0 by ring,
          Real.rpow_zero]
      have hp2 : Real.tan θ ^ ((3 - (d : ℝ)) / 2) * Real.tan θ ^ (((d : ℝ) - 1) / 2) =
          Real.tan θ := by
        rw [← Real.rpow_add htan_pos, show (3 - (d : ℝ)) / 2 + ((d : ℝ) - 1) / 2 = 1 by ring,
          Real.rpow_one]
      have hp3 : ‖k‖ ^ (((d : ℝ) + 1) / 2) * ‖k‖ ^ ((3 - (d : ℝ)) / 2) = ‖k‖ ^ 2 := by
        rw [← Real.rpow_add hk_pos, show ((d : ℝ) + 1) / 2 + (3 - (d : ℝ)) / 2 = 2 by ring,
          Real.rpow_two]
      calc ‖k‖ ^ 2 * Real.tan θ / Real.cos θ ^ 2
          = 1 * (‖k‖ ^ 2 * Real.tan θ) / (Real.cos θ * Real.cos θ) := by ring
        _ = ((2 * π) ^ ((1 - (d : ℝ)) / 2) * (2 * π) ^ (((d : ℝ) - 1) / 2)) *
              ((‖k‖ ^ (((d : ℝ) + 1) / 2) * ‖k‖ ^ ((3 - (d : ℝ)) / 2)) *
                (Real.tan θ ^ ((3 - (d : ℝ)) / 2) * Real.tan θ ^ (((d : ℝ) - 1) / 2))) /
              (Real.cos θ * Real.cos θ) := by rw [hp1, hp2, hp3]
        _ = _ := by ring
    change H_val * (Real.besselJ ν (‖k‖ * Real.tan θ * y) : ℂ) *
          Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) *
          ((‖k‖ ^ 2 * Real.tan θ / Real.cos θ ^ 2 : ℝ) : ℂ) =
        (((2 * π) ^ ((1 - (d : ℝ)) / 2) *
          (Real.tan θ ^ ((3 - (d : ℝ)) / 2) / Real.cos θ) : ℝ) : ℂ) *
          (((‖k‖ ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ) *
            ((((2 * π) ^ (((d : ℝ) - 1) / 2) * (Real.tan θ ^ (((d : ℝ) - 1) / 2) / Real.cos θ) *
              ‖k‖ ^ ((3 - (d : ℝ)) / 2) : ℝ) : ℂ) * H_val) *
            (Real.besselJ ν (‖k‖ * Real.tan θ * y) : ℂ) *
            Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)))
    rw [hreal_eq]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner_θ]
  have hpull :
      (∫ θ in Ioo (0 : ℝ) (π / 2),
          (((2 * π) ^ ((1 - (d : ℝ)) / 2) *
            (Real.tan θ ^ ((3 - (d : ℝ)) / 2) / Real.cos θ) : ℝ) : ℂ) *
            ∫ k : E,
              ((‖k‖ ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ) *
                fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ *
                (Real.besselJ ν (‖k‖ * Real.tan θ * y) : ℂ) *
                Complex.exp (Complex.I * (⟪x, k⟫ : ℂ))) =
        (((2 * π) ^ ((1 - (d : ℝ)) / 2) : ℝ) : ℂ) *
          ∫ θ in Ioo (0 : ℝ) (π / 2),
            ((Real.tan θ ^ ((3 - (d : ℝ)) / 2) / Real.cos θ : ℝ) : ℂ) *
              ∫ k : E,
                ((‖k‖ ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ) *
                  fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ *
                  (Real.besselJ ν (‖k‖ * Real.tan θ * y) : ℂ) *
                  Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    push_cast
    ring
  rw [hpull, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [← Real.rpow_add h2pi_pos]
  congr 1
  ring

end FourierHankelInversion

section SphericalBackprojection

/-- Theorem 1.1, Eq. (1.3) (`thm:fbp`, `eq:fbp`) at weight `p = 0` (`cone.tex:715-738`): spherical
filtered back-projection reconstruction for `d ≥ 2`, `f : 𝓓(upperHalfSpace d, ℝ)`,
`x : ℝ^{d - 1}`, and `y > 0`, `f(x, y) = (2π)^(1 - d) ∫_{0}^{π/2} (cos θ)⁻¹ ∫_{S^{d - 2}}
  (ℐ^{(1 - d)} ℛ^{(0)} f)(x + (y tan θ) n, θ) dn dθ`. -/
theorem conicalRadon_inversion_fbp_zero {d : ℕ} (hd : 2 ≤ d)
    (f : 𝓓(upperHalfSpace d, ℝ)) (x : EuclideanSpace ℝ (Fin (d - 1))) {y : ℝ} (hy : 0 < y) :
    (f (x, y) : ℂ) =
      (((2 * π) ^ (d - 1) : ℝ)⁻¹ : ℂ) *
        ∫ θ in Ioo (0 : ℝ) (π / 2),
          (((Real.cos θ)⁻¹ : ℝ) : ℂ) *
            ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
              rieszFirst d (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ))
                (x + (y * Real.tan θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))) θ
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let S := sphere (0 : E) 1
  have _hne : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := inferInstance
  let ν : ℝ := ((d : ℝ) - 3) / 2
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hinner_bessel : ∀ θ ∈ Ioo (0 : ℝ) (π / 2),
      (∫ k : E,
          ((‖k‖ ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ) *
            fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ *
            (Real.besselJ ν (‖k‖ * Real.tan θ * y) : ℂ) *
            Complex.exp (Complex.I * (⟪x, k⟫ : ℂ))) =
        (((2 * π) ^ (((d : ℝ) - 1) / 2) * (y * Real.tan θ) ^ ν : ℝ) : ℂ) *
          ∫ n : S,
            rieszFirst d (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ))
              (x + (y * Real.tan θ) • (n : E)) θ
            ∂(volume : Measure E).toSphere := fun θ hθ ↦ by
    have htan_pos : 0 < Real.tan θ := tan_pos_Ioo hθ
    let r : ℝ := y * Real.tan θ
    have hr_pos : 0 < r := mul_pos hy htan_pos
    let Φ : E → S → ℂ := fun k n ↦
      Complex.exp (Complex.I * (⟪x - r • (n : E), k⟫ : ℂ)) *
        ((‖k‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) *
        fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ
    have hexp_ps : ∀ k ∈ ({0}ᶜ : Set E),
        ((‖k‖ ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ) *
          fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ *
          (Real.besselJ ν (‖k‖ * Real.tan θ * y) : ℂ) *
          Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) =
        (((2 * π) ^ ((1 - (d : ℝ)) / 2) * r ^ ν : ℝ) : ℂ) *
          ∫ n : S, Φ k n ∂(volume : Measure E).toSphere := fun k hk ↦ by
      have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
      have hps := integral_toSphere_cexp_neg_mul_inner hd hk hr_pos
      have hJ_eq : (Real.besselJ ν (‖k‖ * Real.tan θ * y) : ℂ) =
          (((2 * π) ^ ((1 - (d : ℝ)) / 2) * ‖k‖ ^ ν * r ^ ν : ℝ) : ℂ) *
            ∫ n : S, Complex.exp (-Complex.I * ((r : ℂ) * (⟪k, (n : E)⟫ : ℂ)))
              ∂(volume : Measure E).toSphere := by
        have harg : ‖k‖ * Real.tan θ * y = ‖k‖ * r := by dsimp only [r]; ring
        rw [harg, hps, ← Complex.ofReal_mul]
        congr 1
        have hp1 : (2 * π) ^ ((1 - (d : ℝ)) / 2) * (2 * π) ^ (((d : ℝ) - 1) / 2) = 1 := by
          rw [← Real.rpow_add h2pi_pos, show (1 - (d : ℝ)) / 2 + ((d : ℝ) - 1) / 2 = 0 by ring,
            Real.rpow_zero]
        have hp2 : ‖k‖ ^ ν * ‖k‖ ^ ((3 - (d : ℝ)) / 2) = 1 := by
          rw [← Real.rpow_add hk_pos, show ν + (3 - (d : ℝ)) / 2 = 0 by dsimp only [ν]; ring,
            Real.rpow_zero]
        have hp3 : r ^ ν * r ^ ((3 - (d : ℝ)) / 2) = 1 := by
          rw [← Real.rpow_add hr_pos, show ν + (3 - (d : ℝ)) / 2 = 0 by dsimp only [ν]; ring,
            Real.rpow_zero]
        calc Real.besselJ ν (‖k‖ * r)
            = 1 * 1 * 1 * Real.besselJ ν (‖k‖ * r) := by ring
          _ = ((2 * π) ^ ((1 - (d : ℝ)) / 2) * (2 * π) ^ (((d : ℝ) - 1) / 2)) *
                (‖k‖ ^ ν * ‖k‖ ^ ((3 - (d : ℝ)) / 2)) *
                (r ^ ν * r ^ ((3 - (d : ℝ)) / 2)) * Real.besselJ ν (‖k‖ * r) := by
              rw [hp1, hp2, hp3]
          _ = _ := by ring
      rw [hJ_eq]
      have hk_pow : ‖k‖ ^ (((d : ℝ) + 1) / 2) * ‖k‖ ^ ν = ‖k‖ ^ ((d : ℝ) - 1) := by
        rw [← Real.rpow_add hk_pos]
        congr 1
        dsimp only [ν]
        ring
      let c_k : ℂ := ((‖k‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) *
        fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ *
        Complex.exp (Complex.I * (⟪x, k⟫ : ℂ))
      have hrearr :
          ((‖k‖ ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ) *
              fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ *
              ((((2 * π) ^ ((1 - (d : ℝ)) / 2) * ‖k‖ ^ ν * r ^ ν : ℝ) : ℂ) *
                ∫ n : S, Complex.exp (-Complex.I * ((r : ℂ) * (⟪k, (n : E)⟫ : ℂ)))
                  ∂(volume : Measure E).toSphere) *
              Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) =
            (((2 * π) ^ ((1 - (d : ℝ)) / 2) * r ^ ν : ℝ) : ℂ) *
              (c_k * ∫ n : S, Complex.exp (-Complex.I * ((r : ℂ) * (⟪k, (n : E)⟫ : ℂ)))
                ∂(volume : Measure E).toSphere) := by
        dsimp only [c_k]
        rw [← hk_pow]
        push_cast
        ring
      rw [hrearr]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
      dsimp only [c_k, Φ]
      have hexp_comb :
          Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) *
              Complex.exp (-Complex.I * ((r : ℂ) * (⟪k, (n : E)⟫ : ℂ))) =
            Complex.exp (Complex.I * (⟪x - r • (n : E), k⟫ : ℂ)) := by
        rw [← Complex.exp_add, inner_sub_left, inner_smul_left, real_inner_comm (n : E) k]
        congr 1
        simp only [conj_trivial, Complex.ofReal_sub, Complex.ofReal_mul]
        ring
      calc ((‖k‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) *
            fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ *
            Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) *
            Complex.exp (-Complex.I * ((r : ℂ) * (⟪k, (n : E)⟫ : ℂ)))
          = (Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) *
              Complex.exp (-Complex.I * ((r : ℂ) * (⟪k, (n : E)⟫ : ℂ)))) *
            ((‖k‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) *
            fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ := by ring
        _ = _ := by rw [hexp_comb]
    have hΦ_int : Integrable (Function.uncurry Φ)
        ((volume : Measure E).prod (volume : Measure E).toSphere) := by
      have hd_nn : 0 ≤ (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hfour_cont : Continuous fun k : E ↦
          fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ := by
        have hg_int : Integrable (fun u : E ↦ (conicalRadon d 0 f u θ : ℂ)) volume :=
          (Complex.ofRealCLM.contDiff.comp (contDiff_conicalRadon_left d 0 f hθ)).continuous
            |>.integrable_of_hasCompactSupport
            ((hasCompactSupport_conicalRadon_left 0 f hθ).comp_left Complex.ofReal_zero)
        have heq : (fun k : E ↦ fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ) =
            fun k ↦ 𝓕 (fun u : E ↦ (conicalRadon d 0 f u θ : ℂ)) ((2 * π)⁻¹ • k) := by
          ext k
          rw [fourierFirst_def, MeasureTheory.fourierPhys_eq_fourier]
        rw [heq]
        exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hg_int).comp (continuous_id.const_smul ((2 * π)⁻¹ : ℝ))
      have hΦ_cont : Continuous (Function.uncurry Φ) := by
        have hexp : Continuous fun p : E × S ↦
            Complex.exp (Complex.I * (⟪x - r • (p.2 : E), p.1⟫ : ℂ)) := by
          have hvec : Continuous fun p : E × S ↦ x - r • (p.2 : E) :=
            continuous_const.sub ((continuous_subtype_val.comp continuous_snd).const_smul r)
          have hinn : Continuous fun p : E × S ↦ ⟪x - r • (p.2 : E), p.1⟫ :=
            (innerSL ℝ).continuous₂.comp (hvec.prodMk continuous_fst)
          exact Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp hinn))
        have hpow : Continuous fun p : E × S ↦ ((‖p.1‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp
            ((continuous_fst.norm).rpow_const fun _ ↦ Or.inr hd_nn)
        exact (hexp.mul hpow).mul (hfour_cont.comp continuous_fst)
      have hmaj := (integrable_norm_rpow_mul_fourierFirst_conicalRadon hd 0 f hθ hd_nn).comp_fst
        (volume : Measure E).toSphere
      refine hmaj.mono' hΦ_cont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry, Φ]
      rw [norm_mul, norm_mul, norm_cexp_I_inner, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p.1) _)]
    conv_lhs => rw [← restrict_compl_singleton_eq_self (0 : E)]
    rw [setIntegral_congr_fun (measurableSet_singleton (0 : E)).compl hexp_ps,
      restrict_compl_singleton_eq_self (0 : E), integral_const_mul, integral_integral_swap hΦ_int]
    have hriesz_n : ∀ n : S,
        (∫ k : E, Φ k n) =
          (((2 * π) ^ ((d : ℝ) - 1) : ℝ) : ℂ) *
            rieszFirst d (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) (x - r • (n : E)) θ :=
        fun n ↦ by
      have hr_eq := rieszFirst_conicalRadon_eq_integral hd 0 f (x - r • (n : E)) θ
      have hcancel : (((2 * π) ^ ((d : ℝ) - 1) : ℝ) : ℂ) *
          (((2 * π) ^ (1 - (d : ℝ)) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add h2pi_pos,
          show (d : ℝ) - 1 + (1 - (d : ℝ)) = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
      dsimp only [Φ]
      rw [hr_eq, ← mul_assoc, hcancel, one_mul]
    simp_rw [hriesz_n, integral_const_mul]
    have hantip :
        (∫ n : S, rieszFirst d (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) (x - r • (n : E)) θ
            ∂(volume : Measure E).toSphere) =
          ∫ n : S, rieszFirst d (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) (x + r • (n : E)) θ
            ∂(volume : Measure E).toSphere := by
      rw [← integral_toSphere_neg_eq_self (fun n : S ↦
        rieszFirst d (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) (x + r • (n : E)) θ)]
      refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
      simp [sub_eq_add_neg]
    rw [hantip, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    have hp2pi : (2 * π) ^ ((1 - (d : ℝ)) / 2) * (2 * π) ^ ((d : ℝ) - 1) =
        (2 * π) ^ (((d : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add h2pi_pos]
      congr 1
      ring
    calc (2 * π) ^ ((1 - (d : ℝ)) / 2) * r ^ ν * (2 * π) ^ ((d : ℝ) - 1)
        = ((2 * π) ^ ((1 - (d : ℝ)) / 2) * (2 * π) ^ ((d : ℝ) - 1)) * r ^ ν := by ring
      _ = (2 * π) ^ (((d : ℝ) - 1) / 2) * r ^ ν := by rw [hp2pi]
  have haux := aux1_fourier_bessel_identity hd f x hy
  have hcongr_θ : EqOn
      (fun θ : ℝ ↦
        ((Real.tan θ ^ ((3 - (d : ℝ)) / 2) / Real.cos θ : ℝ) : ℂ) *
          ∫ k : E,
            ((‖k‖ ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ) *
              fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ *
              (Real.besselJ ν (‖k‖ * Real.tan θ * y) : ℂ) *
              Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)))
      (fun θ : ℝ ↦
        (((2 * π) ^ (((d : ℝ) - 1) / 2) * y ^ ν : ℝ) : ℂ) *
          ((((Real.cos θ)⁻¹ : ℝ) : ℂ) *
            ∫ n : S,
              rieszFirst d (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ))
                (x + (y * Real.tan θ) • (n : E)) θ
              ∂(volume : Measure E).toSphere))
      (Ioo (0 : ℝ) (π / 2)) := fun θ hθ ↦ by
    dsimp only
    rw [hinner_bessel θ hθ, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2
    have htan_pos : 0 < Real.tan θ := tan_pos_Ioo hθ
    rw [Real.mul_rpow hy.le htan_pos.le]
    have htan_cancel : Real.tan θ ^ ((3 - (d : ℝ)) / 2) * Real.tan θ ^ ν = 1 := by
      rw [← Real.rpow_add htan_pos, show (3 - (d : ℝ)) / 2 + ν = 0 by dsimp only [ν]; ring,
        Real.rpow_zero]
    calc (Real.tan θ ^ ((3 - (d : ℝ)) / 2) / Real.cos θ) *
          ((2 * π) ^ (((d : ℝ) - 1) / 2) * (y ^ ν * Real.tan θ ^ ν))
        = (2 * π) ^ (((d : ℝ) - 1) / 2) * y ^ ν * (Real.cos θ)⁻¹ *
            (Real.tan θ ^ ((3 - (d : ℝ)) / 2) * Real.tan θ ^ ν) := by ring
      _ = (2 * π) ^ (((d : ℝ) - 1) / 2) * y ^ ν * (Real.cos θ)⁻¹ := by rw [htan_cancel, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr_θ, integral_const_mul, ← mul_assoc] at haux
  have hpref :
      (((2 * π) ^ (3 * (1 - (d : ℝ)) / 2) : ℝ) : ℂ) *
        (((2 * π) ^ (((d : ℝ) - 1) / 2) * y ^ ν : ℝ) : ℂ) =
      ((y ^ ν : ℝ) : ℂ) * (((2 * π) ^ (d - 1) : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    have hp : (2 * π) ^ (3 * (1 - (d : ℝ)) / 2) * (2 * π) ^ (((d : ℝ) - 1) / 2) =
        ((2 * π) ^ (d - 1))⁻¹ := by
      rw [← Real.rpow_add h2pi_pos,
        show 3 * (1 - (d : ℝ)) / 2 + ((d : ℝ) - 1) / 2 = -((d - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring,
        Real.rpow_neg h2pi_pos.le, Real.rpow_natCast]
    calc (2 * π) ^ (3 * (1 - (d : ℝ)) / 2) * ((2 * π) ^ (((d : ℝ) - 1) / 2) * y ^ ν)
        = ((2 * π) ^ (3 * (1 - (d : ℝ)) / 2) * (2 * π) ^ (((d : ℝ) - 1) / 2)) * y ^ ν := by ring
      _ = y ^ ν * ((2 * π) ^ (d - 1))⁻¹ := by rw [hp, mul_comm]
  rw [hpref, mul_assoc, Complex.ofReal_mul] at haux
  have hy_ne : ((y ^ ν : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hy _).ne'
  exact mul_left_cancel₀ hy_ne haux

/-- Auxiliary outer `L¹(0, π / 2)` integrability lemma for Theorem 1.1, Eq. (1.3)
(`cone.tex:251-260`) for all `d ≥ 2`, `p ∈ ℝ`, `f : 𝓓(upperHalfSpace d, ℝ)`, `x : ℝ^{d - 1}`,
and `y ∈ ℝ`. -/
theorem integrableOn_conicalRadon_inversion_fbp {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) (x : EuclideanSpace ℝ (Fin (d - 1))) (y : ℝ) :
    IntegrableOn
      (fun θ : ℝ ↦
        (((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
          ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
            rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
              (x + (y * Real.tan θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))) θ
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere)
      (Ioo (0 : ℝ) (π / 2)) := by
  have hprod :=
    (integrable_Ioo_prod_toSphere_rieszFirst_conicalRadon hd p f x y).integral_prod_left
  refine hprod.congr (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [integral_const_mul]

/-- Theorem 1.1, Eq. (1.3) (`thm:fbp`, `eq:fbp`, `cone.tex:248-260`, `ℂ`-valued form): first exact
spherical filtered back-projection reconstruction formula for every `d ≥ 2`, `p ∈ ℝ`,
`f : 𝓓(upperHalfSpace d, ℝ)`, `x : ℝ^{d - 1}`, and `y > 0`,
`f(x, y) = (y ^ p / (2π)^(d - 1)) ∫_{0}^{π/2} (cos θ ^ (1 + p))⁻¹ ∫_{S^{d - 2}}
  (ℐ^{(1 - d)} ℛ^{(p)} f)(x + (y tan θ) n, θ) dn dθ`. -/
theorem conicalRadon_inversion_fbp {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) (x : EuclideanSpace ℝ (Fin (d - 1))) {y : ℝ} (hy : 0 < y) :
    (f (x, y) : ℂ) =
      ((y ^ p / (2 * π) ^ (d - 1) : ℝ) : ℂ) *
        ∫ θ in Ioo (0 : ℝ) (π / 2),
          (((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
            ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
              rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
                (x + (y * Real.tan θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))) θ
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let S := sphere (0 : E) 1
  have h0 := conicalRadon_inversion_fbp_zero hd (rpowMulTestFun (-p) f) x hy
  rw [rpowMulTestFun_apply, Complex.ofReal_mul] at h0
  have hcongr : EqOn
      (fun θ : ℝ ↦
        (((Real.cos θ)⁻¹ : ℝ) : ℂ) *
          ∫ n : S,
            rieszFirst d (fun q ↦ (conicalRadon d 0 (rpowMulTestFun (-p) f) q.1 q.2 : ℂ))
              (x + (y * Real.tan θ) • (n : E)) θ
            ∂(volume : Measure E).toSphere)
      (fun θ : ℝ ↦
        (((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
          ∫ n : S,
            rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
              (x + (y * Real.tan θ) • (n : E)) θ
            ∂(volume : Measure E).toSphere)
      (Ioo (0 : ℝ) (π / 2)) := fun θ hθ ↦ by
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
    exact (inv_cos_rpow_mul_rieszFirst_conicalRadon hd p f _ hθ).symm
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr] at h0
  have hyp : ((y ^ p : ℝ) : ℂ) * ((y ^ (-p) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  calc (f (x, y) : ℂ)
      = ((y ^ p : ℝ) : ℂ) * (((y ^ (-p) : ℝ) : ℂ) * (f (x, y) : ℂ)) := by
          rw [← mul_assoc, hyp, one_mul]
    _ = ((y ^ p / (2 * π) ^ (d - 1) : ℝ) : ℂ) *
          ∫ θ in Ioo (0 : ℝ) (π / 2),
            (((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
              ∫ n : S,
                rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
                  (x + (y * Real.tan θ) • (n : E)) θ
                ∂(volume : Measure E).toSphere := by
          rw [h0, ← mul_assoc]
          congr 1
          push_cast
          ring

/-- Theorem 1.1, Eq. (1.3) (`thm:fbp`, `eq:fbp`, `cone.tex:248-260`, `ℝ`-valued form): first exact
spherical filtered back-projection reconstruction formula for every `d ≥ 2`, `p ∈ ℝ`,
`f : 𝓓(upperHalfSpace d, ℝ)`, `x : ℝ^{d - 1}`, and `y > 0`, equating `f(x, y)` to the real
filtered back-projection integral of `n ↦ (ℐ^{(1 - d)} ℛ^{(p)} f (x + (y tan θ) n, θ)).re`. -/
theorem conicalRadon_inversion_fbp_real {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) (x : EuclideanSpace ℝ (Fin (d - 1))) {y : ℝ} (hy : 0 < y) :
    f (x, y) =
      (y ^ p / (2 * π) ^ (d - 1)) *
        ∫ θ in Ioo (0 : ℝ) (π / 2),
          (Real.cos θ ^ (1 + p))⁻¹ *
            ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
              (rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
                (x + (y * Real.tan θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))) θ).re
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let S := sphere (0 : E) 1
  have h := congrArg Complex.re (conicalRadon_inversion_fbp hd p f x hy)
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h
  have hint_outer := integrableOn_conicalRadon_inversion_fbp hd p f x y
  have hre_outer :
      (∫ θ in Ioo (0 : ℝ) (π / 2),
          (((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
            ∫ n : S,
              rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
                (x + (y * Real.tan θ) • (n : E)) θ
              ∂(volume : Measure E).toSphere).re =
        ∫ θ in Ioo (0 : ℝ) (π / 2),
          (Real.cos θ ^ (1 + p))⁻¹ *
            ∫ n : S,
              (rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
                (x + (y * Real.tan θ) • (n : E)) θ).re
              ∂(volume : Measure E).toSphere := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_outer]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    dsimp only [Complex.reCLM_apply]
    rw [Complex.re_ofReal_mul]
    congr 1
    have hcont_n : Continuous fun n : S ↦
        rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
          (x + (y * Real.tan θ) • (n : E)) θ := by
      have harg : Continuous fun n : S ↦ (x + (y * Real.tan θ) • (n : E), θ) :=
        (continuous_const.add (continuous_subtype_val.const_smul (y * Real.tan θ))).prodMk
          continuous_const
      exact (continuousOn_rieszFirst_conicalRadon hd p f).comp_continuous harg
        fun n ↦ ⟨mem_univ _, hθ⟩
    have hint_n : Integrable
        (fun n : S ↦ rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
          (x + (y * Real.tan θ) • (n : E)) θ)
        (volume : Measure E).toSphere :=
      hcont_n.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_n]
    rfl
  rwa [hre_outer] at h

end SphericalBackprojection

section CartesianBackprojection

private lemma tan_jac_weight_eq {y : ℝ} (hy : 0 < y) (p : ℝ)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    (y / Real.cos θ ^ 2) * ((y * Real.tan θ) ^ 2 + y ^ 2) ^ ((p - 1) / 2) =
      y ^ p * (Real.cos θ ^ (1 + p))⁻¹ := by
  have hcos : 0 < Real.cos θ := cos_pos_Ioo hθ
  have hsq : (y * Real.tan θ) ^ 2 + y ^ 2 = (y / Real.cos θ) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos.ne']
    exact Real.sin_sq_add_cos_sq θ
  have hyc : 0 < y / Real.cos θ := div_pos hy hcos
  have hrpow : ((y / Real.cos θ) ^ 2) ^ ((p - 1) / 2) = y ^ (p - 1) * Real.cos θ ^ (1 - p) := by
    rw [← Real.rpow_natCast (y / Real.cos θ) 2, ← Real.rpow_mul hyc.le,
      show ((2 : ℕ) : ℝ) * ((p - 1) / 2) = p - 1 by push_cast; ring, Real.div_rpow hy.le hcos.le,
      div_eq_mul_inv, ← Real.rpow_neg hcos.le, show -(p - 1) = 1 - p by ring]
  rw [hsq, hrpow]
  have hy_comb : y * y ^ (p - 1) = y ^ p := by
    calc y * y ^ (p - 1) = y ^ (1 : ℝ) * y ^ (p - 1) := by rw [Real.rpow_one]
      _ = y ^ p := by rw [← Real.rpow_add hy]; congr 1; ring
  have hcos_comb : Real.cos θ ^ (1 - p) / Real.cos θ ^ 2 = (Real.cos θ ^ (1 + p))⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_sub hcos, show 1 - p - 2 = -(1 + p) by ring,
      Real.rpow_neg hcos.le]
  calc (y / Real.cos θ ^ 2) * (y ^ (p - 1) * Real.cos θ ^ (1 - p))
      = (y * y ^ (p - 1)) * (Real.cos θ ^ (1 - p) / Real.cos θ ^ 2) := by ring
    _ = y ^ p * (Real.cos θ ^ (1 + p))⁻¹ := by rw [hy_comb, hcos_comb]

/-- Theorem 1.1, Eq. (1.4) (`thm:fbp`, `eq:fbp2`, `cone.tex:262-278`, `ℂ`-valued form): second exact
Cartesian filtered back-projection reconstruction formula for every `d ≥ 2`, `p ∈ ℝ`,
`f : 𝓓(upperHalfSpace d, ℝ)`, `x : ℝ^{d - 1}`, and `y > 0`,
`f(x, y) = (2π)^(1 - d) ∫_{ℝ^{d - 1}} ((‖u - x‖^2 + y^2)^((p - 1)/2) / ‖u - x‖^(d - 2)) *
  (ℐ^{(1 - d)} ℛ^{(p)} f)(u, arctan(‖u - x‖ / y)) du`. -/
theorem conicalRadon_inversion_fbp2 {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) (x : EuclideanSpace ℝ (Fin (d - 1))) {y : ℝ} (hy : 0 < y) :
    (f (x, y) : ℂ) =
      (((2 * π) ^ (d - 1) : ℝ)⁻¹ : ℂ) *
        ∫ u : EuclideanSpace ℝ (Fin (d - 1)),
          ((((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖ ^ (d - 2) : ℝ) : ℂ) *
            rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
              u (Real.arctan (‖u - x‖ / y))) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let S := sphere (0 : E) 1
  have _hne : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  let F_u : E → ℂ := fun u ↦
    ((((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖ ^ (d - 2) : ℝ) : ℂ) *
      rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) u (Real.arctan (‖u - x‖ / y)))
  have hFu_int : Integrable F_u volume :=
    integrable_conicalRadon_inversion_fbp2_integrand hd p f x hy
  let G_v : E → ℂ := fun v ↦ F_u (x + v)
  have hGv_int : Integrable G_v volume := hFu_int.comp_add_left x
  have hshift : (∫ u : E, F_u u) = ∫ v : E, G_v v :=
    (integral_add_left_eq_self F_u x).symm
  change (f (x, y) : ℂ) = (((2 * π) ^ (d - 1) : ℝ)⁻¹ : ℂ) * ∫ u : E, F_u u
  rw [hshift, TauCeti.integral_eq_integral_Ioi_integral_toSphere G_v hGv_int,
    finrank_euclideanSpace_fin, show d - 1 - 1 = d - 2 by omega]
  let g_r : ℝ → ℂ := fun r ↦
    (((r ^ 2 + y ^ 2) ^ ((p - 1) / 2) : ℝ) : ℂ) *
      ∫ n : S,
        rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
          (x + r • (n : E)) (Real.arctan (r / y))
        ∂(volume : Measure E).toSphere
  have hcongr_r : EqOn
      (fun r : ℝ ↦ r ^ (d - 2) • ∫ n : S, G_v (r • (n : E)) ∂(volume : Measure E).toSphere)
      g_r (Ioi (0 : ℝ)) := fun r (hr : 0 < r) ↦ by
    dsimp only [G_v, F_u, g_r]
    rw [Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
    have hnorm : ‖x + r • (n : E) - x‖ = r := by
      rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere n, mul_one,
        Real.norm_of_nonneg hr.le]
    dsimp only
    rw [hnorm, ← mul_assoc, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ (pow_ne_zero (d - 2) hr.ne')]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_r, ← image_mul_tan_Ioo_pi_div_two hy]
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (π / 2),
      HasDerivWithinAt (fun t : ℝ ↦ y * Real.tan t) (y / Real.cos θ ^ 2)
        (Ioo (0 : ℝ) (π / 2)) θ := fun θ hθ ↦ by
    simpa [div_eq_mul_inv] using
      ((Real.hasDerivAt_tan (cos_pos_Ioo hθ).ne').const_mul y).hasDerivWithinAt
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
    (injOn_mul_tan_Ioo_pi_div_two hy) g_r]
  have hcongr_θ : EqOn
      (fun θ : ℝ ↦ |y / Real.cos θ ^ 2| • g_r (y * Real.tan θ))
      (fun θ : ℝ ↦
        ((y ^ p : ℝ) : ℂ) *
          ((((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
            ∫ n : S,
              rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
                (x + (y * Real.tan θ) • (n : E)) θ
              ∂(volume : Measure E).toSphere))
      (Ioo (0 : ℝ) (π / 2)) := fun θ hθ ↦ by
    have hjac : 0 < y / Real.cos θ ^ 2 := div_pos hy (pow_pos (cos_pos_Ioo hθ) 2)
    have harctan : Real.arctan (y * Real.tan θ / y) = θ := by
      rw [mul_div_cancel_left₀ _ hy.ne', Real.arctan_tan (by linarith [Real.pi_pos, hθ.1]) hθ.2]
    dsimp only [g_r]
    rw [abs_of_pos hjac, Complex.real_smul, harctan, ← mul_assoc, ← Complex.ofReal_mul,
      tan_jac_weight_eq hy p hθ, Complex.ofReal_mul, mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr_θ, integral_const_mul, ← mul_assoc,
    conicalRadon_inversion_fbp hd p f x hy]
  congr 1
  push_cast
  ring

/-- Theorem 1.1, Eq. (1.4) (`thm:fbp`, `eq:fbp2`, `cone.tex:262-278`, `ℝ`-valued form): second exact
Cartesian filtered back-projection reconstruction formula for every `d ≥ 2`, `p ∈ ℝ`,
`f : 𝓓(upperHalfSpace d, ℝ)`, `x : ℝ^{d - 1}`, and `y > 0`, equating `f(x, y)` to the real
Cartesian filtered back-projection integral of
`u ↦ (ℐ^{(1 - d)} ℛ^{(p)} f (u, arctan(‖u - x‖ / y))).re`. -/
theorem conicalRadon_inversion_fbp2_real {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) (x : EuclideanSpace ℝ (Fin (d - 1))) {y : ℝ} (hy : 0 < y) :
    f (x, y) =
      ((2 * π) ^ (d - 1))⁻¹ *
        ∫ u : EuclideanSpace ℝ (Fin (d - 1)),
          (((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖ ^ (d - 2)) *
            (rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
              u (Real.arctan (‖u - x‖ / y))).re) := by
  have h := congrArg Complex.re (conicalRadon_inversion_fbp2 hd p f x hy)
  rw [← Complex.ofReal_inv, Complex.ofReal_re, Complex.re_ofReal_mul] at h
  have hint := integrable_conicalRadon_inversion_fbp2_integrand hd p f x hy
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at h
  refine h.trans ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only [Complex.reCLM_apply]
  exact Complex.re_ofReal_mul _ _

end CartesianBackprojection

section NonVacuity

private noncomputable def reconBumpX (d : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin (d - 1))) :=
  ⟨3, 4, by norm_num, by norm_num⟩

private noncomputable def reconBumpY : ContDiffBump (2 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def reconBumpTestFun (d : ℕ) : 𝓓(upperHalfSpace d, ℝ) where
  toFun q := reconBumpX d q.1 * reconBumpY q.2
  contDiff' :=
    ((reconBumpX d).contDiff.comp contDiff_fst).mul (reconBumpY.contDiff.comp contDiff_snd)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 4).prod
        (isCompact_closedBall (2 : ℝ) 1)) ?_
    rintro ⟨x, y⟩ hxy
    have hbx : reconBumpX d x ≠ 0 := left_ne_zero_of_mul hxy
    have hby : reconBumpY y ≠ 0 := right_ne_zero_of_mul hxy
    rw [← Function.mem_support, (reconBumpX d).support_eq] at hbx
    rw [← Function.mem_support, reconBumpY.support_eq] at hby
    exact ⟨ball_subset_closedBall hbx, ball_subset_closedBall hby⟩
  tsupport_subset' := by
    have hsub : Function.support (fun q : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦
        reconBumpX d q.1 * reconBumpY q.2) ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 4 ×ˢ closedBall (2 : ℝ) 1 := by
      rintro ⟨x, y⟩ hxy
      have hbx : reconBumpX d x ≠ 0 := left_ne_zero_of_mul hxy
      have hby : reconBumpY y ≠ 0 := right_ne_zero_of_mul hxy
      rw [← Function.mem_support, (reconBumpX d).support_eq] at hbx
      rw [← Function.mem_support, reconBumpY.support_eq] at hby
      exact ⟨ball_subset_closedBall hbx, ball_subset_closedBall hby⟩
    refine (closure_minimal hsub (isClosed_closedBall.prod isClosed_closedBall)).trans ?_
    rintro ⟨_, y⟩ ⟨_, hy⟩
    rw [mem_closedBall, Real.dist_eq, abs_le] at hy
    change 0 < y
    linarith

/-- Intended-domain non-vacuity witness: for every dimension `d ≥ 2` and every weight `p ∈ ℝ`,
there exist a smooth compactly supported test function `f : 𝓓(upperHalfSpace d, ℝ)` and a
reconstruction point `(x, y) ∈ ℝ^{d - 1} × (0, ∞)` such that `0 < f(x, y)` and both spherical and
Cartesian filtered back-projection integrals are Lebesgue integrable and converge to
`f(x, y) > 0`. -/
theorem exists_conicalRadon_inversion_pos {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    ∃ (f : 𝓓(upperHalfSpace d, ℝ)) (x : EuclideanSpace ℝ (Fin (d - 1))) (y : ℝ),
      0 < y ∧ 0 < f (x, y) ∧
      IntegrableOn
        (fun θ : ℝ ↦
          (((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
            ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
              rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
                (x + (y * Real.tan θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))) θ
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere)
        (Ioo (0 : ℝ) (π / 2)) ∧
      Integrable
        (fun u : EuclideanSpace ℝ (Fin (d - 1)) ↦
          ((((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖ ^ (d - 2) : ℝ) : ℂ) *
            rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
              u (Real.arctan (‖u - x‖ / y))))
        volume ∧
      (y ^ p / (2 * π) ^ (d - 1)) *
          (∫ θ in Ioo (0 : ℝ) (π / 2),
            (Real.cos θ ^ (1 + p))⁻¹ *
              ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
                (rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
                  (x + (y * Real.tan θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))) θ).re
                ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere) =
        f (x, y) ∧
      ((2 * π) ^ (d - 1))⁻¹ *
          (∫ u : EuclideanSpace ℝ (Fin (d - 1)),
            (((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖ ^ (d - 2)) *
              (rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
                u (Real.arctan (‖u - x‖ / y))).re)) =
        f (x, y) := by
  let f : 𝓓(upperHalfSpace d, ℝ) := reconBumpTestFun d
  have hf_val : f (0, 2) = 1 := by
    have hx_mem : (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (reconBumpX d).rIn :=
      mem_closedBall_self (reconBumpX d).rIn_pos.le
    have hy_mem : (2 : ℝ) ∈ closedBall (2 : ℝ) reconBumpY.rIn :=
      mem_closedBall_self reconBumpY.rIn_pos.le
    change reconBumpX d 0 * reconBumpY 2 = 1
    rw [(reconBumpX d).one_of_mem_closedBall hx_mem, reconBumpY.one_of_mem_closedBall hy_mem,
      mul_one]
  refine ⟨f, 0, 2, two_pos, by rw [hf_val]; exact one_pos,
    integrableOn_conicalRadon_inversion_fbp hd p f 0 2,
    integrable_conicalRadon_inversion_fbp2_integrand hd p f 0 two_pos,
    (conicalRadon_inversion_fbp_real hd p f 0 two_pos).symm,
    (conicalRadon_inversion_fbp2_real hd p f 0 two_pos).symm⟩

end NonVacuity

end Papers.arxiv_1310_0239
