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

public import Papers.arxiv_1310_0239.FourierSlice

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Low-Dimensional and Odd-Dimensional Filtration Operators for the Conical Radon Transform

This module formalizes the coordinate equivalences and differential/singular-integral operator
identifications underlying the explicit two-, three-, and odd-dimensional conical back-projection
formulas in Haltmeier (`arXiv:1310.0239v1`):

1. **One-dimensional Euclidean coordinate equivalence (`ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)`)**:
   Constructs `euclideanFinOneEquiv`, proves Lebesgue integrability and integral transfer, reduces
   `S^0` spherical shift integrals to two-point sums, and intertwines `MeasureTheory.fourierPhys`
   and `MeasureTheory.rieszNegOrder` along `euclideanFinOneEquiv`.
2. **One-dimensional Hilbert transform and `∂_u H_u = ℐ^{-1}` (`d = 2`)**:
   Defines the real first-argument Cauchy principal-value Hilbert transform `hilbertFirstReal`,
   records the physics-Fourier multiplier representations of `∂_u` and `H_u`, and proves that for
   every `θ ∈ (0, π / 2)` the spatial derivative of `hilbertFirstReal` applied to
   `conicalRadon 2 p f` equals `rieszFirst 2`.
3. **Iterated Laplacians and `ℐ^{(1 - d)} = (-1)^m Δ_u^m` for odd dimensions `d = 2m + 1`**:
   Proves real-to-complex compatibility of iterated Laplacians `Δ^[m]`, identifies `rieszFirst`
   on `conicalRadon (2 * m + 1) p f` with `(-1) ^ m * Δ_u ^ m`, specializes at `d = 3` (`m = 1`)
   to `-Δ_u`, and establishes non-vanishing witnesses on smooth test functions for `d = 2`,
   `d = 3`, and all odd `d ≥ 3`.

## Main declarations

* `Papers.arxiv_1310_0239.euclideanFinOneEquiv`: linear isometry equivalence
  `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)`, with `euclideanFinOneEquiv_def`,
  `euclideanFinOneEquiv_apply`, `euclideanFinOneEquiv_symm_apply`, and
  `norm_euclideanFinOneEquiv_sub`.
* `Papers.arxiv_1310_0239.integrable_comp_euclideanFinOneEquiv_iff`,
  `Papers.arxiv_1310_0239.integral_euclideanFinOne_eq_integral_real`,
  `Papers.arxiv_1310_0239.integral_toSphere_fin_one_shift`,
  `Papers.arxiv_1310_0239.integral_toSphere_fin_one_shift_unit`: `ℝ¹` and `S^0` integral
  transfers, with `conicalRadon_two_eq` giving the explicit two-ray formula for `d = 2`.
* `Papers.arxiv_1310_0239.fourierPhys_comp_euclideanFinOneEquiv`,
  `Papers.arxiv_1310_0239.rieszNegOrder_euclideanFinOneEquiv`: intertwining of physics Fourier
  and negative-order Riesz operators with `euclideanFinOneEquiv`.
* `Papers.arxiv_1310_0239.hilbertFirstReal`: real principal-value Hilbert transform in the first
  argument, with `hilbertFirstReal_def`, `hilbertFirstReal_zero`, `ofReal_hilbertFirstReal`,
  `hasDerivAt_hilbertFirstReal`, `deriv_hilbertFirstReal_eq_rieszNegOrder_one_re`,
  `ofReal_deriv_hilbertFirstReal_eq_rieszNegOrder_one`, `fourierPhys_deriv`, and
  `hilbertTransformPV_eq_fourierPhys_integral`.
* `Papers.arxiv_1310_0239.hasDerivAt_hilbertFirstReal_conicalRadon`,
  `Papers.arxiv_1310_0239.deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst`,
  `Papers.arxiv_1310_0239.deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst_re`:
  `∂_u H_u ℛ^{(p)} f = ℐ^{-1} ℛ^{(p)} f` for `d = 2`.
* `Papers.arxiv_1310_0239.iterate_laplacian_ofReal`,
  `Papers.arxiv_1310_0239.laplacian_ofReal`,
  `Papers.arxiv_1310_0239.rieszFirst_odd_eq_iterate_laplacian`,
  `Papers.arxiv_1310_0239.rieszFirst_conicalRadon_odd_eq_iterate_laplacian`,
  `Papers.arxiv_1310_0239.rieszFirst_conicalRadon_odd_re_eq_iterate_laplacian`,
  `Papers.arxiv_1310_0239.rieszFirst_conicalRadon_three_eq_neg_laplacian`,
  `Papers.arxiv_1310_0239.rieszFirst_conicalRadon_three_re_eq_neg_laplacian`:
  odd-dimensional and `d = 3` Laplacian identifications of `rieszFirst`.
* `Papers.arxiv_1310_0239.exists_deriv_hilbertFirstReal_conicalRadon_ne_zero`,
  `Papers.arxiv_1310_0239.exists_iterate_laplacian_conicalRadon_odd_ne_zero`,
  `Papers.arxiv_1310_0239.exists_laplacian_conicalRadon_three_ne_zero`: intended-domain
  non-vacuity witnesses.

## Source correspondence

Source: Markus Haltmeier, `arXiv:1310.0239v1` (`cone.tex`).

* Corollary 1.2 (`thm:fbp-23d`, `cone.tex:294-355`): 1D coordinate/sphere reductions
  `euclideanFinOneEquiv`, `integral_toSphere_fin_one_shift`,
  `integral_toSphere_fin_one_shift_unit`, and `hilbertFirstReal`.
* Corollary 1.2 proof (`it:fbp-2d`, `it:fbp-3d`, `cone.tex:357-364`): `fourierPhys_deriv`,
  `hilbertTransformPV_eq_fourierPhys_integral`, `deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst`,
  `deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst_re`,
  `rieszFirst_conicalRadon_three_eq_neg_laplacian`, and
  `rieszFirst_conicalRadon_three_re_eq_neg_laplacian`.
* `cone.tex:370-372`: `rieszFirst_conicalRadon_odd_eq_iterate_laplacian` and
  `rieszFirst_conicalRadon_odd_re_eq_iterate_laplacian`.
-/

public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped ContDiff Distributions FourierTransform Laplacian Real RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_1310_0239

/-! ### Section 1: 1D Euclidean Coordinate Equivalence -/

section EuclideanFinOne

/-- Canonical linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)` sending `t` to
`EuclideanSpace.single 0 t` with inverse `v ↦ v 0`. -/
noncomputable def euclideanFinOneEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := EuclideanSpace.single 0 t
  invFun v := v 0
  map_add' _ _ := PiLp.single_add 2 (0 : Fin 1)
  map_smul' c t := by
    change WithLp.toLp 2 (Pi.single (M := fun _ : Fin 1 ↦ ℝ) 0 (c • t)) =
      c • WithLp.toLp 2 (Pi.single (M := fun _ : Fin 1 ↦ ℝ) 0 t)
    rw [Pi.single_smul, WithLp.toLp_smul]
  left_inv t := by simp
  right_inv v := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp
  norm_map' t := by
    change ‖EuclideanSpace.single (0 : Fin 1) t‖ = ‖t‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.single_eq_same, Real.sqrt_sq (norm_nonneg t)]

/-- Definitional unfolding of `euclideanFinOneEquiv` in terms of `EuclideanSpace.single 0`. -/
theorem euclideanFinOneEquiv_def (t : ℝ) :
    euclideanFinOneEquiv t = EuclideanSpace.single 0 t := by
  unfold euclideanFinOneEquiv
  rfl

/-- Coordinate evaluation of `euclideanFinOneEquiv`. -/
@[simp]
theorem euclideanFinOneEquiv_apply (t : ℝ) (i : Fin 1) :
    euclideanFinOneEquiv t i = t := by
  rw [euclideanFinOneEquiv_def, Fin.fin_one_eq_zero i]
  simp

/-- Inverse evaluation of `euclideanFinOneEquiv` at coordinate `0`. -/
@[simp]
theorem euclideanFinOneEquiv_symm_apply (v : EuclideanSpace ℝ (Fin 1)) :
    euclideanFinOneEquiv.symm v = v 0 := by
  unfold euclideanFinOneEquiv
  rfl

/-- Distance preservation for `euclideanFinOneEquiv`:
`‖euclideanFinOneEquiv u - euclideanFinOneEquiv x‖ = |u - x|`. -/
theorem norm_euclideanFinOneEquiv_sub (u x : ℝ) :
    ‖euclideanFinOneEquiv u - euclideanFinOneEquiv x‖ = |u - x| := by
  rw [← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

/-- Integrability transfer along `euclideanFinOneEquiv`. -/
theorem integrable_comp_euclideanFinOneEquiv_iff {E' : Type*} [NormedAddCommGroup E']
    (G : EuclideanSpace ℝ (Fin 1) → E') :
    Integrable (fun t : ℝ ↦ G (euclideanFinOneEquiv t)) volume ↔ Integrable G volume :=
  euclideanFinOneEquiv.measurePreserving.integrable_comp_emb
    euclideanFinOneEquiv.toMeasurableEquiv.measurableEmbedding

/-- Bochner integral transfer from `EuclideanSpace ℝ (Fin 1)` to `ℝ` along
`euclideanFinOneEquiv`. -/
theorem integral_euclideanFinOne_eq_integral_real {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (G : EuclideanSpace ℝ (Fin 1) → E') :
    ∫ v : EuclideanSpace ℝ (Fin 1), G v = ∫ t : ℝ, G (euclideanFinOneEquiv t) :=
  (euclideanFinOneEquiv.measurePreserving.integral_comp'
    (f := euclideanFinOneEquiv.toMeasurableEquiv) G).symm

private lemma euclideanFinOneEquiv_add_smul_pos (x r : ℝ) :
    euclideanFinOneEquiv x + r • (MeasureTheory.finOneSpherePos : EuclideanSpace ℝ (Fin 1)) =
      euclideanFinOneEquiv (x + r) := by
  ext i
  simp

private lemma euclideanFinOneEquiv_add_smul_neg (x r : ℝ) :
    euclideanFinOneEquiv x + r • (MeasureTheory.finOneSphereNeg : EuclideanSpace ℝ (Fin 1)) =
      euclideanFinOneEquiv (x - r) := by
  ext i
  simp [sub_eq_add_neg]

/-- Surface-measure integral of a shifted profile over the zero-sphere
`S^0 ⊂ EuclideanSpace ℝ (Fin 1)` reduces to the two-point sum at `x + r` and `x - r`. -/
theorem integral_toSphere_fin_one_shift {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] (G : EuclideanSpace ℝ (Fin 1) → E') (x r : ℝ) :
    ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        G (euclideanFinOneEquiv x + r • (n : EuclideanSpace ℝ (Fin 1)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere =
      G (euclideanFinOneEquiv (x + r)) + G (euclideanFinOneEquiv (x - r)) := by
  rw [MeasureTheory.toSphere_fin_one_eq_dirac_add_dirac,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac, euclideanFinOneEquiv_add_smul_pos,
    euclideanFinOneEquiv_add_smul_neg]

private lemma eq_one_or_neg_one_of_mem_sphere_fin_one
    (n₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (n₀ : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨ (n₀ : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
  have hnorm : |(n₀ : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
    have h := norm_eq_of_mem_sphere n₀
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
      abs_abs] at h
  exact (abs_eq zero_le_one).mp hnorm

/-- For any choice of unit vector `n₀ ∈ S^0`, the `S^0` sphere-shift integral equals the symmetric
two-point sum `G (x + r n₀) + G (x - r n₀)`. -/
theorem integral_toSphere_fin_one_shift_unit {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E'] (G : EuclideanSpace ℝ (Fin 1) → E') (x r : ℝ)
    (n₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        G (euclideanFinOneEquiv x + r • (n : EuclideanSpace ℝ (Fin 1)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere =
      G (euclideanFinOneEquiv x + r • (n₀ : EuclideanSpace ℝ (Fin 1))) +
        G (euclideanFinOneEquiv x - r • (n₀ : EuclideanSpace ℝ (Fin 1))) := by
  rw [integral_toSphere_fin_one_shift]
  rcases eq_one_or_neg_one_of_mem_sphere_fin_one n₀ with h1 | hm1
  · have hp : euclideanFinOneEquiv x + r • (n₀ : EuclideanSpace ℝ (Fin 1)) =
        euclideanFinOneEquiv (x + r) := by
      ext i
      rw [Fin.fin_one_eq_zero i]
      simp [h1]
    have hn : euclideanFinOneEquiv x - r • (n₀ : EuclideanSpace ℝ (Fin 1)) =
        euclideanFinOneEquiv (x - r) := by
      ext i
      rw [Fin.fin_one_eq_zero i]
      simp [h1]
    rw [hp, hn]
  · have hp : euclideanFinOneEquiv x + r • (n₀ : EuclideanSpace ℝ (Fin 1)) =
        euclideanFinOneEquiv (x - r) := by
      ext i
      rw [Fin.fin_one_eq_zero i]
      simp [hm1, sub_eq_add_neg]
    have hn : euclideanFinOneEquiv x - r • (n₀ : EuclideanSpace ℝ (Fin 1)) =
        euclideanFinOneEquiv (x + r) := by
      ext i
      rw [Fin.fin_one_eq_zero i]
      simp [hm1, sub_eq_add_neg]
    rw [hp, hn, add_comm]

/-- Explicit two-ray integral formula for the planar (`d = 2`) conical Radon transform:
`conicalRadon 2 p f (euclideanFinOneEquiv u) θ` integrates the sum along the two rays
`(u + s sin θ, s cos θ)` and `(u - s sin θ, s cos θ)`. -/
theorem conicalRadon_two_eq (p : ℝ) (f : 𝓓(upperHalfSpace 2, ℝ)) (u θ : ℝ) :
    conicalRadon 2 p f (euclideanFinOneEquiv u) θ =
      ∫ s in Ioi (0 : ℝ), s ^ (-p) *
        (f (euclideanFinOneEquiv (u + s * Real.sin θ), s * Real.cos θ) +
          f (euclideanFinOneEquiv (u - s * Real.sin θ), s * Real.cos θ)) := by
  rw [conicalRadon_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [Nat.sub_self, pow_zero, mul_one,
    integral_toSphere_fin_one_shift
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ f (v, s * Real.cos θ)) u (s * Real.sin θ)]

/-- Intertwining of the physics Fourier transform `MeasureTheory.fourierPhys` along
`euclideanFinOneEquiv`. -/
theorem fourierPhys_comp_euclideanFinOneEquiv (g : EuclideanSpace ℝ (Fin 1) → ℂ) (t : ℝ) :
    MeasureTheory.fourierPhys (g ∘ euclideanFinOneEquiv) t =
      MeasureTheory.fourierPhys g (euclideanFinOneEquiv t) := by
  rw [MeasureTheory.fourierPhys_def, MeasureTheory.fourierPhys_def,
    integral_euclideanFinOne_eq_integral_real]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [LinearIsometryEquiv.inner_map_map]

/-- Intertwining of the negative-order Riesz potential multiplier `MeasureTheory.rieszNegOrder`
along `euclideanFinOneEquiv`. -/
theorem rieszNegOrder_euclideanFinOneEquiv (α : ℝ) (g : EuclideanSpace ℝ (Fin 1) → ℂ) (u : ℝ) :
    MeasureTheory.rieszNegOrder α g (euclideanFinOneEquiv u) =
      MeasureTheory.rieszNegOrder α (g ∘ euclideanFinOneEquiv) u := by
  rw [MeasureTheory.rieszNegOrder_eq_fourierPhys_integral,
    MeasureTheory.rieszNegOrder_eq_fourierPhys_integral, finrank_euclideanSpace_fin,
    Module.finrank_self, integral_euclideanFinOne_eq_integral_real]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map,
    fourierPhys_comp_euclideanFinOneEquiv]

end EuclideanFinOne

/-! ### Section 2: 1D Hilbert Transform and `∂_u H_u = ℐ^{-1}` (`d = 2`) -/

section HilbertFirst

/-- Real principal-value Hilbert transform of `g : ℝ × ℝ → ℝ` with respect to the first variable:
`hilbertFirstReal g u θ = (Complex.hilbertTransformPV (v ↦ g(v, θ)) u).re`. -/
noncomputable def hilbertFirstReal (g : ℝ × ℝ → ℝ) (u θ : ℝ) : ℝ :=
  (Complex.hilbertTransformPV (fun v ↦ (g (v, θ) : ℂ)) u).re

/-- Definitional unfolding of `hilbertFirstReal`. -/
theorem hilbertFirstReal_def (g : ℝ × ℝ → ℝ) (u θ : ℝ) :
    hilbertFirstReal g u θ = (Complex.hilbertTransformPV (fun v ↦ (g (v, θ) : ℂ)) u).re := by
  unfold hilbertFirstReal
  rfl

/-- The first-argument real Hilbert transform of the zero function vanishes. -/
@[simp]
theorem hilbertFirstReal_zero (u θ : ℝ) :
    hilbertFirstReal (0 : ℝ × ℝ → ℝ) u θ = 0 := by
  rw [hilbertFirstReal_def]
  change (Complex.hilbertTransformPV 0 u).re = 0
  simp

/-- Physics-Fourier multiplier formula `(ℱ ∂_u u)(k) = i k (ℱ u)(k)` for smooth compactly supported
functions `u : ℝ → ℂ`. -/
theorem fourierPhys_deriv {u : ℝ → ℂ} (hsupp : HasCompactSupport u) (hu : ContDiff ℝ ∞ u)
    (k : ℝ) :
    MeasureTheory.fourierPhys (deriv u) k =
      Complex.I * (k : ℂ) * MeasureTheory.fourierPhys u k := by
  have hf : Integrable u := hu.continuous.integrable_of_hasCompactSupport hsupp
  have h'f : Differentiable ℝ u := hu.differentiable (by simp)
  have hf' : Integrable (deriv u) :=
    (hu.continuous_deriv (by simp)).integrable_of_hasCompactSupport hsupp.deriv
  rw [MeasureTheory.fourierPhys_eq_fourier, MeasureTheory.fourierPhys_eq_fourier,
    Real.fourier_deriv hf h'f hf']
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  congr 1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Convergent angular-frequency Fourier-multiplier integral representation of
`Complex.hilbertTransformPV` on `C_c^∞(ℝ, ℂ)`, expressing `(H u)(s)` via the multiplier
`-i Real.sign(k) (ℱ u)(k)`. -/
theorem hilbertTransformPV_eq_fourierPhys_integral {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ ∞ u) (s : ℝ) :
    Complex.hilbertTransformPV u s =
      ((2 * π)⁻¹ : ℂ) *
        ∫ k : ℝ, Complex.exp (Complex.I * ((s * k : ℝ) : ℂ)) *
          (-Complex.I * (Real.sign k : ℂ)) * MeasureTheory.fourierPhys u k := by
  rw [MeasureTheory.hilbertTransformPV_eq_fourierInv hsupp hu s, Real.fourierInv_eq']
  have hfn : (fun ξ : ℝ ↦ Complex.exp (↑(2 * π * ⟪ξ, s⟫) * Complex.I) •
        ((-Complex.I * (Real.sign ξ : ℂ)) • 𝓕 u ξ)) =
      fun ξ : ℝ ↦
        (fun k : ℝ ↦ Complex.exp (Complex.I * ((s * k : ℝ) : ℂ)) *
          (-Complex.I * (Real.sign k : ℂ)) *
            MeasureTheory.fourierPhys u k) ((2 * π) • ξ) := by
    ext ξ
    have hsign : Real.sign ((2 * π) • ξ) = Real.sign ξ := by
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
      · rw [smul_eq_mul, Real.sign_of_neg (mul_neg_of_pos_of_neg h2pi hlt),
          Real.sign_of_neg hlt]
      · simp
      · rw [smul_eq_mul, Real.sign_of_pos (mul_pos h2pi hgt),
          Real.sign_of_pos hgt]
    dsimp only
    rw [hsign, MeasureTheory.fourier_eq_fourierPhys]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    have hexp : (↑(2 * π * (s * ξ)) * Complex.I : ℂ) =
        Complex.I * ((s * (2 * π * ξ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexp]
    ring
  rw [hfn, Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun k : ℝ ↦ Complex.exp (Complex.I * ((s * k : ℝ) : ℂ)) *
      (-Complex.I * (Real.sign k : ℂ)) * MeasureTheory.fourierPhys u k)
    (2 * π) (hR := by positivity), Module.finrank_self, pow_one, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- For a real function `g : ℝ × ℝ → ℝ` whose spatial slice `v ↦ g (v, θ)` is smooth and compactly
supported, `Complex.hilbertTransformPV` of the slice is purely real and equals
`(hilbertFirstReal g u θ : ℂ)`. -/
theorem ofReal_hilbertFirstReal {g : ℝ × ℝ → ℝ} {θ : ℝ}
    (hsupp : HasCompactSupport (fun v ↦ g (v, θ)))
    (hg : ContDiff ℝ ∞ (fun v ↦ g (v, θ))) (u : ℝ) :
    (hilbertFirstReal g u θ : ℂ) = Complex.hilbertTransformPV (fun v ↦ (g (v, θ) : ℂ)) u := by
  rw [hilbertFirstReal_def]
  exact Complex.ext rfl
    (Complex.hilbertTransformPV_real_im_eq_zero hsupp (hg.of_le (by simp)) u).symm

/-- Differentiability in the spatial argument of `hilbertFirstReal` for smooth compactly supported
slices, with derivative `(MeasureTheory.rieszNegOrder 1 (v ↦ g(v, θ)) u).re`. -/
theorem hasDerivAt_hilbertFirstReal {g : ℝ × ℝ → ℝ} {θ : ℝ}
    (hsupp : HasCompactSupport (fun v ↦ g (v, θ)))
    (hg : ContDiff ℝ ∞ (fun v ↦ g (v, θ))) (u : ℝ) :
    HasDerivAt (fun w ↦ hilbertFirstReal g w θ)
      (MeasureTheory.rieszNegOrder 1 (fun v ↦ (g (v, θ) : ℂ)) u).re u := by
  have hre : (fun w ↦ hilbertFirstReal g w θ) =
      Complex.reCLM ∘ Complex.hilbertTransformPV (fun v ↦ (g (v, θ) : ℂ)) :=
    funext fun w ↦ hilbertFirstReal_def g w θ
  rw [hre]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
    (MeasureTheory.hasDerivAt_hilbertTransformPV (hsupp.comp_left Complex.ofReal_zero)
      (Complex.ofRealCLM.contDiff.comp hg) u)

/-- First-argument derivative of `hilbertFirstReal` equals the real part of
`MeasureTheory.rieszNegOrder 1` on smooth compactly supported slices. -/
theorem deriv_hilbertFirstReal_eq_rieszNegOrder_one_re {g : ℝ × ℝ → ℝ} {θ : ℝ}
    (hsupp : HasCompactSupport (fun v ↦ g (v, θ)))
    (hg : ContDiff ℝ ∞ (fun v ↦ g (v, θ))) (u : ℝ) :
    deriv (fun w ↦ hilbertFirstReal g w θ) u =
      (MeasureTheory.rieszNegOrder 1 (fun v ↦ (g (v, θ) : ℂ)) u).re :=
  (hasDerivAt_hilbertFirstReal hsupp hg u).deriv

/-- Complex-valued form of `∂_u H_u = ℐ^{-1}` on smooth compactly supported real slices. -/
theorem ofReal_deriv_hilbertFirstReal_eq_rieszNegOrder_one {g : ℝ × ℝ → ℝ} {θ : ℝ}
    (hsupp : HasCompactSupport (fun v ↦ g (v, θ)))
    (hg : ContDiff ℝ ∞ (fun v ↦ g (v, θ))) (u : ℝ) :
    ((deriv (fun w ↦ hilbertFirstReal g w θ) u : ℝ) : ℂ) =
      MeasureTheory.rieszNegOrder 1 (fun v ↦ (g (v, θ) : ℂ)) u := by
  rw [deriv_hilbertFirstReal_eq_rieszNegOrder_one_re hsupp hg u]
  exact Complex.ext rfl (MeasureTheory.rieszNegOrder_one_real_im_eq_zero hsupp hg u).symm

/-- For `d = 2` and `θ ∈ (0, π / 2)`, `w ↦ hilbertFirstReal (conicalRadon 2 p f ∘ e) w θ` has
spatial derivative `(rieszFirst 2 (conicalRadon 2 p f) (euclideanFinOneEquiv u) θ).re`. -/
theorem hasDerivAt_hilbertFirstReal_conicalRadon (p : ℝ) (f : 𝓓(upperHalfSpace 2, ℝ))
    (u : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    HasDerivAt
      (fun w ↦ hilbertFirstReal (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w θ)
      (rieszFirst 2 (fun q ↦ (conicalRadon 2 p f q.1 q.2 : ℂ)) (euclideanFinOneEquiv u) θ).re
      u := by
  have hsupp : HasCompactSupport
      (fun v : ℝ ↦ conicalRadon 2 p f (euclideanFinOneEquiv v) θ) :=
    (hasCompactSupport_conicalRadon_left p f hθ).comp_homeomorph
      euclideanFinOneEquiv.toHomeomorph
  have hg : ContDiff ℝ ∞ (fun v : ℝ ↦ conicalRadon 2 p f (euclideanFinOneEquiv v) θ) :=
    (contDiff_conicalRadon_left 2 p f hθ).comp euclideanFinOneEquiv.contDiff
  have hd := hasDerivAt_hilbertFirstReal
    (g := fun q : ℝ × ℝ ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) hsupp hg u
  have heq : MeasureTheory.rieszNegOrder 1
        (fun v : ℝ ↦ (conicalRadon 2 p f (euclideanFinOneEquiv v) θ : ℂ)) u =
      rieszFirst 2 (fun q ↦ (conicalRadon 2 p f q.1 q.2 : ℂ)) (euclideanFinOneEquiv u) θ := by
    rw [rieszFirst_def, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num,
      rieszNegOrder_euclideanFinOneEquiv]
    rfl
  rwa [heq] at hd

/-- Corollary 1.2 proof (`cone.tex:358-362`): planar (`d = 2`) filtration identity
`∂_u H_u ℛ^{(p)} f = ℐ^{-1} ℛ^{(p)} f` in `ℂ`-valued form for `θ ∈ (0, π / 2)`. -/
theorem deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst (p : ℝ)
    (f : 𝓓(upperHalfSpace 2, ℝ)) (u : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    ((deriv (fun w ↦ hilbertFirstReal
        (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w θ) u : ℝ) : ℂ) =
      rieszFirst 2 (fun q ↦ (conicalRadon 2 p f q.1 q.2 : ℂ)) (euclideanFinOneEquiv u) θ := by
  have hsupp : HasCompactSupport
      (fun v : ℝ ↦ conicalRadon 2 p f (euclideanFinOneEquiv v) θ) :=
    (hasCompactSupport_conicalRadon_left p f hθ).comp_homeomorph
      euclideanFinOneEquiv.toHomeomorph
  have hg : ContDiff ℝ ∞ (fun v : ℝ ↦ conicalRadon 2 p f (euclideanFinOneEquiv v) θ) :=
    (contDiff_conicalRadon_left 2 p f hθ).comp euclideanFinOneEquiv.contDiff
  rw [ofReal_deriv_hilbertFirstReal_eq_rieszNegOrder_one
      (g := fun q : ℝ × ℝ ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) hsupp hg u,
    rieszFirst_def, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num,
    rieszNegOrder_euclideanFinOneEquiv]
  rfl

/-- Corollary 1.2 proof (`cone.tex:358-362`): planar (`d = 2`) filtration identity
`∂_u H_u ℛ^{(p)} f = Re (ℐ^{-1} ℛ^{(p)} f)` in `ℝ`-valued form for `θ ∈ (0, π / 2)`. -/
theorem deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst_re (p : ℝ)
    (f : 𝓓(upperHalfSpace 2, ℝ)) (u : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    deriv (fun w ↦ hilbertFirstReal
        (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w θ) u =
      (rieszFirst 2 (fun q ↦ (conicalRadon 2 p f q.1 q.2 : ℂ)) (euclideanFinOneEquiv u) θ).re :=
  (hasDerivAt_hilbertFirstReal_conicalRadon p f u hθ).deriv

end HilbertFirst

/-! ### Section 3: Iterated Laplacians and Odd-Dimensional Riesz Potentials -/

section OddDimensionLaplacian

private lemma contDiff_iterate_laplacian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : E → ℝ} (hh : ContDiff ℝ ∞ h) (m : ℕ) :
    ContDiff ℝ ∞ ((Δ^[m]) h) := by
  induction m with
  | zero => exact hh
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.laplacian (by simp)

/-- Real-to-complex compatibility of the `m`-fold iterated Laplacian `Δ^[m]` on smooth real-valued
functions `h : EuclideanSpace ℝ (Fin n) → ℝ`. -/
theorem iterate_laplacian_ofReal {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiff ℝ ∞ h) (m : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    ((Δ^[m]) (fun v ↦ (h v : ℂ))) u = (((Δ^[m]) h u : ℝ) : ℂ) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfn : (Δ^[m]) (fun v : EuclideanSpace ℝ (Fin n) ↦ (h v : ℂ)) =
        Complex.ofRealCLM ∘ (Δ^[m]) h :=
      funext ih
    have hm_smooth : ContDiffAt ℝ 2 ((Δ^[m]) h) u :=
      ((contDiff_iterate_laplacian hh m).of_le (by simp)).contDiffAt
    rw [hfn, hm_smooth.laplacian_CLM_comp_left]
    rfl

/-- Real-to-complex compatibility of the single Laplacian `Δ` on smooth real-valued functions
`h : EuclideanSpace ℝ (Fin n) → ℝ`. -/
theorem laplacian_ofReal {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiff ℝ ∞ h) (u : EuclideanSpace ℝ (Fin n)) :
    Δ (fun v ↦ (h v : ℂ)) u = ((Δ h u : ℝ) : ℂ) := by
  simpa using iterate_laplacian_ofReal hh 1 u

/-- For any odd dimension `d = 2 * m + 1` and any real-valued function `g` whose spatial slice
`v ↦ g (v, θ)` is smooth and compactly supported, `rieszFirst (2 * m + 1)` equals
`(-1) ^ m * Δ_u ^ m`. -/
theorem rieszFirst_odd_eq_iterate_laplacian (m : ℕ)
    {g : EuclideanSpace ℝ (Fin (2 * m + 1 - 1)) × ℝ → ℝ} {θ : ℝ}
    (hsupp : HasCompactSupport (fun v ↦ g (v, θ)))
    (hg : ContDiff ℝ ∞ (fun v ↦ g (v, θ)))
    (u : EuclideanSpace ℝ (Fin (2 * m + 1 - 1))) :
    rieszFirst (2 * m + 1) (fun q ↦ (g q : ℂ)) u θ =
      (((-1 : ℝ) ^ m * ((Δ^[m]) (fun v ↦ g (v, θ)) u) : ℝ) : ℂ) := by
  rw [rieszFirst_def,
    show ((2 * m + 1 : ℕ) : ℝ) - 1 = ((2 * m : ℕ) : ℝ) by push_cast; ring,
    MeasureTheory.rieszNegOrder_two_mul_eq_iterate_laplacian_of_hasCompactSupport
      (g := fun v ↦ (g (v, θ) : ℂ))
      (hsupp.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hg) m u,
    iterate_laplacian_ofReal hg m u]
  push_cast
  rfl

/-- Odd-dimensional local filtration identity (`cone.tex:370-372`) for the conical Radon
transform (`d = 2 * m + 1`): `ℐ^{(1 - (2m + 1))} ℛ^{(p)} f (u, θ) =
  (-1) ^ m * (Δ_u ^ m ℛ^{(p)} f (·, θ))(u)` for `θ ∈ (0, π / 2)`. -/
theorem rieszFirst_conicalRadon_odd_eq_iterate_laplacian (m : ℕ) (p : ℝ)
    (f : 𝓓(upperHalfSpace (2 * m + 1), ℝ)) (u : EuclideanSpace ℝ (Fin (2 * m + 1 - 1)))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    rieszFirst (2 * m + 1) (fun q ↦ (conicalRadon (2 * m + 1) p f q.1 q.2 : ℂ)) u θ =
      (((-1 : ℝ) ^ m *
        ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v θ) u) : ℝ) : ℂ) :=
  rieszFirst_odd_eq_iterate_laplacian m
    (hasCompactSupport_conicalRadon_left p f hθ)
    (contDiff_conicalRadon_left (2 * m + 1) p f hθ) u

/-- Real-part form of `rieszFirst_conicalRadon_odd_eq_iterate_laplacian` for odd dimensions
`d = 2 * m + 1` (`cone.tex:370-372`). -/
theorem rieszFirst_conicalRadon_odd_re_eq_iterate_laplacian (m : ℕ) (p : ℝ)
    (f : 𝓓(upperHalfSpace (2 * m + 1), ℝ)) (u : EuclideanSpace ℝ (Fin (2 * m + 1 - 1)))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    (rieszFirst (2 * m + 1) (fun q ↦ (conicalRadon (2 * m + 1) p f q.1 q.2 : ℂ)) u θ).re =
      (-1 : ℝ) ^ m * ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v θ) u) := by
  have h := congrArg Complex.re (rieszFirst_conicalRadon_odd_eq_iterate_laplacian m p f u hθ)
  rwa [Complex.ofReal_re] at h

/-- Corollary 1.2(b) proof (`cone.tex:363`): three-dimensional (`d = 3`) local filtration
identity `ℐ^{-2} ℛ^{(p)} f = -Δ_u ℛ^{(p)} f` in `ℂ`-valued form for `θ ∈ (0, π / 2)`. -/
theorem rieszFirst_conicalRadon_three_eq_neg_laplacian (p : ℝ)
    (f : 𝓓(upperHalfSpace 3, ℝ)) (u : EuclideanSpace ℝ (Fin (3 - 1)))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    rieszFirst 3 (fun q ↦ (conicalRadon 3 p f q.1 q.2 : ℂ)) u θ =
      ((-(Δ (fun v ↦ conicalRadon 3 p f v θ) u) : ℝ) : ℂ) := by
  have h := rieszFirst_conicalRadon_odd_eq_iterate_laplacian 1 p f u hθ
  simpa using h

/-- Corollary 1.2(b) proof (`cone.tex:363`): three-dimensional (`d = 3`) local filtration
identity `Re (ℐ^{-2} ℛ^{(p)} f) = -Δ_u ℛ^{(p)} f` in `ℝ`-valued form for `θ ∈ (0, π / 2)`. -/
theorem rieszFirst_conicalRadon_three_re_eq_neg_laplacian (p : ℝ)
    (f : 𝓓(upperHalfSpace 3, ℝ)) (u : EuclideanSpace ℝ (Fin (3 - 1)))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    (rieszFirst 3 (fun q ↦ (conicalRadon 3 p f q.1 q.2 : ℂ)) u θ).re =
      -(Δ (fun v ↦ conicalRadon 3 p f v θ) u) := by
  have h := congrArg Complex.re (rieszFirst_conicalRadon_three_eq_neg_laplacian p f u hθ)
  rwa [Complex.ofReal_re] at h

end OddDimensionLaplacian

/-! ### Section 4: Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

private lemma exists_rieszFirst_conicalRadon_ne_zero {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    ∃ f : 𝓓(upperHalfSpace d, ℝ), ∃ u : EuclideanSpace ℝ (Fin (d - 1)),
      rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) u (π / 4) ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have hne : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := inferInstance
  obtain ⟨f, hf_pos⟩ := exists_conicalRadon_pos hd p
  refine ⟨f, ?_⟩
  by_contra hall
  push Not at hall
  have hθ : π / 4 ∈ Ioo (0 : ℝ) (π / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let g : E → ℂ := fun v ↦ (conicalRadon d p f v (π / 4) : ℂ)
  have hg_supp : HasCompactSupport g :=
    (hasCompactSupport_conicalRadon_left p f hθ).comp_left Complex.ofReal_zero
  have hg_smooth : ContDiff ℝ ∞ g :=
    Complex.ofRealCLM.contDiff.comp (contDiff_conicalRadon_left d p f hθ)
  let U : 𝓢(E, ℂ) := hg_supp.toSchwartzMap hg_smooth
  have hcoe : (U : E → ℂ) = g := funext (hg_supp.toSchwartzMap_toFun hg_smooth)
  have hg_int : Integrable g volume := hcoe ▸ U.integrable
  let mFun : E → ℂ := fun ξ ↦ ((‖(2 * π) • ξ‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) • 𝓕 g ξ
  have hFg_cont : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg_int
  have hα : 0 ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hm_cont : Continuous mFun := by
    have hpow_c : Continuous fun ξ : E ↦ ((‖(2 * π) • ξ‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((continuous_norm.comp (continuous_id.const_smul (2 * π))).rpow_const fun _ ↦ Or.inr hα)
    exact hpow_c.mul hFg_cont
  have hm_int : Integrable mFun volume := by
    have hnorm := integrable_norm_rpow_mul_fourierFirst_conicalRadon hd p f hθ hα
    have hscale : Integrable (fun ξ : E ↦
        ‖(2 * π) • ξ‖ ^ ((d : ℝ) - 1) *
          ‖fourierFirst (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) ((2 * π) • ξ) (π / 4)‖)
        volume :=
      hnorm.comp_smul (by positivity : (2 * π : ℝ) ≠ 0)
    refine (integrable_norm_iff hm_cont.aestronglyMeasurable).mp ?_
    refine hscale.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [mFun]
    rw [smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      fourierFirst_def, ← MeasureTheory.fourier_eq_fourierPhys]
  have hinv_zero : 𝓕⁻ mFun = 0 := by
    ext u
    have hu := hall u
    rwa [rieszFirst_def, MeasureTheory.rieszNegOrder_def] at hu
  have hm_zero : mFun = 0 := by
    have hFm_zero : 𝓕 mFun = 0 := by
      ext ξ
      have h := congrFun hinv_zero (-ξ)
      rwa [Real.fourierInv_eq_fourier_neg, neg_neg] at h
    exact hm_cont.eq_zero_of_fourier_eq_zero hm_int hFm_zero
  have hFg_zero_compl : ∀ ξ ∈ ({0} : Set E)ᶜ, 𝓕 g ξ = 0 := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by simpa using hξ
    have hpow_ne : ((‖(2 * π) • ξ‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero (by positivity) hξ0)) _).ne'
    have hmξ : mFun ξ = 0 := congrFun hm_zero ξ
    dsimp only [mFun] at hmξ
    rw [smul_eq_mul] at hmξ
    exact (mul_eq_zero.mp hmξ).resolve_left hpow_ne
  have hd_compl : Dense (({0} : Set E)ᶜ) := dense_compl_singleton 0
  have hFg_zero : 𝓕 g = 0 := by
    have heq_on : EqOn (𝓕 g) 0 (({0} : Set E)ᶜ) := hFg_zero_compl
    exact funext fun ξ ↦ congrFun (Continuous.ext_on hd_compl hFg_cont continuous_const heq_on) ξ
  have hg_zero : g = 0 := hg_smooth.continuous.eq_zero_of_fourier_eq_zero hg_int hFg_zero
  have hg0 : g 0 = 0 := congrFun hg_zero 0
  have hg0_pos : (g 0).re > 0 := by simpa [g] using hf_pos
  rw [hg0, Complex.zero_re] at hg0_pos
  exact lt_irrefl 0 hg0_pos

/-- Non-vacuity witness for `d = 2`: for every weight `p : ℝ`, there exist
`f : 𝓓(upperHalfSpace 2, ℝ)` and `u : ℝ` where the planar Hilbert-derivative filtration of
`conicalRadon 2 p f` at `θ = π / 4` is strictly nonzero. -/
theorem exists_deriv_hilbertFirstReal_conicalRadon_ne_zero (p : ℝ) :
    ∃ f : 𝓓(upperHalfSpace 2, ℝ), ∃ u : ℝ,
      deriv (fun w ↦ hilbertFirstReal
        (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w (π / 4)) u ≠ 0 := by
  obtain ⟨f, v, hv⟩ := exists_rieszFirst_conicalRadon_ne_zero (by norm_num : 2 ≤ 2) p
  have hθ : π / 4 ∈ Ioo (0 : ℝ) (π / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨f, euclideanFinOneEquiv.symm v, fun h0 ↦ hv ?_⟩
  have h1 := deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst p f (euclideanFinOneEquiv.symm v) hθ
  rw [LinearIsometryEquiv.apply_symm_apply] at h1
  rw [← h1, h0, Complex.ofReal_zero]

/-- Non-vacuity witness for odd dimensions `d = 2 * m + 1` (`1 ≤ m`): for every weight `p : ℝ`,
there exist `f : 𝓓(upperHalfSpace (2 * m + 1), ℝ)` and `u` where the `m`-fold Laplacian of
`conicalRadon (2 * m + 1) p f` at `θ = π / 4` is strictly nonzero. -/
theorem exists_iterate_laplacian_conicalRadon_odd_ne_zero {m : ℕ} (hm : 1 ≤ m) (p : ℝ) :
    ∃ f : 𝓓(upperHalfSpace (2 * m + 1), ℝ), ∃ u : EuclideanSpace ℝ (Fin (2 * m + 1 - 1)),
      ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v (π / 4)) u) ≠ 0 := by
  obtain ⟨f, u, hu⟩ :=
    exists_rieszFirst_conicalRadon_ne_zero (by omega : 2 ≤ 2 * m + 1) p
  have hθ : π / 4 ∈ Ioo (0 : ℝ) (π / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨f, u, fun h0 ↦ hu ?_⟩
  rw [rieszFirst_conicalRadon_odd_eq_iterate_laplacian m p f u hθ, h0, mul_zero,
    Complex.ofReal_zero]

/-- Non-vacuity witness for `d = 3`: for every weight `p : ℝ`, there exist
`f : 𝓓(upperHalfSpace 3, ℝ)` and `u : ℝ²` where `Δ_u (conicalRadon 3 p f · (π / 4)) u ≠ 0`. -/
theorem exists_laplacian_conicalRadon_three_ne_zero (p : ℝ) :
    ∃ f : 𝓓(upperHalfSpace 3, ℝ), ∃ u : EuclideanSpace ℝ (Fin (3 - 1)),
      Δ (fun v ↦ conicalRadon 3 p f v (π / 4)) u ≠ 0 := by
  simpa using exists_iterate_laplacian_conicalRadon_odd_ne_zero (le_rfl : 1 ≤ 1) p

end NonVacuity

end Papers.arxiv_1310_0239
