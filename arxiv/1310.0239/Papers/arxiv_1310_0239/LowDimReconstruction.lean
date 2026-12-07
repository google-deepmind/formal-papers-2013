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

public import Papers.arxiv_1310_0239.LowDimOperators
public import Papers.arxiv_1310_0239.Reconstruction

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Low-Dimensional and Odd-Dimensional Exact Reconstruction Formulas for the Conical Radon Transform

This module formalizes Corollary 1.2 (items (a) and (b)) and the odd-dimensional local filtered
back-projection formulas (`cone.tex:370-372`) of Haltmeier (`arXiv:1310.0239v1`):

1. **Two-dimensional reconstruction formulas (`d = 2`)**:
   Establishes the spherical (`θ ∈ (0, π / 2)`) and Cartesian (`u ∈ ℝ`) filtered back-projection
   formulas in terms of the spatial Hilbert-derivative operator `∂_u H_u`, both in canonical
   two-ray form (`x ± y tan θ`) and quantified over arbitrary unit vectors `n₀ ∈ S^0`, together with
   explicit Lebesgue integrability of each back-projection integrand.
2. **Counterexample to the printed second display of Corollary 1.2(a)**:
   In the printed second display of Corollary 1.2(a) (`cone.tex:313-320`), the first argument of
   `∂_u H_u ℛ^{(p)} f` is evaluated at the reconstruction coordinate `x` rather than the
   integration variable `u` (matching a typographical slip at `cone.tex:798`). We prove that for
   every weight `p ∈ ℝ`, the printed integrand is Lebesgue integrable on `ℝ` for every test
   function and `y > 0`, yet its integral scales as `y ^ p` times a `y`-independent factor and
   therefore fails to reconstruct smooth compactly supported test functions on `ℝ × (0, ∞)`.
3. **Odd-dimensional and three-dimensional local reconstruction formulas (`d = 2m + 1`, `d = 3`)**:
   Establishes local spherical and Cartesian filtered back-projection formulas using the iterated
   Laplacian `(-1) ^ m Δ_u ^ m` for every odd dimension `d = 2m + 1` (`m ≥ 1`), and specializes to
   `d = 3` (`-Δ_u` with prefactors `-y ^ p / (4 π^2)` and `-(4 π^2)⁻¹`), together with
   intended-domain non-vacuity witnesses for `d = 2` and `d = 3`.

## Main declarations

* `Papers.arxiv_1310_0239.integrableOn_conicalRadon_inversion_fbp_dim2`,
  `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp_dim2`,
  `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp_dim2_unit`: spherical filtered
  back-projection reconstruction for `d = 2`.
* `Papers.arxiv_1310_0239.integrable_conicalRadon_inversion_fbp2_dim2`,
  `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp2_dim2`: repaired Cartesian filtered
  back-projection reconstruction for `d = 2` evaluating `∂_u H_u ℛ^{(p)} f` at
  `(u, arctan(|u - x| / y))`.
* `Papers.arxiv_1310_0239.integrable_conicalRadon_fbp2_dim2_printed`,
  `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp2_dim2_printed_counterexample`: integrability
  and genuine-carrier counterexample to the printed second display of Corollary 1.2(a).
* `Papers.arxiv_1310_0239.integrableOn_conicalRadon_inversion_fbp_odd`,
  `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp_odd`,
  `Papers.arxiv_1310_0239.integrable_conicalRadon_inversion_fbp2_odd`,
  `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp2_odd`: local iterated-Laplacian
  reconstruction formulas for all odd dimensions `d = 2 * m + 1` (`1 ≤ m`).
* `Papers.arxiv_1310_0239.integrableOn_conicalRadon_inversion_fbp_dim3`,
  `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp_dim3`,
  `Papers.arxiv_1310_0239.integrable_conicalRadon_inversion_fbp2_dim3`,
  `Papers.arxiv_1310_0239.conicalRadon_inversion_fbp2_dim3`: local Laplacian reconstruction
  formulas for `d = 3`.
* `Papers.arxiv_1310_0239.exists_conicalRadon_inversion_dim2_pos`,
  `Papers.arxiv_1310_0239.exists_conicalRadon_inversion_dim3_pos`: intended-domain non-vacuity
  witnesses for `d = 2` and `d = 3`.

## Source correspondence

Source: Markus Haltmeier, `arXiv:1310.0239v1` (`cone.tex`).

* Corollary 1.2(a) (`thm:fbp-23d`, `it:fbp-2d`, `cone.tex:296-322`, `cone.tex:358-362`):
  `integrableOn_conicalRadon_inversion_fbp_dim2`, `conicalRadon_inversion_fbp_dim2`,
  `conicalRadon_inversion_fbp_dim2_unit`, `integrable_conicalRadon_inversion_fbp2_dim2`,
  `conicalRadon_inversion_fbp2_dim2`.
* Corollary 1.2(b) (`thm:fbp-23d`, `it:fbp-3d`, `cone.tex:324-354`, `cone.tex:363`):
  `integrableOn_conicalRadon_inversion_fbp_dim3`, `conicalRadon_inversion_fbp_dim3`,
  `integrable_conicalRadon_inversion_fbp2_dim3`, `conicalRadon_inversion_fbp2_dim3`.
* Odd-dimension locality (`cone.tex:370-372`):
  `integrableOn_conicalRadon_inversion_fbp_odd`, `conicalRadon_inversion_fbp_odd`,
  `integrable_conicalRadon_inversion_fbp2_odd`, `conicalRadon_inversion_fbp2_odd`.

## Formalization Notes

* In the second display of Corollary 1.2(a) (`cone.tex:313-320`, matching `cone.tex:798`),
  `(∂_u H_u ℛ^{(p)} f)(x, arctan(|u - x| / y))` prints `x` in place of
  the integration variable `u` in the first slot. Disproved for every `p ∈ ℝ` on smooth compactly
  supported test functions in `conicalRadon_inversion_fbp2_dim2_printed_counterexample` and
  formalized in repaired form in `conicalRadon_inversion_fbp2_dim2`; see `README.md`
  (`## Formalization Notes`).
-/

public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped ContDiff Distributions Laplacian Real RealInnerProductSpace

namespace Papers.arxiv_1310_0239

private lemma cos_pos_of_mem_Ioo_pi_div_two {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩

private lemma tan_pos_of_mem_Ioo_pi_div_two {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    0 < Real.tan θ := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_mem_Ioo ⟨hθ.1, lt_trans hθ.2 (half_lt_self Real.pi_pos)⟩)
    (cos_pos_of_mem_Ioo_pi_div_two hθ)

private lemma arctan_mem_Ioo_of_pos {t : ℝ} (ht : 0 < t) :
    Real.arctan t ∈ Ioo (0 : ℝ) (π / 2) :=
  ⟨Real.arctan_pos.mpr ht, Real.arctan_lt_pi_div_two t⟩

private lemma restrict_compl_singleton_real (x : ℝ) :
    (volume : Measure ℝ).restrict ({x}ᶜ : Set ℝ) = volume :=
  Measure.restrict_eq_self_of_ae_mem <| by
    rw [ae_iff]
    simp

private lemma eq_one_or_neg_one_coord (n₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (n₀ : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨ (n₀ : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
  have hnorm : |(n₀ : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
    have h := norm_eq_of_mem_sphere n₀
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
      abs_abs] at h
  exact (abs_eq zero_le_one).mp hnorm

/-! ### Section 1: Two-Dimensional Reconstruction Formulas (`d = 2`) -/

section DimTwoReconstruction

/-- Auxiliary Lebesgue integrability lemma on `(0, π / 2)` for the planar (`d = 2`) spherical
back-projection integrand in Corollary 1.2(a) (`cone.tex:296-312`) along the two cone rays
`x ± y tan θ`. -/
theorem integrableOn_conicalRadon_inversion_fbp_dim2 (p : ℝ) (f : 𝓓(upperHalfSpace 2, ℝ))
    (x y : ℝ) :
    IntegrableOn
      (fun θ : ℝ ↦
        ((deriv (fun w ↦ hilbertFirstReal
              (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w θ)
              (x + y * Real.tan θ) +
            deriv (fun w ↦ hilbertFirstReal
              (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w θ)
              (x - y * Real.tan θ)) /
          Real.cos θ ^ (1 + p)))
      (Ioo (0 : ℝ) (π / 2)) := by
  have hbase : IntegrableOn
      (Complex.reCLM ∘ fun θ : ℝ ↦
        (((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
          ∫ n : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
            rieszFirst 2 (fun q ↦ (conicalRadon 2 p f q.1 q.2 : ℂ))
              (euclideanFinOneEquiv x +
                (y * Real.tan θ) • (n : EuclideanSpace ℝ (Fin 1))) θ
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere)
      (Ioo (0 : ℝ) (π / 2)) :=
    Complex.reCLM.integrable_comp
      (integrableOn_conicalRadon_inversion_fbp (by norm_num : 2 ≤ 2) p f
        (euclideanFinOneEquiv x) y)
  refine hbase.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioo
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [integral_toSphere_fin_one_shift
      (fun v : EuclideanSpace ℝ (Fin 1) ↦
        rieszFirst 2 (fun q ↦ (conicalRadon 2 p f q.1 q.2 : ℂ)) v θ)
      x (y * Real.tan θ),
    Complex.re_ofReal_mul, Complex.add_re,
    ← deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst_re p f (x + y * Real.tan θ) hθ,
    ← deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst_re p f (x - y * Real.tan θ) hθ,
    div_eq_inv_mul]

/-- Corollary 1.2(a), first display (`thm:fbp-23d`, `it:fbp-2d`, `cone.tex:296-312`): planar
(`d = 2`) spherical filtered back-projection reconstruction formula. For every `p ∈ ℝ`,
`f : 𝓓(upperHalfSpace 2, ℝ)`, `x ∈ ℝ`, and `y > 0`, `f(x, y)` is recovered by integrating
`((∂_u H_u ℛ^{(p)} f)(x + y tan θ, θ) + (∂_u H_u ℛ^{(p)} f)(x - y tan θ, θ)) / cos(θ)^(1 + p)`
over `(0, π / 2)`. -/
theorem conicalRadon_inversion_fbp_dim2 (p : ℝ) (f : 𝓓(upperHalfSpace 2, ℝ)) (x : ℝ)
    {y : ℝ} (hy : 0 < y) :
    f (euclideanFinOneEquiv x, y) =
      (y ^ p / (2 * π)) *
        ∫ θ in Ioo (0 : ℝ) (π / 2),
          ((deriv (fun w ↦ hilbertFirstReal
                (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w θ)
                (x + y * Real.tan θ) +
              deriv (fun w ↦ hilbertFirstReal
                (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w θ)
                (x - y * Real.tan θ)) /
            Real.cos θ ^ (1 + p)) := by
  have h := conicalRadon_inversion_fbp_real (by norm_num : 2 ≤ 2) p f (euclideanFinOneEquiv x) hy
  have hpow : (2 * π : ℝ) ^ (2 - 1) = 2 * π := pow_one (2 * π)
  rw [hpow] at h
  refine h.trans ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  rw [integral_toSphere_fin_one_shift
      (fun v : EuclideanSpace ℝ (Fin 1) ↦
        (rieszFirst 2 (fun q ↦ (conicalRadon 2 p f q.1 q.2 : ℂ)) v θ).re)
      x (y * Real.tan θ),
    ← deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst_re p f (x + y * Real.tan θ) hθ,
    ← deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst_re p f (x - y * Real.tan θ) hθ,
    div_eq_inv_mul]

/-- Corollary 1.2(a), first display (`thm:fbp-23d`, `it:fbp-2d`, `cone.tex:296-312`), unit-vector
form: planar (`d = 2`) spherical filtered back-projection reconstruction formula parameterized by an
arbitrary unit vector `n₀ ∈ S^0 = {-1, 1}` at `x ± n₀ y tan θ`. -/
theorem conicalRadon_inversion_fbp_dim2_unit (p : ℝ) (f : 𝓓(upperHalfSpace 2, ℝ)) (x : ℝ)
    {y : ℝ} (hy : 0 < y) (n₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    f (euclideanFinOneEquiv x, y) =
      (y ^ p / (2 * π)) *
        ∫ θ in Ioo (0 : ℝ) (π / 2),
          ((deriv (fun w ↦ hilbertFirstReal
                (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w θ)
                (x + (n₀ : EuclideanSpace ℝ (Fin 1)) 0 * y * Real.tan θ) +
              deriv (fun w ↦ hilbertFirstReal
                (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w θ)
                (x - (n₀ : EuclideanSpace ℝ (Fin 1)) 0 * y * Real.tan θ)) /
            Real.cos θ ^ (1 + p)) := by
  rw [conicalRadon_inversion_fbp_dim2 p f x hy]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rcases eq_one_or_neg_one_coord n₀ with h1 | hm1
  · rw [h1, one_mul]
  · rw [hm1, show x + (-1) * y * Real.tan θ = x - y * Real.tan θ by ring,
      show x - (-1) * y * Real.tan θ = x + y * Real.tan θ by ring, add_comm]

/-- Auxiliary Lebesgue integrability lemma on `ℝ` for the planar (`d = 2`) Cartesian conical
back-projection integrand in Corollary 1.2(a) (`cone.tex:313-322`),
`u ↦ (|u - x|^2 + y^2)^((p - 1)/2) * (∂_u H_u ℛ^{(p)} f)(u, arctan(|u - x| / y))`. -/
theorem integrable_conicalRadon_inversion_fbp2_dim2 (p : ℝ) (f : 𝓓(upperHalfSpace 2, ℝ))
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable
      (fun u : ℝ ↦
        (|u - x| ^ 2 + y ^ 2) ^ ((p - 1) / 2) *
          deriv (fun w ↦ hilbertFirstReal
            (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w
            (Real.arctan (|u - x| / y))) u)
      volume := by
  have hbase_c := integrable_conicalRadon_inversion_fbp2_integrand (by norm_num : 2 ≤ 2) p f
    (euclideanFinOneEquiv x) hy
  have hbase_r : Integrable
      (fun u : ℝ ↦
        ((‖euclideanFinOneEquiv u - euclideanFinOneEquiv x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) /
            ‖euclideanFinOneEquiv u - euclideanFinOneEquiv x‖ ^ (2 - 2)) *
          (rieszFirst 2 (fun q ↦ (conicalRadon 2 p f q.1 q.2 : ℂ))
            (euclideanFinOneEquiv u)
            (Real.arctan (‖euclideanFinOneEquiv u - euclideanFinOneEquiv x‖ / y))).re)
      volume := by
    have hre := Complex.reCLM.integrable_comp
      ((integrable_comp_euclideanFinOneEquiv_iff _).mpr hbase_c)
    refine hre.congr (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    exact Complex.re_ofReal_mul _ _
  have hae : ({x}ᶜ : Set ℝ) ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    simp
  refine hbase_r.congr ?_
  filter_upwards [hae] with u hu
  have hux_pos : 0 < |u - x| := abs_pos.mpr (sub_ne_zero.mpr hu)
  have hθ : Real.arctan (|u - x| / y) ∈ Ioo (0 : ℝ) (π / 2) :=
    arctan_mem_Ioo_of_pos (div_pos hux_pos hy)
  rw [norm_euclideanFinOneEquiv_sub, Nat.sub_self, pow_zero, div_one,
    deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst_re p f u hθ]

/-- Corollary 1.2(a), second display (repaired, `thm:fbp-23d`, `it:fbp-2d`, `cone.tex:313-322`):
planar (`d = 2`) Cartesian filtered back-projection reconstruction formula. For every `p ∈ ℝ`,
`f : 𝓓(upperHalfSpace 2, ℝ)`, `x ∈ ℝ`, and `y > 0`,
`f(x, y) = (2π)⁻¹ ∫_ℝ (|u - x|^2 + y^2)^((p - 1)/2) *
  (∂_u H_u ℛ^{(p)} f)(u, arctan(|u - x| / y)) du` (evaluating the first slot at `u`). -/
theorem conicalRadon_inversion_fbp2_dim2 (p : ℝ) (f : 𝓓(upperHalfSpace 2, ℝ))
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    f (euclideanFinOneEquiv x, y) =
      (2 * π)⁻¹ *
        ∫ u : ℝ,
          (|u - x| ^ 2 + y ^ 2) ^ ((p - 1) / 2) *
            deriv (fun w ↦ hilbertFirstReal
              (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w
              (Real.arctan (|u - x| / y))) u := by
  have h := conicalRadon_inversion_fbp2_real (by norm_num : 2 ≤ 2) p f (euclideanFinOneEquiv x) hy
  have hpow : (2 * π : ℝ) ^ (2 - 1) = 2 * π := pow_one (2 * π)
  rw [hpow, integral_euclideanFinOne_eq_integral_real] at h
  refine h.trans ?_
  congr 1
  have hae : ({x}ᶜ : Set ℝ) ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    simp
  refine integral_congr_ae ?_
  filter_upwards [hae] with u hu
  have hux_pos : 0 < |u - x| := abs_pos.mpr (sub_ne_zero.mpr hu)
  have hθ : Real.arctan (|u - x| / y) ∈ Ioo (0 : ℝ) (π / 2) :=
    arctan_mem_Ioo_of_pos (div_pos hux_pos hy)
  rw [norm_euclideanFinOneEquiv_sub, Nat.sub_self, pow_zero, div_one,
    deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst_re p f u hθ]

end DimTwoReconstruction

/-! ### Section 2: Counterexample to the Printed Second Display of Corollary 1.2(a) -/

section DimTwoPrintedCounterexample

private lemma image_add_mul_tan_Ioo_pi_div_two (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (fun θ : ℝ ↦ x + y * Real.tan θ) '' Ioo (0 : ℝ) (π / 2) = Ioi x := by
  ext u
  simp only [mem_image, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    linarith [mul_pos hy (tan_pos_of_mem_Ioo_pi_div_two hθ)]
  · intro hux
    have hd : 0 < u - x := sub_pos.mpr hux
    refine ⟨Real.arctan ((u - x) / y),
      ⟨Real.arctan_pos.mpr (div_pos hd hy), Real.arctan_lt_pi_div_two _⟩, ?_⟩
    rw [Real.tan_arctan, mul_div_cancel₀ _ hy.ne', add_sub_cancel]

private lemma image_sub_mul_tan_Ioo_pi_div_two (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (fun θ : ℝ ↦ x - y * Real.tan θ) '' Ioo (0 : ℝ) (π / 2) = Iio x := by
  ext u
  simp only [mem_image, mem_Ioo, mem_Iio]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    linarith [mul_pos hy (tan_pos_of_mem_Ioo_pi_div_two hθ)]
  · intro hux
    have hd : 0 < x - u := sub_pos.mpr hux
    refine ⟨Real.arctan ((x - u) / y),
      ⟨Real.arctan_pos.mpr (div_pos hd hy), Real.arctan_lt_pi_div_two _⟩, ?_⟩
    rw [Real.tan_arctan, mul_div_cancel₀ _ hy.ne', sub_sub_cancel]

private lemma injOn_add_mul_tan_Ioo_pi_div_two (x : ℝ) {y : ℝ} (hy : 0 < y) :
    InjOn (fun θ : ℝ ↦ x + y * Real.tan θ) (Ioo (0 : ℝ) (π / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have htan : Real.tan θ₁ = Real.tan θ₂ := mul_left_cancel₀ hy.ne' (add_left_cancel heq)
  rw [← Real.arctan_tan (by linarith [Real.pi_pos, hθ₁.1]) hθ₁.2,
    ← Real.arctan_tan (by linarith [Real.pi_pos, hθ₂.1]) hθ₂.2, htan]

private lemma injOn_sub_mul_tan_Ioo_pi_div_two (x : ℝ) {y : ℝ} (hy : 0 < y) :
    InjOn (fun θ : ℝ ↦ x - y * Real.tan θ) (Ioo (0 : ℝ) (π / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hmul : y * Real.tan θ₁ = y * Real.tan θ₂ := by linarith
  have htan : Real.tan θ₁ = Real.tan θ₂ := mul_left_cancel₀ hy.ne' hmul
  rw [← Real.arctan_tan (by linarith [Real.pi_pos, hθ₁.1]) hθ₁.2,
    ← Real.arctan_tan (by linarith [Real.pi_pos, hθ₂.1]) hθ₂.2, htan]

private lemma tan_jac_weight_real {y : ℝ} (hy : 0 < y) (p : ℝ)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    (y / Real.cos θ ^ 2) * ((y * Real.tan θ) ^ 2 + y ^ 2) ^ ((p - 1) / 2) =
      y ^ p * (Real.cos θ ^ (1 + p))⁻¹ := by
  have hcos : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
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

/-- For every `p ∈ ℝ`, `f : 𝓓(upperHalfSpace 2, ℝ)`, `x ∈ ℝ`, and `y > 0`, the printed integrand
`u ↦ (|u - x|^2 + y^2)^((p - 1)/2) * (∂_u H_u ℛ^{(p)} f)(x, arctan(|u - x| / y))` (with first
argument fixed at `x`) is Lebesgue integrable on `ℝ`, and its integral equals `2 * y ^ p` times a
factor depending only on `(p, f, x)`. -/
theorem integrable_conicalRadon_fbp2_dim2_printed (p : ℝ) (f : 𝓓(upperHalfSpace 2, ℝ))
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable
      (fun u : ℝ ↦
        (|u - x| ^ 2 + y ^ 2) ^ ((p - 1) / 2) *
          deriv (fun w ↦ hilbertFirstReal
            (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w
            (Real.arctan (|u - x| / y))) x)
      volume ∧
    (∫ u : ℝ,
        (|u - x| ^ 2 + y ^ 2) ^ ((p - 1) / 2) *
          deriv (fun w ↦ hilbertFirstReal
            (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w
            (Real.arctan (|u - x| / y))) x) =
      2 * y ^ p *
        ∫ θ in Ioo (0 : ℝ) (π / 2),
          (Real.cos θ ^ (1 + p))⁻¹ *
            (rieszFirst 2 (fun q ↦ (conicalRadon 2 p f q.1 q.2 : ℂ))
              (euclideanFinOneEquiv x) θ).re := by
  let g : ℝ → ℝ := fun u ↦
    (|u - x| ^ 2 + y ^ 2) ^ ((p - 1) / 2) *
      deriv (fun w ↦ hilbertFirstReal
        (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w
        (Real.arctan (|u - x| / y))) x
  let h_θ : ℝ → ℝ := fun θ ↦
    (Real.cos θ ^ (1 + p))⁻¹ *
      (rieszFirst 2 (fun q ↦ (conicalRadon 2 p f q.1 q.2 : ℂ)) (euclideanFinOneEquiv x) θ).re
  have hh_int : IntegrableOn h_θ (Ioo (0 : ℝ) (π / 2)) := by
    have hc : IntegrableOn
        (Complex.reCLM ∘ fun θ : ℝ ↦
          (((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
            rieszFirst 2 (fun q ↦ (conicalRadon 2 p f q.1 q.2 : ℂ))
              (euclideanFinOneEquiv x) θ)
        (Ioo (0 : ℝ) (π / 2)) :=
      Complex.reCLM.integrable_comp
        (integrableOn_Ioo_rieszFirst_conicalRadon_fixed (by norm_num : 2 ≤ 2) p f
          (euclideanFinOneEquiv x))
    refine hc.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioo
    dsimp only [Function.comp_apply, Complex.reCLM_apply, h_θ]
    exact Complex.re_ofReal_mul _ _
  have hderiv_pos : ∀ θ ∈ Ioo (0 : ℝ) (π / 2),
      HasDerivWithinAt (fun t : ℝ ↦ x + y * Real.tan t) (y / Real.cos θ ^ 2)
        (Ioo (0 : ℝ) (π / 2)) θ := fun θ hθ ↦ by
    have hd :=
      ((Real.hasDerivAt_tan (cos_pos_of_mem_Ioo_pi_div_two hθ).ne').const_mul y).const_add x
    simpa [div_eq_mul_inv] using hd.hasDerivWithinAt
  have hderiv_neg : ∀ θ ∈ Ioo (0 : ℝ) (π / 2),
      HasDerivWithinAt (fun t : ℝ ↦ x - y * Real.tan t) (-(y / Real.cos θ ^ 2))
        (Ioo (0 : ℝ) (π / 2)) θ := fun θ hθ ↦ by
    have hd :=
      ((Real.hasDerivAt_tan (cos_pos_of_mem_Ioo_pi_div_two hθ).ne').const_mul y).const_sub x
    simpa [div_eq_mul_inv] using hd.hasDerivWithinAt
  have hcongr_pos : EqOn
      (fun θ : ℝ ↦ |y / Real.cos θ ^ 2| • g (x + y * Real.tan θ))
      (fun θ : ℝ ↦ y ^ p * h_θ θ)
      (Ioo (0 : ℝ) (π / 2)) := fun θ hθ ↦ by
    have hr_pos : 0 < y * Real.tan θ := mul_pos hy (tan_pos_of_mem_Ioo_pi_div_two hθ)
    have hjac_pos : 0 < y / Real.cos θ ^ 2 :=
      div_pos hy (pow_pos (cos_pos_of_mem_Ioo_pi_div_two hθ) 2)
    have harctan : Real.arctan (|x + y * Real.tan θ - x| / y) = θ := by
      rw [add_sub_cancel_left, abs_of_pos hr_pos, mul_div_cancel_left₀ _ hy.ne',
        Real.arctan_tan (by linarith [Real.pi_pos, hθ.1]) hθ.2]
    dsimp only [g, h_θ, smul_eq_mul]
    rw [abs_of_pos hjac_pos, harctan, add_sub_cancel_left, abs_of_pos hr_pos,
      deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst_re p f x hθ, ← mul_assoc,
      tan_jac_weight_real hy p hθ, mul_assoc]
  have hcongr_neg : EqOn
      (fun θ : ℝ ↦ |-(y / Real.cos θ ^ 2)| • g (x - y * Real.tan θ))
      (fun θ : ℝ ↦ y ^ p * h_θ θ)
      (Ioo (0 : ℝ) (π / 2)) := fun θ hθ ↦ by
    have hr_pos : 0 < y * Real.tan θ := mul_pos hy (tan_pos_of_mem_Ioo_pi_div_two hθ)
    have hjac_pos : 0 < y / Real.cos θ ^ 2 :=
      div_pos hy (pow_pos (cos_pos_of_mem_Ioo_pi_div_two hθ) 2)
    have habs_sub : |x - y * Real.tan θ - x| = y * Real.tan θ := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr_pos]
    have harctan : Real.arctan (|x - y * Real.tan θ - x| / y) = θ := by
      rw [habs_sub, mul_div_cancel_left₀ _ hy.ne',
        Real.arctan_tan (by linarith [Real.pi_pos, hθ.1]) hθ.2]
    dsimp only [g, h_θ, smul_eq_mul]
    rw [abs_neg, abs_of_pos hjac_pos, harctan, habs_sub,
      deriv_hilbertFirstReal_conicalRadon_eq_rieszFirst_re p f x hθ, ← mul_assoc,
      tan_jac_weight_real hy p hθ, mul_assoc]
  have hint_pulled : IntegrableOn (fun θ : ℝ ↦ y ^ p * h_θ θ) (Ioo (0 : ℝ) (π / 2)) :=
    hh_int.const_mul (y ^ p)
  have hint_Ioi : IntegrableOn g (Ioi x) := by
    rw [← image_add_mul_tan_Ioo_pi_div_two x hy,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv_pos
        (injOn_add_mul_tan_Ioo_pi_div_two x hy) g]
    exact hint_pulled.congr_fun hcongr_pos.symm measurableSet_Ioo
  have hint_Iio : IntegrableOn g (Iio x) := by
    rw [← image_sub_mul_tan_Ioo_pi_div_two x hy,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv_neg
        (injOn_sub_mul_tan_Ioo_pi_div_two x hy) g]
    exact hint_pulled.congr_fun hcongr_neg.symm measurableSet_Ioo
  have hunion_eq : Iio x ∪ Ioi x = ({x}ᶜ : Set ℝ) := by
    ext u
    simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  have hdisj : Disjoint (Iio x) (Ioi x) :=
    Set.disjoint_left.mpr fun _ hu1 hu2 ↦ lt_asymm hu1 hu2
  have hint_compl : IntegrableOn g ({x}ᶜ : Set ℝ) := by
    rw [← hunion_eq]
    exact hint_Iio.union hint_Ioi
  have hg_int : Integrable g volume := by
    unfold IntegrableOn at hint_compl
    rwa [restrict_compl_singleton_real x] at hint_compl
  refine ⟨hg_int, ?_⟩
  change (∫ u : ℝ, g u) = 2 * y ^ p * ∫ θ in Ioo (0 : ℝ) (π / 2), h_θ θ
  conv_lhs => rw [← restrict_compl_singleton_real x, ← hunion_eq]
  rw [setIntegral_union hdisj measurableSet_Ioi hint_Iio hint_Ioi,
    ← image_sub_mul_tan_Ioo_pi_div_two x hy,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv_neg
      (injOn_sub_mul_tan_Ioo_pi_div_two x hy) g,
    setIntegral_congr_fun measurableSet_Ioo hcongr_neg,
    ← image_add_mul_tan_Ioo_pi_div_two x hy,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv_pos
      (injOn_add_mul_tan_Ioo_pi_div_two x hy) g,
    setIntegral_congr_fun measurableSet_Ioo hcongr_pos,
    integral_const_mul]
  ring

private noncomputable def lowDimBumpX (d : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin (d - 1))) :=
  ⟨3, 4, by norm_num, by norm_num⟩

private noncomputable def lowDimBumpY : ContDiffBump (2 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def lowDimBumpTestFun (d : ℕ) : 𝓓(upperHalfSpace d, ℝ) where
  toFun q := lowDimBumpX d q.1 * lowDimBumpY q.2
  contDiff' :=
    ((lowDimBumpX d).contDiff.comp contDiff_fst).mul (lowDimBumpY.contDiff.comp contDiff_snd)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 4).prod
        (isCompact_closedBall (2 : ℝ) 1)) ?_
    rintro ⟨x, y⟩ hxy
    have hbx : lowDimBumpX d x ≠ 0 := left_ne_zero_of_mul hxy
    have hby : lowDimBumpY y ≠ 0 := right_ne_zero_of_mul hxy
    rw [← Function.mem_support, (lowDimBumpX d).support_eq] at hbx
    rw [← Function.mem_support, lowDimBumpY.support_eq] at hby
    exact ⟨ball_subset_closedBall hbx, ball_subset_closedBall hby⟩
  tsupport_subset' := by
    have hsub : Function.support (fun q : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦
        lowDimBumpX d q.1 * lowDimBumpY q.2) ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 4 ×ˢ closedBall (2 : ℝ) 1 := by
      rintro ⟨x, y⟩ hxy
      have hbx : lowDimBumpX d x ≠ 0 := left_ne_zero_of_mul hxy
      have hby : lowDimBumpY y ≠ 0 := right_ne_zero_of_mul hxy
      rw [← Function.mem_support, (lowDimBumpX d).support_eq] at hbx
      rw [← Function.mem_support, lowDimBumpY.support_eq] at hby
      exact ⟨ball_subset_closedBall hbx, ball_subset_closedBall hby⟩
    refine (closure_minimal hsub (isClosed_closedBall.prod isClosed_closedBall)).trans ?_
    rintro ⟨_, y⟩ ⟨_, hy⟩
    rw [mem_closedBall, Real.dist_eq, abs_le] at hy
    change 0 < y
    linarith

private lemma lowDimBumpTestFun_zero_two (d : ℕ) : lowDimBumpTestFun d (0, 2) = 1 := by
  have hx_mem : (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (lowDimBumpX d).rIn :=
    mem_closedBall_self (lowDimBumpX d).rIn_pos.le
  have hy_mem : (2 : ℝ) ∈ closedBall (2 : ℝ) lowDimBumpY.rIn :=
    mem_closedBall_self lowDimBumpY.rIn_pos.le
  change lowDimBumpX d 0 * lowDimBumpY 2 = 1
  rw [(lowDimBumpX d).one_of_mem_closedBall hx_mem, lowDimBumpY.one_of_mem_closedBall hy_mem,
    mul_one]

private lemma lowDimBumpTestFun_zero_four (d : ℕ) : lowDimBumpTestFun d (0, 4) = 0 := by
  have hy_zero : lowDimBumpY 4 = 0 := by
    by_contra hne
    have hsupp : (4 : ℝ) ∈ Function.support lowDimBumpY := hne
    rw [lowDimBumpY.support_eq, mem_ball, Real.dist_eq] at hsupp
    change |(4 : ℝ) - 2| < 1 at hsupp
    norm_num at hsupp
  change lowDimBumpX d 0 * lowDimBumpY 4 = 0
  rw [hy_zero, mul_zero]

/-- Genuine-carrier counterexample to the printed second display of planar reconstruction: for
every weight `p ∈ ℝ`, there exist a smooth compactly supported test function
`f : 𝓓(upperHalfSpace 2, ℝ)` and a reconstruction point `(x, y) ∈ ℝ × (0, ∞)` such that the printed
integrand (evaluating the first slot of `∂_u H_u ℛ^{(p)} f` at `x` rather than `u`) is Lebesgue
integrable on `ℝ`, yet its integral multiplied by `(2π)⁻¹` does not equal `f(x, y)`. -/
theorem conicalRadon_inversion_fbp2_dim2_printed_counterexample (p : ℝ) :
    ∃ (f : 𝓓(upperHalfSpace 2, ℝ)) (x y : ℝ),
      0 < y ∧
      Integrable
        (fun u : ℝ ↦
          (|u - x| ^ 2 + y ^ 2) ^ ((p - 1) / 2) *
            deriv (fun w ↦ hilbertFirstReal
              (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w
              (Real.arctan (|u - x| / y))) x)
        volume ∧
      f (euclideanFinOneEquiv x, y) ≠
        (2 * π)⁻¹ *
          ∫ u : ℝ,
            (|u - x| ^ 2 + y ^ 2) ^ ((p - 1) / 2) *
              deriv (fun w ↦ hilbertFirstReal
                (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w
                (Real.arctan (|u - x| / y))) x := by
  let f : 𝓓(upperHalfSpace 2, ℝ) := lowDimBumpTestFun 2
  have he0 : euclideanFinOneEquiv 0 = 0 := map_zero euclideanFinOneEquiv
  have hf2 : f (euclideanFinOneEquiv 0, 2) = 1 := by
    rw [he0]
    exact lowDimBumpTestFun_zero_two 2
  have hf4 : f (euclideanFinOneEquiv 0, 4) = 0 := by
    rw [he0]
    exact lowDimBumpTestFun_zero_four 2
  obtain ⟨hint2, heval2⟩ := integrable_conicalRadon_fbp2_dim2_printed p f 0 (two_pos)
  obtain ⟨hint4, heval4⟩ :=
    integrable_conicalRadon_fbp2_dim2_printed p f 0 (by norm_num : (0 : ℝ) < 4)
  let I₀ : ℝ := ∫ θ in Ioo (0 : ℝ) (π / 2),
    (Real.cos θ ^ (1 + p))⁻¹ *
      (rieszFirst 2 (fun q ↦ (conicalRadon 2 p f q.1 q.2 : ℂ)) (euclideanFinOneEquiv 0) θ).re
  by_cases h2 :
      f (euclideanFinOneEquiv 0, 2) =
        (2 * π)⁻¹ *
          ∫ u : ℝ,
            (|u - 0| ^ 2 + 2 ^ 2) ^ ((p - 1) / 2) *
              deriv (fun w ↦ hilbertFirstReal
                (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w
                (Real.arctan (|u - 0| / 2))) 0
  · have hI₀_ne : I₀ ≠ 0 := by
      intro hI₀
      rw [hf2, heval2] at h2
      change (1 : ℝ) = (2 * π)⁻¹ * (2 * (2 : ℝ) ^ p * I₀) at h2
      rw [hI₀, mul_zero, mul_zero] at h2
      exact one_ne_zero h2
    refine ⟨f, 0, 4, by norm_num, hint4, ?_⟩
    rw [hf4, heval4]
    change (0 : ℝ) ≠ (2 * π)⁻¹ * (2 * (4 : ℝ) ^ p * I₀)
    have h2pi_ne : (2 * π : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have h4p_ne : 2 * (4 : ℝ) ^ p ≠ 0 :=
      mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (by norm_num) p).ne'
    exact (mul_ne_zero h2pi_ne (mul_ne_zero h4p_ne hI₀_ne)).symm
  · exact ⟨f, 0, 2, two_pos, hint2, h2⟩

end DimTwoPrintedCounterexample

/-! ### Section 3: Odd-Dimensional Local Reconstruction Formulas (`d = 2m + 1`) -/

section OddDimReconstruction

/-- Auxiliary outer `L¹(0, π / 2)` integrability lemma for the local iterated-Laplacian
spherical back-projection integral in odd dimensions `d = 2 * m + 1` (`1 ≤ m`,
`cone.tex:370-372`). -/
theorem integrableOn_conicalRadon_inversion_fbp_odd {m : ℕ} (hm : 1 ≤ m) (p : ℝ)
    (f : 𝓓(upperHalfSpace (2 * m + 1), ℝ))
    (x : EuclideanSpace ℝ (Fin (2 * m + 1 - 1))) (y : ℝ) :
    IntegrableOn
      (fun θ : ℝ ↦
        (Real.cos θ ^ (1 + p))⁻¹ *
          ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1 - 1))) 1,
            ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v θ)
              (x + (y * Real.tan θ) • (n : EuclideanSpace ℝ (Fin (2 * m + 1 - 1)))))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 * m + 1 - 1)))).toSphere)
      (Ioo (0 : ℝ) (π / 2)) := by
  let E := EuclideanSpace ℝ (Fin (2 * m + 1 - 1))
  let S := sphere (0 : E) 1
  have hd : 2 ≤ 2 * m + 1 := by omega
  have hre : IntegrableOn
      (fun θ : ℝ ↦
        ((-1 : ℝ) ^ m) *
          (Complex.reCLM
            ((((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
              ∫ n : S,
                rieszFirst (2 * m + 1)
                  (fun q ↦ (conicalRadon (2 * m + 1) p f q.1 q.2 : ℂ))
                  (x + (y * Real.tan θ) • (n : E)) θ
                ∂(volume : Measure E).toSphere)))
      (Ioo (0 : ℝ) (π / 2)) :=
    (Complex.reCLM.integrable_comp
      (integrableOn_conicalRadon_inversion_fbp hd p f x y)).const_mul ((-1 : ℝ) ^ m)
  refine hre.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioo
  dsimp only [Complex.reCLM_apply]
  have hcont_n : Continuous fun n : S ↦
      rieszFirst (2 * m + 1) (fun q ↦ (conicalRadon (2 * m + 1) p f q.1 q.2 : ℂ))
        (x + (y * Real.tan θ) • (n : E)) θ := by
    have harg : Continuous fun n : S ↦ (x + (y * Real.tan θ) • (n : E), θ) :=
      (continuous_const.add (continuous_subtype_val.const_smul (y * Real.tan θ))).prodMk
        continuous_const
    exact (continuousOn_rieszFirst_conicalRadon hd p f).comp_continuous harg
      fun n ↦ ⟨mem_univ _, hθ⟩
  have hint_n : Integrable
      (fun n : S ↦
        rieszFirst (2 * m + 1) (fun q ↦ (conicalRadon (2 * m + 1) p f q.1 q.2 : ℂ))
          (x + (y * Real.tan θ) • (n : E)) θ)
      (volume : Measure E).toSphere :=
    hcont_n.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_n]
  have hlap :
      (∫ n : S,
          Complex.reCLM
            (rieszFirst (2 * m + 1) (fun q ↦ (conicalRadon (2 * m + 1) p f q.1 q.2 : ℂ))
              (x + (y * Real.tan θ) • (n : E)) θ)
          ∂(volume : Measure E).toSphere) =
        (-1 : ℝ) ^ m *
          ∫ n : S,
            ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v θ)
              (x + (y * Real.tan θ) • (n : E)))
            ∂(volume : Measure E).toSphere := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Complex.reCLM_apply]
    exact rieszFirst_conicalRadon_odd_re_eq_iterate_laplacian m p f _ hθ
  rw [hlap]
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  calc (-1 : ℝ) ^ m *
        ((Real.cos θ ^ (1 + p))⁻¹ *
          ((-1 : ℝ) ^ m *
            ∫ n : S,
              ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v θ)
                (x + (y * Real.tan θ) • (n : E)))
              ∂(volume : Measure E).toSphere))
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
          ((Real.cos θ ^ (1 + p))⁻¹ *
            ∫ n : S,
              ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v θ)
                (x + (y * Real.tan θ) • (n : E)))
              ∂(volume : Measure E).toSphere) := by ring
    _ = _ := by rw [hsign, one_mul]

/-- Odd-dimensional local spherical filtered back-projection reconstruction formula
(`cone.tex:370-372`): for `d = 2 * m + 1` (`1 ≤ m`) in terms of the `m`-fold spatial Laplacian
`Δ_u ^ m`. -/
theorem conicalRadon_inversion_fbp_odd {m : ℕ} (hm : 1 ≤ m) (p : ℝ)
    (f : 𝓓(upperHalfSpace (2 * m + 1), ℝ))
    (x : EuclideanSpace ℝ (Fin (2 * m + 1 - 1))) {y : ℝ} (hy : 0 < y) :
    f (x, y) =
      ((-1 : ℝ) ^ m * y ^ p / (2 * π) ^ (2 * m)) *
        ∫ θ in Ioo (0 : ℝ) (π / 2),
          (Real.cos θ ^ (1 + p))⁻¹ *
            ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1 - 1))) 1,
              ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v θ)
                (x + (y * Real.tan θ) • (n : EuclideanSpace ℝ (Fin (2 * m + 1 - 1)))))
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 * m + 1 - 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (2 * m + 1 - 1))
  let S := sphere (0 : E) 1
  have h := conicalRadon_inversion_fbp_real (by omega : 2 ≤ 2 * m + 1) p f x hy
  have hcongr : EqOn
      (fun θ : ℝ ↦
        (Real.cos θ ^ (1 + p))⁻¹ *
          ∫ n : S,
            (rieszFirst (2 * m + 1) (fun q ↦ (conicalRadon (2 * m + 1) p f q.1 q.2 : ℂ))
              (x + (y * Real.tan θ) • (n : E)) θ).re
            ∂(volume : Measure E).toSphere)
      (fun θ : ℝ ↦
        (-1 : ℝ) ^ m *
          ((Real.cos θ ^ (1 + p))⁻¹ *
            ∫ n : S,
              ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v θ)
                (x + (y * Real.tan θ) • (n : E)))
              ∂(volume : Measure E).toSphere))
      (Ioo (0 : ℝ) (π / 2)) := fun θ hθ ↦ by
    dsimp only
    have hinner :
        (∫ n : S,
            (rieszFirst (2 * m + 1) (fun q ↦ (conicalRadon (2 * m + 1) p f q.1 q.2 : ℂ))
              (x + (y * Real.tan θ) • (n : E)) θ).re
            ∂(volume : Measure E).toSphere) =
          (-1 : ℝ) ^ m *
            ∫ n : S,
              ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v θ)
                (x + (y * Real.tan θ) • (n : E)))
              ∂(volume : Measure E).toSphere := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
      exact rieszFirst_conicalRadon_odd_re_eq_iterate_laplacian m p f _ hθ
    rw [hinner]
    ring
  have hpow : (2 * π : ℝ) ^ (2 * m + 1 - 1) = (2 * π) ^ (2 * m) := by
    rw [Nat.add_sub_cancel]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, hpow] at h
  refine h.trans ?_
  ring

/-- Auxiliary Lebesgue integrability lemma on `ℝ^{2m}` for the local iterated-Laplacian Cartesian
conical back-projection integrand in odd dimensions `d = 2 * m + 1` (`1 ≤ m`,
`cone.tex:370-372`). -/
theorem integrable_conicalRadon_inversion_fbp2_odd {m : ℕ} (hm : 1 ≤ m) (p : ℝ)
    (f : 𝓓(upperHalfSpace (2 * m + 1), ℝ))
    (x : EuclideanSpace ℝ (Fin (2 * m + 1 - 1))) {y : ℝ} (hy : 0 < y) :
    Integrable
      (fun u : EuclideanSpace ℝ (Fin (2 * m + 1 - 1)) ↦
        (((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖ ^ (2 * m - 1)) *
          ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v (Real.arctan (‖u - x‖ / y))) u)))
      volume := by
  let E := EuclideanSpace ℝ (Fin (2 * m + 1 - 1))
  have hd : 2 ≤ 2 * m + 1 := by omega
  have hbase : Integrable
      (fun u : E ↦
        (-1 : ℝ) ^ m *
          Complex.reCLM
            ((((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖ ^ (2 * m + 1 - 2) : ℝ) : ℂ) *
              rieszFirst (2 * m + 1)
                (fun q ↦ (conicalRadon (2 * m + 1) p f q.1 q.2 : ℂ))
                u (Real.arctan (‖u - x‖ / y))))
      volume :=
    (Complex.reCLM.integrable_comp
      (integrable_conicalRadon_inversion_fbp2_integrand hd p f x hy)).const_mul ((-1 : ℝ) ^ m)
  have _hne : Nonempty (Fin (2 * m + 1 - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := inferInstance
  have hae : ({x}ᶜ : Set E) ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    simp
  refine hbase.congr ?_
  filter_upwards [hae] with u hu
  have hux_pos : 0 < ‖u - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
  have hθ : Real.arctan (‖u - x‖ / y) ∈ Ioo (0 : ℝ) (π / 2) :=
    arctan_mem_Ioo_of_pos (div_pos hux_pos hy)
  dsimp only [Complex.reCLM_apply]
  rw [Complex.re_ofReal_mul, rieszFirst_conicalRadon_odd_re_eq_iterate_laplacian m p f u hθ,
    show 2 * m + 1 - 2 = 2 * m - 1 by omega]
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  calc (-1 : ℝ) ^ m *
        (((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖ ^ (2 * m - 1)) *
          ((-1 : ℝ) ^ m *
            ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v (Real.arctan (‖u - x‖ / y))) u)))
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
          (((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖ ^ (2 * m - 1)) *
            ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v (Real.arctan (‖u - x‖ / y))) u)) := by
          ring
    _ = _ := by rw [hsign, one_mul]

/-- Odd-dimensional local Cartesian filtered back-projection reconstruction formula
(`cone.tex:370-372`): for `d = 2 * m + 1` (`1 ≤ m`) in terms of the `m`-fold spatial Laplacian
`Δ_u ^ m`. -/
theorem conicalRadon_inversion_fbp2_odd {m : ℕ} (hm : 1 ≤ m) (p : ℝ)
    (f : 𝓓(upperHalfSpace (2 * m + 1), ℝ))
    (x : EuclideanSpace ℝ (Fin (2 * m + 1 - 1))) {y : ℝ} (hy : 0 < y) :
    f (x, y) =
      ((-1 : ℝ) ^ m / (2 * π) ^ (2 * m)) *
        ∫ u : EuclideanSpace ℝ (Fin (2 * m + 1 - 1)),
          (((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖ ^ (2 * m - 1)) *
            ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v (Real.arctan (‖u - x‖ / y))) u)) := by
  let E := EuclideanSpace ℝ (Fin (2 * m + 1 - 1))
  have h := conicalRadon_inversion_fbp2_real (by omega : 2 ≤ 2 * m + 1) p f x hy
  have _hne : Nonempty (Fin (2 * m + 1 - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := inferInstance
  have hae : ({x}ᶜ : Set E) ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    simp
  have hint_eq :
      (∫ u : E,
          (((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖ ^ (2 * m + 1 - 2)) *
            (rieszFirst (2 * m + 1)
              (fun q ↦ (conicalRadon (2 * m + 1) p f q.1 q.2 : ℂ))
              u (Real.arctan (‖u - x‖ / y))).re)) =
        (-1 : ℝ) ^ m *
          ∫ u : E,
            (((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖ ^ (2 * m - 1)) *
              ((Δ^[m]) (fun v ↦ conicalRadon (2 * m + 1) p f v
                (Real.arctan (‖u - x‖ / y))) u)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with u hu
    have hux_pos : 0 < ‖u - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
    have hθ : Real.arctan (‖u - x‖ / y) ∈ Ioo (0 : ℝ) (π / 2) :=
      arctan_mem_Ioo_of_pos (div_pos hux_pos hy)
    rw [rieszFirst_conicalRadon_odd_re_eq_iterate_laplacian m p f u hθ,
      show 2 * m + 1 - 2 = 2 * m - 1 by omega]
    ring
  have hpow : (2 * π : ℝ) ^ (2 * m + 1 - 1) = (2 * π) ^ (2 * m) := by
    rw [Nat.add_sub_cancel]
  rw [hint_eq, hpow] at h
  refine h.trans ?_
  ring

end OddDimReconstruction

/-! ### Section 4: Three-Dimensional Local Reconstruction Formulas (`d = 3`) -/

section DimThreeReconstruction

/-- Auxiliary outer `L¹(0, π / 2)` integrability lemma for the three-dimensional (`d = 3`) local
Laplacian spherical back-projection integral in Corollary 1.2(b) (`cone.tex:324-339`). -/
theorem integrableOn_conicalRadon_inversion_fbp_dim3 (p : ℝ) (f : 𝓓(upperHalfSpace 3, ℝ))
    (x : EuclideanSpace ℝ (Fin (3 - 1))) (y : ℝ) :
    IntegrableOn
      (fun θ : ℝ ↦
        (Real.cos θ ^ (1 + p))⁻¹ *
          ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (3 - 1))) 1,
            Δ (fun v ↦ conicalRadon 3 p f v θ)
              (x + (y * Real.tan θ) • (n : EuclideanSpace ℝ (Fin (3 - 1))))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (3 - 1)))).toSphere)
      (Ioo (0 : ℝ) (π / 2)) := by
  simpa using integrableOn_conicalRadon_inversion_fbp_odd (le_rfl : 1 ≤ 1) p f x y

/-- Corollary 1.2(b), first display (`thm:fbp-23d`, `it:fbp-3d`, `cone.tex:324-339`):
three-dimensional (`d = 3`) local spherical filtered back-projection reconstruction formula
`f(x, y) = -(y ^ p / (4 π^2)) ∫_0^{π/2} (cos θ ^ (1 + p))⁻¹ ∫_{S^1}
  (Δ_u ℛ^{(p)} f)(x + y tan θ n, θ) dn dθ`. -/
theorem conicalRadon_inversion_fbp_dim3 (p : ℝ) (f : 𝓓(upperHalfSpace 3, ℝ))
    (x : EuclideanSpace ℝ (Fin (3 - 1))) {y : ℝ} (hy : 0 < y) :
    f (x, y) =
      -(y ^ p / (4 * π ^ 2)) *
        ∫ θ in Ioo (0 : ℝ) (π / 2),
          (Real.cos θ ^ (1 + p))⁻¹ *
            ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (3 - 1))) 1,
              Δ (fun v ↦ conicalRadon 3 p f v θ)
                (x + (y * Real.tan θ) • (n : EuclideanSpace ℝ (Fin (3 - 1))))
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (3 - 1)))).toSphere := by
  have h := conicalRadon_inversion_fbp_odd (le_rfl : 1 ≤ 1) p f x hy
  refine h.trans ?_
  simp only [pow_one, Function.iterate_one]
  ring

/-- Auxiliary Lebesgue integrability lemma on `ℝ²` for the three-dimensional (`d = 3`) local
Laplacian Cartesian back-projection integrand in Corollary 1.2(b) (`cone.tex:340-354`). -/
theorem integrable_conicalRadon_inversion_fbp2_dim3 (p : ℝ) (f : 𝓓(upperHalfSpace 3, ℝ))
    (x : EuclideanSpace ℝ (Fin (3 - 1))) {y : ℝ} (hy : 0 < y) :
    Integrable
      (fun u : EuclideanSpace ℝ (Fin (3 - 1)) ↦
        (((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖) *
          Δ (fun v ↦ conicalRadon 3 p f v (Real.arctan (‖u - x‖ / y))) u))
      volume := by
  simpa using integrable_conicalRadon_inversion_fbp2_odd (le_rfl : 1 ≤ 1) p f x hy

/-- Corollary 1.2(b), second display (`thm:fbp-23d`, `it:fbp-3d`, `cone.tex:340-354`):
three-dimensional (`d = 3`) local Cartesian filtered back-projection reconstruction formula
`f(x, y) = -(4 π^2)⁻¹ ∫_{ℝ^2} ((‖u - x‖^2 + y^2)^((p - 1)/2) / ‖u - x‖)
  (Δ_u ℛ^{(p)} f)(u, arctan(‖u - x‖ / y)) du`. -/
theorem conicalRadon_inversion_fbp2_dim3 (p : ℝ) (f : 𝓓(upperHalfSpace 3, ℝ))
    (x : EuclideanSpace ℝ (Fin (3 - 1))) {y : ℝ} (hy : 0 < y) :
    f (x, y) =
      -(4 * π ^ 2)⁻¹ *
        ∫ u : EuclideanSpace ℝ (Fin (3 - 1)),
          (((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖) *
            Δ (fun v ↦ conicalRadon 3 p f v (Real.arctan (‖u - x‖ / y))) u) := by
  have h := conicalRadon_inversion_fbp2_odd (le_rfl : 1 ≤ 1) p f x hy
  refine h.trans ?_
  have hpref : (-1 : ℝ) ^ 1 / (2 * π) ^ (2 * 1) = -(4 * π ^ 2)⁻¹ := by
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [hpref]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp

end DimThreeReconstruction

/-! ### Section 5: Intended-Domain Non-Vacuity Witnesses (`d = 2` and `d = 3`) -/

section NonVacuity

/-- Intended-domain non-vacuity witness for planar (`d = 2`) conical reconstruction: for every
weight `p ∈ ℝ`, there exist `f : 𝓓(upperHalfSpace 2, ℝ)` and `(x, y) ∈ ℝ × (0, ∞)` with
`0 < f(x, y)` such that both the spherical and repaired Cartesian Hilbert-derivative integrals are
Lebesgue integrable and converge to `f(x, y) > 0`. -/
theorem exists_conicalRadon_inversion_dim2_pos (p : ℝ) :
    ∃ (f : 𝓓(upperHalfSpace 2, ℝ)) (x y : ℝ),
      0 < y ∧ 0 < f (euclideanFinOneEquiv x, y) ∧
      IntegrableOn
        (fun θ : ℝ ↦
          ((deriv (fun w ↦ hilbertFirstReal
                (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w θ)
                (x + y * Real.tan θ) +
              deriv (fun w ↦ hilbertFirstReal
                (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w θ)
                (x - y * Real.tan θ)) /
            Real.cos θ ^ (1 + p)))
        (Ioo (0 : ℝ) (π / 2)) ∧
      Integrable
        (fun u : ℝ ↦
          (|u - x| ^ 2 + y ^ 2) ^ ((p - 1) / 2) *
            deriv (fun w ↦ hilbertFirstReal
              (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w
              (Real.arctan (|u - x| / y))) u)
        volume ∧
      (y ^ p / (2 * π)) *
          (∫ θ in Ioo (0 : ℝ) (π / 2),
            ((deriv (fun w ↦ hilbertFirstReal
                  (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w θ)
                  (x + y * Real.tan θ) +
                deriv (fun w ↦ hilbertFirstReal
                  (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w θ)
                  (x - y * Real.tan θ)) /
              Real.cos θ ^ (1 + p))) =
        f (euclideanFinOneEquiv x, y) ∧
      (2 * π)⁻¹ *
          (∫ u : ℝ,
            (|u - x| ^ 2 + y ^ 2) ^ ((p - 1) / 2) *
              deriv (fun w ↦ hilbertFirstReal
                (fun q ↦ conicalRadon 2 p f (euclideanFinOneEquiv q.1) q.2) w
                (Real.arctan (|u - x| / y))) u) =
        f (euclideanFinOneEquiv x, y) := by
  let f : 𝓓(upperHalfSpace 2, ℝ) := lowDimBumpTestFun 2
  have hf_val : f (euclideanFinOneEquiv 0, 2) = 1 := by
    rw [map_zero]
    exact lowDimBumpTestFun_zero_two 2
  refine ⟨f, 0, 2, two_pos, by rw [hf_val]; exact one_pos,
    integrableOn_conicalRadon_inversion_fbp_dim2 p f 0 2,
    integrable_conicalRadon_inversion_fbp2_dim2 p f 0 two_pos,
    (conicalRadon_inversion_fbp_dim2 p f 0 two_pos).symm,
    (conicalRadon_inversion_fbp2_dim2 p f 0 two_pos).symm⟩

/-- Intended-domain non-vacuity witness for three-dimensional (`d = 3`) local conical
reconstruction: for every weight `p ∈ ℝ`, there exist `f : 𝓓(upperHalfSpace 3, ℝ)` and
`(x, y) ∈ ℝ² × (0, ∞)` with `0 < f(x, y)` such that both the spherical and Cartesian Laplacian
integrals are Lebesgue integrable and converge to `f(x, y) > 0`. -/
theorem exists_conicalRadon_inversion_dim3_pos (p : ℝ) :
    ∃ (f : 𝓓(upperHalfSpace 3, ℝ)) (x : EuclideanSpace ℝ (Fin (3 - 1))) (y : ℝ),
      0 < y ∧ 0 < f (x, y) ∧
      IntegrableOn
        (fun θ : ℝ ↦
          (Real.cos θ ^ (1 + p))⁻¹ *
            ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (3 - 1))) 1,
              Δ (fun v ↦ conicalRadon 3 p f v θ)
                (x + (y * Real.tan θ) • (n : EuclideanSpace ℝ (Fin (3 - 1))))
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (3 - 1)))).toSphere)
        (Ioo (0 : ℝ) (π / 2)) ∧
      Integrable
        (fun u : EuclideanSpace ℝ (Fin (3 - 1)) ↦
          (((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖) *
            Δ (fun v ↦ conicalRadon 3 p f v (Real.arctan (‖u - x‖ / y))) u))
        volume ∧
      -(y ^ p / (4 * π ^ 2)) *
          (∫ θ in Ioo (0 : ℝ) (π / 2),
            (Real.cos θ ^ (1 + p))⁻¹ *
              ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (3 - 1))) 1,
                Δ (fun v ↦ conicalRadon 3 p f v θ)
                  (x + (y * Real.tan θ) • (n : EuclideanSpace ℝ (Fin (3 - 1))))
                ∂(volume : Measure (EuclideanSpace ℝ (Fin (3 - 1)))).toSphere) =
        f (x, y) ∧
      -(4 * π ^ 2)⁻¹ *
          (∫ u : EuclideanSpace ℝ (Fin (3 - 1)),
            (((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖) *
              Δ (fun v ↦ conicalRadon 3 p f v (Real.arctan (‖u - x‖ / y))) u)) =
        f (x, y) := by
  let f : 𝓓(upperHalfSpace 3, ℝ) := lowDimBumpTestFun 3
  have hf_val : f (0, 2) = 1 := lowDimBumpTestFun_zero_two 3
  refine ⟨f, 0, 2, two_pos, by rw [hf_val]; exact one_pos,
    integrableOn_conicalRadon_inversion_fbp_dim3 p f 0 2,
    integrable_conicalRadon_inversion_fbp2_dim3 p f 0 two_pos,
    (conicalRadon_inversion_fbp_dim3 p f 0 two_pos).symm,
    (conicalRadon_inversion_fbp2_dim3 p f 0 two_pos).symm⟩

end NonVacuity

end Papers.arxiv_1310_0239
