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

public import PaperLib.Analysis.Fourier.RieszPotential
public import PaperLib.Analysis.Fourier.SphericalHankel
public import Papers.arxiv_1310_0239.ConicalRadon

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Integrable
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Fourier Slice Identity and Riesz Multiplier Representation for the Conical Radon Transform

This module formalizes the componentwise Fourier, Hankel, and Riesz potential operators on product
domains `ℝ^{d - 1} × ℝ`, the cosine-transform specialization of `ℋ_{-1/2}` for `d = 2`, the
spherical exponential-Bessel identity on `S^{d - 2}`, the Fourier slice identity for the conical
Radon transform (`d ≥ 2`) from Haltmeier (`arXiv:1310.0239v1`), and the slice Fourier
integrability, convergent Riesz-multiplier integral representation, real-valuedness, and
radial-weight scaling of `ℐ^{(1 - d)} ℛ^{(p)} f`.

## Main declarations

* `Papers.arxiv_1310_0239.fourierFirst`: Fourier transform in the first component, with
  `fourierFirst_def`, `fourierFirst_zero`, `fourierFirst_add`, `fourierFirst_const_mul`, and
  test-function smoothness/support lemmas (`contDiff_fourierFirst_testFun`,
  `tsupport_fourierFirst_testFun_subset`, `hasCompactSupport_fourierFirst_testFun`,
  `tsupport_fourierFirst_testFun_subset_Ioi`).
* `Papers.arxiv_1310_0239.hankelSecond`: unweighted Hankel transform of order `(d - 3) / 2` in
  the second component, with `hankelSecond_def`, `hankelSecond_zero`, and the `d = 2` cosine
  specialization `hankelSecond_two_eq_cos`.
* `Papers.arxiv_1310_0239.rieszFirst`: Riesz potential multiplier `(-Δ)^{(d - 1) / 2}` in the
  first component, with `rieszFirst_def`, `rieszFirst_zero`, and `rieszFirst_const_mul`.
* `Papers.arxiv_1310_0239.integral_toSphere_cexp_neg_mul_inner`,
  `Papers.arxiv_1310_0239.integral_toSphere_cexp_pos_mul_inner`: spherical exponential integrals
  on `S^{d - 2}` in Bessel form for `d ≥ 2`.
* `Papers.arxiv_1310_0239.fourierslice_zero`, `Papers.arxiv_1310_0239.fourierslice`: the
  Fourier slice identity for `ℛ^{(0)}` and general `ℛ^{(p)}`.
* `Papers.arxiv_1310_0239.integrable_one_add_norm_rpow_neg`,
  `Papers.arxiv_1310_0239.integrable_norm_rpow_mul_fourierFirst_conicalRadon`,
  `Papers.arxiv_1310_0239.integrable_fourierFirst_conicalRadon`: Euclidean power decay and slice
  Fourier integrability of conical projections.
* `Papers.arxiv_1310_0239.rieszFirst_conicalRadon_eq_integral`,
  `Papers.arxiv_1310_0239.rieszFirst_conicalRadon_eq_cos_rpow_mul`,
  `Papers.arxiv_1310_0239.rieszFirst_real_im_eq_zero`,
  `Papers.arxiv_1310_0239.rieszFirst_conicalRadon_im_eq_zero`: convergent Fourier-integral
  formula, weight reduction, and real-valuedness for `ℐ^{(1 - d)} ℛ^{(p)} f`.

## Source correspondence

Source: Markus Haltmeier, `arXiv:1310.0239v1` (`cone.tex`).

* `cone.tex:200-216`: `fourierFirst`, `hankelSecond`, and `hankelSecond_two_eq_cos`.
* Eq. (1.2) (`eq:riesz`, `cone.tex:222-230`): `rieszFirst`, `integrable_fourierFirst_conicalRadon`,
  and `rieszFirst_conicalRadon_eq_integral`.
* Theorem 1.3 / Eq. (1.5) (`thm:fourierslice`, `eq:fourierslice`, `cone.tex:384-404`):
  `fourierslice` (stated with `k : EuclideanSpace ℝ (Fin (d - 1))` and `hk : k ≠ 0` matching the
  domain `(0, ∞)` of `ℋ_{(d-3)/2}`).
* Eq. (2.2) (`eq:ps`, `cone.tex:531-539`): `integral_toSphere_cexp_neg_mul_inner`.
* Eq. (2.3) (`eq:fs-0`, `cone.tex:584-592`): `fourierslice_zero`.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Distributions Real RealInnerProductSpace FourierTransform ENNReal

namespace Papers.arxiv_1310_0239

private lemma cos_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩

private lemma sin_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) : 0 < Real.sin θ :=
  Real.sin_pos_of_mem_Ioo ⟨hθ.1, lt_trans hθ.2 (half_lt_self Real.pi_pos)⟩

private lemma tan_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) : 0 < Real.tan θ := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (sin_pos_Ioo hθ) (cos_pos_Ioo hθ)

section ComponentTransforms

/-- Fourier transform of `f : ℝ^{d - 1} × ℝ → ℂ` in the first component (`cone.tex:200-206`),
using the physics normalization `(ℱ f)(k, t) = ∫ x, exp(-i ⟪x, k⟫) f(x, t) dx`. -/
noncomputable def fourierFirst {d : ℕ} (f : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℂ)
    (k : EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) : ℂ :=
  MeasureTheory.fourierPhys (fun x ↦ f (x, t)) k

/-- Definitional unfolding of `fourierFirst`. -/
theorem fourierFirst_def {d : ℕ} (f : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℂ)
    (k : EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) :
    fourierFirst f k t = MeasureTheory.fourierPhys (fun x ↦ f (x, t)) k := by
  unfold fourierFirst
  rfl

/-- The Fourier transform in the first component of the zero function vanishes. -/
@[simp]
theorem fourierFirst_zero {d : ℕ} (k : EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) :
    fourierFirst (0 : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℂ) k t = 0 := by
  rw [fourierFirst_def]
  exact MeasureTheory.fourierPhys_zero k

/-- Additivity of `fourierFirst` for integrable spatial slices. -/
theorem fourierFirst_add {d : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℂ}
    (k : EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ)
    (hf₁ : Integrable (fun x ↦ f₁ (x, t))) (hf₂ : Integrable (fun x ↦ f₂ (x, t))) :
    fourierFirst (f₁ + f₂) k t = fourierFirst f₁ k t + fourierFirst f₂ k t := by
  rw [fourierFirst_def, fourierFirst_def, fourierFirst_def]
  exact MeasureTheory.fourierPhys_add hf₁ hf₂ k

/-- Complex scalar homogeneity of `fourierFirst`. -/
theorem fourierFirst_const_mul {d : ℕ} (c : ℂ) (f : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℂ)
    (k : EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) :
    fourierFirst (fun q ↦ c * f q) k t = c * fourierFirst f k t := by
  rw [fourierFirst_def, fourierFirst_def]
  exact MeasureTheory.fourierPhys_const_mul c (fun x ↦ f (x, t)) k

/-- Hankel transform of order `(d - 3) / 2` in the second component (`cone.tex:207-216`):
`(ℋ_{(d-3)/2} h)(k, lam) = ∫_{y > 0} J_{(d-3)/2}(y * lam) h(k, y) y dy`. -/
noncomputable def hankelSecond (d : ℕ) (h : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℂ)
    (k : EuclideanSpace ℝ (Fin (d - 1))) (lam : ℝ) : ℂ :=
  MeasureTheory.unweightedHankel (((d : ℝ) - 3) / 2) (fun y ↦ h (k, y)) lam

/-- Definitional unfolding of `hankelSecond`. -/
theorem hankelSecond_def (d : ℕ) (h : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℂ)
    (k : EuclideanSpace ℝ (Fin (d - 1))) (lam : ℝ) :
    hankelSecond d h k lam =
      MeasureTheory.unweightedHankel (((d : ℝ) - 3) / 2) (fun y ↦ h (k, y)) lam := by
  unfold hankelSecond
  rfl

/-- The Hankel transform in the second component of the zero function vanishes. -/
@[simp]
theorem hankelSecond_zero (d : ℕ) (k : EuclideanSpace ℝ (Fin (d - 1))) (lam : ℝ) :
    hankelSecond d (0 : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℂ) k lam = 0 := by
  rw [hankelSecond_def]
  exact MeasureTheory.unweightedHankel_zero (((d : ℝ) - 3) / 2) lam

/-- For `d = 2` and `lam > 0`, `hankelSecond 2` reduces via `J_{-1/2}(z) = √(2 / (π z)) cos z`
to a weighted cosine integral (`cone.tex:215-216`). -/
theorem hankelSecond_two_eq_cos (h : EuclideanSpace ℝ (Fin (2 - 1)) × ℝ → ℂ)
    (k : EuclideanSpace ℝ (Fin (2 - 1))) {lam : ℝ} (hlam : 0 < lam) :
    hankelSecond 2 h k lam =
      (√(2 / (π * lam)) : ℂ) *
        ∫ y in Ioi (0 : ℝ), (Real.cos (y * lam) : ℂ) * h (k, y) * (√y : ℂ) := by
  rw [hankelSecond_def, show (((2 : ℕ) : ℝ) - 3) / 2 = -1 / 2 by norm_num]
  exact MeasureTheory.unweightedHankel_fin_one_eq_cos (fun y ↦ h (k, y)) hlam

/-- Eq. (1.2) (`eq:riesz`, `cone.tex:222-227`): Riesz potential operator `ℐ^{(1 - d)}` in the first
component, defined via the Fourier multiplier `‖k‖ ^ (d - 1)`. -/
noncomputable def rieszFirst (d : ℕ) (g : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℂ)
    (u : EuclideanSpace ℝ (Fin (d - 1))) (θ : ℝ) : ℂ :=
  MeasureTheory.rieszNegOrder ((d : ℝ) - 1) (fun v ↦ g (v, θ)) u

/-- Definitional unfolding of `rieszFirst`. -/
theorem rieszFirst_def (d : ℕ) (g : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℂ)
    (u : EuclideanSpace ℝ (Fin (d - 1))) (θ : ℝ) :
    rieszFirst d g u θ = MeasureTheory.rieszNegOrder ((d : ℝ) - 1) (fun v ↦ g (v, θ)) u := by
  unfold rieszFirst
  rfl

/-- The Riesz potential in the first component of the zero function vanishes. -/
@[simp]
theorem rieszFirst_zero (d : ℕ) (u : EuclideanSpace ℝ (Fin (d - 1))) (θ : ℝ) :
    rieszFirst d (0 : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℂ) u θ = 0 := by
  rw [rieszFirst_def]
  exact MeasureTheory.rieszNegOrder_zero ((d : ℝ) - 1) u

/-- Complex scalar homogeneity of `rieszFirst` in a slice-constant factor. -/
theorem rieszFirst_const_mul {d : ℕ} (c : ℂ) (g : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℂ)
    (u : EuclideanSpace ℝ (Fin (d - 1))) (θ : ℝ) :
    rieszFirst d (fun q ↦ c * g q) u θ = c * rieszFirst d g u θ := by
  rw [rieszFirst_def, rieszFirst_def, MeasureTheory.rieszNegOrder_eq_fourierPhys_integral,
    MeasureTheory.rieszNegOrder_eq_fourierPhys_integral]
  simp_rw [MeasureTheory.fourierPhys_const_mul, smul_eq_mul, Complex.real_smul]
  have hpull : (fun k : EuclideanSpace ℝ (Fin (d - 1)) ↦
      Complex.exp (Complex.I * (⟪u, k⟫ : ℂ)) * (((‖k‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) *
        (c * MeasureTheory.fourierPhys (fun v ↦ g (v, θ)) k))) =
      fun k ↦ c * (Complex.exp (Complex.I * (⟪u, k⟫ : ℂ)) * (((‖k‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) *
        MeasureTheory.fourierPhys (fun v ↦ g (v, θ)) k)) := by
    ext k
    ring
  rw [hpull, integral_const_mul]
  ring

/-- Slice Fourier integral representation of `f : 𝓓(upperHalfSpace d, ℝ)` restricted to its
spatial support ball. -/
theorem fourierFirst_testFun_eq_setIntegral {d : ℕ} {f : 𝓓(upperHalfSpace d, ℝ)}
    {R ymin ymax : ℝ}
    (hsupp : tsupport f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) R ×ˢ Icc ymin ymax)
    (k : EuclideanSpace ℝ (Fin (d - 1))) (y : ℝ) :
    fourierFirst (fun q ↦ (f q : ℂ)) k y =
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) R,
        Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (f (x, y) : ℂ) := by
  rw [fourierFirst_def, MeasureTheory.fourierPhys_def]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hnot : (x, y) ∉ tsupport f := fun hm ↦ hx (hsupp hm).1
  simp [image_eq_zero_of_notMem_tsupport hnot]

/-- For a test function `f : 𝓓(upperHalfSpace d, ℝ)`, the slice Fourier transform
`y ↦ fourierFirst (fun q ↦ (f q : ℂ)) k y` is `C^∞` on `ℝ`. -/
theorem contDiff_fourierFirst_testFun {d : ℕ} (f : 𝓓(upperHalfSpace d, ℝ))
    (k : EuclideanSpace ℝ (Fin (d - 1))) :
    ContDiff ℝ ∞ fun y : ℝ ↦ fourierFirst (fun q ↦ (f q : ℂ)) k y := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  obtain ⟨R, _, ymin, _, ymax, _, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Icc f
  have heq : (fun y : ℝ ↦ fourierFirst (fun q ↦ (f q : ℂ)) k y) =
      fun y : ℝ ↦ ∫ x in closedBall (0 : E) R,
        Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (f (x, y) : ℂ) :=
    funext (fourierFirst_testFun_eq_setIntegral hsupp k)
  rw [heq]
  let F : ℝ → E → ℂ := fun y x ↦ Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (f (x, y) : ℂ)
  have hF : ContDiff ℝ ∞ F.uncurry := by
    have hinner : ContDiff ℝ ∞ fun p : ℝ × E ↦ ⟪p.2, k⟫ := by
      have hrew : (fun p : ℝ × E ↦ ⟪p.2, k⟫) = fun p : ℝ × E ↦ innerSL ℝ k p.2 := by
        ext p
        exact real_inner_comm k p.2
      rw [hrew]
      exact (innerSL ℝ k).contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E))
    have hexp : ContDiff ℝ ∞ fun p : ℝ × E ↦ Complex.exp (-Complex.I * (⟪p.2, k⟫ : ℂ)) :=
      (Complex.contDiff_exp (𝕜 := ℝ)).comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hinner))
    have hf : ContDiff ℝ ∞ fun p : ℝ × E ↦ (f (p.2, p.1) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (f.contDiff.comp (contDiff_snd.prodMk contDiff_fst))
    exact hexp.mul hf
  exact hF.parametric_integral (isCompact_closedBall 0 R) Subset.rfl measure_closedBall_lt_top.ne

/-- If `tsupport f ⊆ closedBall 0 R ×ˢ Icc ymin ymax`, then the topological support of
`y ↦ fourierFirst (fun q ↦ (f q : ℂ)) k y` is contained in `Icc ymin ymax`. -/
theorem tsupport_fourierFirst_testFun_subset {d : ℕ} {f : 𝓓(upperHalfSpace d, ℝ)}
    {R ymin ymax : ℝ}
    (hsupp : tsupport f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) R ×ˢ Icc ymin ymax)
    (k : EuclideanSpace ℝ (Fin (d - 1))) :
    tsupport (fun y : ℝ ↦ fourierFirst (fun q ↦ (f q : ℂ)) k y) ⊆ Icc ymin ymax := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_Icc
  by_contra hnot
  have hzero : fourierFirst (fun q ↦ (f q : ℂ)) k y = 0 := by
    rw [fourierFirst_def, MeasureTheory.fourierPhys_def]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    have hnot_mem : (x, y) ∉ tsupport f := fun hm ↦ hnot (hsupp hm).2
    simp [image_eq_zero_of_notMem_tsupport hnot_mem]
  exact hy hzero

/-- For a test function `f : 𝓓(upperHalfSpace d, ℝ)`, `y ↦ fourierFirst (fun q ↦ (f q : ℂ)) k y`
has compact support in `ℝ`. -/
theorem hasCompactSupport_fourierFirst_testFun {d : ℕ} (f : 𝓓(upperHalfSpace d, ℝ))
    (k : EuclideanSpace ℝ (Fin (d - 1))) :
    HasCompactSupport (fun y : ℝ ↦ fourierFirst (fun q ↦ (f q : ℂ)) k y) := by
  obtain ⟨R, _, ymin, _, ymax, _, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Icc f
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (tsupport_fourierFirst_testFun_subset hsupp k))

/-- For a test function `f : 𝓓(upperHalfSpace d, ℝ)`, the topological support of
`y ↦ fourierFirst (fun q ↦ (f q : ℂ)) k y` is contained in `(0, ∞)`. -/
theorem tsupport_fourierFirst_testFun_subset_Ioi {d : ℕ} (f : 𝓓(upperHalfSpace d, ℝ))
    (k : EuclideanSpace ℝ (Fin (d - 1))) :
    tsupport (fun y : ℝ ↦ fourierFirst (fun q ↦ (f q : ℂ)) k y) ⊆ Ioi 0 := by
  obtain ⟨R, _, ymin, hymin, ymax, _, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Icc f
  exact (tsupport_fourierFirst_testFun_subset hsupp k).trans fun _ hy ↦ lt_of_lt_of_le hymin hy.1

end ComponentTransforms

section SphericalBesselIdentity

/-- Eq. (2.2) (`eq:ps`, `cone.tex:531-539`): spherical Bessel identity (`-i` sign) on `S^{d - 2}`
for all `d ≥ 2`: for nonzero `k : EuclideanSpace ℝ (Fin (d - 1))` and `r > 0`,
`∫_{S^{d-2}} exp (-i r ⟪k, n⟫) dn = (2π)^((d-1)/2) ‖k‖^((3-d)/2) r^((3-d)/2) J_{(d-3)/2}(‖k‖ r)`.
-/
theorem integral_toSphere_cexp_neg_mul_inner {d : ℕ} (hd : 2 ≤ d)
    {k : EuclideanSpace ℝ (Fin (d - 1))} (hk : k ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
        Complex.exp (-Complex.I * ((r : ℂ) * (⟪k, (n : EuclideanSpace ℝ (Fin (d - 1)))⟫ : ℂ)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere =
      (((2 * π) ^ (((d : ℝ) - 1) / 2) * ‖k‖ ^ ((3 - (d : ℝ)) / 2) * r ^ ((3 - (d : ℝ)) / 2) *
        Real.besselJ (((d : ℝ) - 3) / 2) (‖k‖ * r) : ℝ) : ℂ) := by
  have hd1 : 1 ≤ d - 1 := by omega
  have hrk : r • k ≠ 0 := smul_ne_zero hr.ne' hk
  have hinner : ∀ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
      Complex.exp (-Complex.I * ((r : ℂ) * (⟪k, (n : EuclideanSpace ℝ (Fin (d - 1)))⟫ : ℂ))) =
        Complex.exp (-Complex.I * (⟪r • k, (n : EuclideanSpace ℝ (Fin (d - 1)))⟫ : ℂ)) := by
    intro n
    rw [inner_smul_left]
    simp only [conj_trivial, Complex.ofReal_mul]
  simp_rw [hinner]
  rw [MeasureTheory.integral_toSphere_cexp_neg_inner_all hd1 hrk]
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hnorm : ‖r • k‖ = ‖k‖ * r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
  rw [hcast, hnorm, show -(((d : ℝ) - 1 - 2) / 2) = (3 - (d : ℝ)) / 2 by ring,
    show ((d : ℝ) - 1 - 2) / 2 = ((d : ℝ) - 3) / 2 by ring,
    Real.mul_rpow (norm_nonneg k) hr.le]
  congr 1
  ring

/-- Spherical Bessel identity (`+i` sign) on `S^{d - 2}` for all `d ≥ 2`: for nonzero
`k : EuclideanSpace ℝ (Fin (d - 1))` and `r > 0`,
`∫_{S^{d-2}} exp (i r ⟪k, n⟫) dn = (2π)^((d-1)/2) ‖k‖^((3-d)/2) r^((3-d)/2) J_{(d-3)/2}(‖k‖ r)`.
-/
theorem integral_toSphere_cexp_pos_mul_inner {d : ℕ} (hd : 2 ≤ d)
    {k : EuclideanSpace ℝ (Fin (d - 1))} (hk : k ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
        Complex.exp (Complex.I * ((r : ℂ) * (⟪k, (n : EuclideanSpace ℝ (Fin (d - 1)))⟫ : ℂ)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere =
      (((2 * π) ^ (((d : ℝ) - 1) / 2) * ‖k‖ ^ ((3 - (d : ℝ)) / 2) * r ^ ((3 - (d : ℝ)) / 2) *
        Real.besselJ (((d : ℝ) - 3) / 2) (‖k‖ * r) : ℝ) : ℂ) := by
  have hd1 : 1 ≤ d - 1 := by omega
  have hrk : r • k ≠ 0 := smul_ne_zero hr.ne' hk
  have hinner : ∀ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
      Complex.exp (Complex.I * ((r : ℂ) * (⟪k, (n : EuclideanSpace ℝ (Fin (d - 1)))⟫ : ℂ))) =
        Complex.exp (Complex.I * (⟪r • k, (n : EuclideanSpace ℝ (Fin (d - 1)))⟫ : ℂ)) := by
    intro n
    rw [inner_smul_left]
    simp only [conj_trivial, Complex.ofReal_mul]
  simp_rw [hinner]
  rw [MeasureTheory.integral_toSphere_cexp_pos_inner_all hd1 hrk]
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hnorm : ‖r • k‖ = ‖k‖ * r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
  rw [hcast, hnorm, show -(((d : ℝ) - 1 - 2) / 2) = (3 - (d : ℝ)) / 2 by ring,
    show ((d : ℝ) - 1 - 2) / 2 = ((d : ℝ) - 3) / 2 by ring,
    Real.mul_rpow (norm_nonneg k) hr.le]
  congr 1
  ring

end SphericalBesselIdentity

section FourierSliceIdentity

private lemma fourierFirst_conicalRadon_eq_setIntegral {d : ℕ} (f : 𝓓(upperHalfSpace d, ℝ))
    {R ymin ymax : ℝ} (hymin : 0 < ymin)
    (hsupp : tsupport f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) R ×ˢ Icc ymin ymax)
    (k : EuclideanSpace ℝ (Fin (d - 1))) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ =
      ∫ u : EuclideanSpace ℝ (Fin (d - 1)),
        ∫ s in Icc (ymin / Real.cos θ) (ymax / Real.cos θ),
          Complex.exp (-Complex.I * (⟪u, k⟫ : ℂ)) *
            (((s * Real.sin θ) ^ (d - 2) : ℝ) : ℂ) *
            ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
              (f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))),
                s * Real.cos θ) : ℂ)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let K_s : Set ℝ := Icc (ymin / Real.cos θ) (ymax / Real.cos θ)
  have hcos_pos : 0 < Real.cos θ := cos_pos_Ioo hθ
  obtain ⟨C_f, hC_f⟩ :=
    f.contDiff.continuous.bounded_above_of_compact_support f.hasCompactSupport
  rw [fourierFirst_def, MeasureTheory.fourierPhys_def]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [conicalRadon_def, smul_eq_mul]
  have hIoi_eq :
      (∫ s in Ioi (0 : ℝ), s ^ (-(0 : ℝ)) * (s * Real.sin θ) ^ (d - 2) *
        ∫ n : Metric.sphere (0 : E) 1,
          f (u + (s * Real.sin θ) • (n : E), s * Real.cos θ) ∂(volume : Measure E).toSphere) =
        ∫ s in K_s, (s * Real.sin θ) ^ (d - 2) *
          ∫ n : Metric.sphere (0 : E) 1,
            f (u + (s * Real.sin θ) • (n : E), s * Real.cos θ) ∂(volume : Measure E).toSphere := by
    have hsub : K_s ⊆ Ioi (0 : ℝ) := fun s hs ↦ lt_of_lt_of_le (div_pos hymin hcos_pos) hs.1
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub]
    · refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by simp
    · intro s hs
      have hzero : ∀ n : Metric.sphere (0 : E) 1,
          f (u + (s * Real.sin θ) • (n : E), s * Real.cos θ) = 0 := fun n ↦ by
        refine image_eq_zero_of_notMem_tsupport fun hm ↦ hs.2 ?_
        have hbox := (hsupp hm).2
        exact ⟨(div_le_iff₀ hcos_pos).mpr hbox.1, (le_div_iff₀ hcos_pos).mpr hbox.2⟩
      simp [hzero]
  rw [hIoi_eq]
  have hcont_sp : Continuous fun s : ℝ ↦ ∫ n : Metric.sphere (0 : E) 1,
      f (u + (s * Real.sin θ) • (n : E), s * Real.cos θ) ∂(volume : Measure E).toSphere := by
    refine continuous_of_dominated (bound := fun _ ↦ C_f) ?_ ?_ (integrable_const _) ?_
    · exact fun s ↦ (by fun_prop : Continuous fun n : Metric.sphere (0 : E) 1 ↦
        f (u + (s * Real.sin θ) • (n : E), s * Real.cos θ)).aestronglyMeasurable
    · exact fun s ↦ Eventually.of_forall fun n ↦ hC_f _
    · exact Eventually.of_forall fun n ↦ by fun_prop
  have hint_s : IntegrableOn (fun s : ℝ ↦ (s * Real.sin θ) ^ (d - 2) *
      ∫ n : Metric.sphere (0 : E) 1,
        f (u + (s * Real.sin θ) • (n : E), s * Real.cos θ) ∂(volume : Measure E).toSphere) K_s :=
    (((continuous_id.mul continuous_const).pow (d - 2)).mul hcont_sp).continuousOn
      |>.integrableOn_Icc
  rw [show ((∫ s in K_s, (s * Real.sin θ) ^ (d - 2) *
      ∫ n : Metric.sphere (0 : E) 1,
        f (u + (s * Real.sin θ) • (n : E), s * Real.cos θ)
          ∂(volume : Measure E).toSphere : ℝ) : ℂ) =
      Complex.ofRealCLM (∫ s in K_s, (s * Real.sin θ) ^ (d - 2) *
        ∫ n : Metric.sphere (0 : E) 1,
          f (u + (s * Real.sin θ) • (n : E), s * Real.cos θ)
            ∂(volume : Measure E).toSphere) from rfl,
    ← Complex.ofRealCLM.integral_comp_comm hint_s, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  have hint_n := integrable_conicalRadon_sphere f u s θ
  rw [Complex.ofRealCLM_apply, Complex.ofReal_mul,
    show ((∫ n : Metric.sphere (0 : E) 1,
        f (u + (s * Real.sin θ) • (n : E), s * Real.cos θ)
          ∂(volume : Measure E).toSphere : ℝ) : ℂ) =
      Complex.ofRealCLM (∫ n : Metric.sphere (0 : E) 1,
        f (u + (s * Real.sin θ) • (n : E), s * Real.cos θ)
          ∂(volume : Measure E).toSphere) from rfl,
    ← Complex.ofRealCLM.integral_comp_comm hint_n, ← mul_assoc]
  rfl

private lemma fourierslice_zero_outside_u {d : ℕ} {f : 𝓓(upperHalfSpace d, ℝ)}
    {R ymin ymax : ℝ} (hymin : 0 < ymin)
    (hsupp : tsupport f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) R ×ˢ Icc ymin ymax)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2))
    {u : EuclideanSpace ℝ (Fin (d - 1))}
    (hu : u ∉ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (R + ymax * Real.tan θ))
    {s : ℝ} (hs : s ∈ Icc (ymin / Real.cos θ) (ymax / Real.cos θ))
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
    f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ) = 0 := by
  have hcos_pos : 0 < Real.cos θ := cos_pos_Ioo hθ
  have hsin_pos : 0 < Real.sin θ := sin_pos_Ioo hθ
  have htan_pos : 0 < Real.tan θ := tan_pos_Ioo hθ
  have hs_pos : 0 < s := lt_of_lt_of_le (div_pos hymin hcos_pos) hs.1
  have hs_le : s * Real.sin θ ≤ ymax * Real.tan θ := by
    rw [show s * Real.sin θ = (s * Real.cos θ) * Real.tan θ by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hcos_pos).mp hs.2) htan_pos.le
  refine image_eq_zero_of_notMem_tsupport fun hm ↦ hu ?_
  have hbox := (hsupp hm).1
  rw [mem_closedBall_zero_iff] at hbox ⊢
  calc ‖u‖ = ‖u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))) -
          (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))‖ := by simp
    _ ≤ ‖u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))‖ +
          ‖(s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))‖ := norm_sub_le _ _
    _ = ‖u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))‖ + s * Real.sin θ := by
          rw [norm_smul, norm_eq_of_mem_sphere n, mul_one,
            Real.norm_of_nonneg (mul_nonneg hs_pos.le hsin_pos.le)]
    _ ≤ R + ymax * Real.tan θ := add_le_add hbox hs_le

/-- Eq. (2.3) (`eq:fs-0`, `cone.tex:584-592`): Fourier slice identity at order `p = 0` for `d ≥ 2`,
`f : 𝓓(upperHalfSpace d, ℝ)`, nonzero `k : EuclideanSpace ℝ (Fin (d - 1))`, and `θ ∈ (0, π / 2)`:
`(ℱ ℛ^{(0)} f)(k, θ) = (2π)^((d-1)/2) (tan(θ)^((d-1)/2) / cos θ) ‖k‖^((3-d)/2)
  (ℋ_{(d-3)/2} ℱ (y^((d-3)/2) f))(k, ‖k‖ tan θ)`. -/
theorem fourierslice_zero {d : ℕ} (hd : 2 ≤ d) (f : 𝓓(upperHalfSpace d, ℝ))
    {k : EuclideanSpace ℝ (Fin (d - 1))} (hk : k ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    fourierFirst (fun q ↦ (conicalRadon d 0 f q.1 q.2 : ℂ)) k θ =
      (((2 * π) ^ (((d : ℝ) - 1) / 2) * (Real.tan θ ^ (((d : ℝ) - 1) / 2) / Real.cos θ) *
        ‖k‖ ^ ((3 - (d : ℝ)) / 2) : ℝ) : ℂ) *
      hankelSecond d
        (fun p ↦ fourierFirst (fun q ↦ ((rpowMulTestFun (((d : ℝ) - 3) / 2) f q : ℝ) : ℂ))
          p.1 p.2)
        k (‖k‖ * Real.tan θ) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  obtain ⟨R, _, ymin, hymin, ymax, _, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Icc f
  let S_u : Set E := closedBall (0 : E) (R + ymax * Real.tan θ)
  let K_s : Set ℝ := Icc (ymin / Real.cos θ) (ymax / Real.cos θ)
  have hcos_pos : 0 < Real.cos θ := cos_pos_Ioo hθ
  have hsin_pos : 0 < Real.sin θ := sin_pos_Ioo hθ
  have htan_pos : 0 < Real.tan θ := tan_pos_Ioo hθ
  obtain ⟨C_f, hC_f⟩ :=
    f.contDiff.continuous.bounded_above_of_compact_support f.hasCompactSupport
  rw [fourierFirst_conicalRadon_eq_setIntegral f hymin hsupp k hθ]
  let Φ : E → ℝ → ℂ := fun u s ↦
    Complex.exp (-Complex.I * (⟪u, k⟫ : ℂ)) * (((s * Real.sin θ) ^ (d - 2) : ℝ) : ℂ) *
      ∫ n : Metric.sphere (0 : E) 1,
        (f (u + (s * Real.sin θ) • (n : E), s * Real.cos θ) : ℂ) ∂(volume : Measure E).toSphere
  have hΦ_cont : Continuous Φ.uncurry := by
    have hsp_cont : Continuous fun p : E × ℝ ↦ ∫ n : Metric.sphere (0 : E) 1,
        (f (p.1 + (p.2 * Real.sin θ) • (n : E), p.2 * Real.cos θ) : ℂ)
          ∂(volume : Measure E).toSphere := by
      refine continuous_of_dominated (bound := fun _ ↦ C_f) ?_ ?_ (integrable_const _) ?_
      · exact fun p ↦ (by fun_prop : Continuous fun n : Metric.sphere (0 : E) 1 ↦
          (f (p.1 + (p.2 * Real.sin θ) • (n : E), p.2 * Real.cos θ) : ℂ)).aestronglyMeasurable
      · exact fun p ↦ Eventually.of_forall fun n ↦ by simpa using hC_f _
      · exact Eventually.of_forall fun n ↦ by fun_prop
    have hexp : Continuous fun p : E × ℝ ↦ Complex.exp (-Complex.I * (⟪p.1, k⟫ : ℂ)) := by fun_prop
    have hpow : Continuous fun p : E × ℝ ↦ (((p.2 * Real.sin θ) ^ (d - 2) : ℝ) : ℂ) := by
      fun_prop
    exact (hexp.mul hpow).mul hsp_cont
  have hΦ_int : Integrable Φ.uncurry (volume.prod (volume.restrict K_s)) := by
    have hcomp : IntegrableOn Φ.uncurry (S_u ×ˢ K_s) :=
      hΦ_cont.continuousOn.integrableOn_compact ((isCompact_closedBall 0 _).prod isCompact_Icc)
    have huniv : IntegrableOn Φ.uncurry (univ ×ˢ K_s) := by
      refine hcomp.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc) fun p hp ↦ ?_
      have hzero : ∀ n : Metric.sphere (0 : E) 1,
          f (p.1 + (p.2 * Real.sin θ) • (n : E), p.2 * Real.cos θ) = 0 := fun n ↦
        fourierslice_zero_outside_u hymin hsupp hθ (fun hm ↦ hp.2 ⟨hm, hp.1.2⟩) hp.1.2 n
      dsimp only [Function.uncurry, Φ]
      simp_rw [hzero]
      simp
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ] at huniv
  have hswap1 : (∫ u : E, ∫ s in K_s, Φ u s) = ∫ s in K_s, ∫ u : E, Φ u s :=
    integral_integral_swap hΦ_int
  change (∫ u : E, ∫ s in K_s, Φ u s) = _ at *
  rw [hswap1]
  have hs_eval : ∀ s ∈ K_s, (∫ u : E, Φ u s) =
      (((2 * π) ^ (((d : ℝ) - 1) / 2) * ‖k‖ ^ ((3 - (d : ℝ)) / 2) *
        (s * Real.sin θ) ^ (((d : ℝ) - 1) / 2) *
        Real.besselJ (((d : ℝ) - 3) / 2) (‖k‖ * (s * Real.sin θ)) : ℝ) : ℂ) *
      fourierFirst (fun q ↦ (f q : ℂ)) k (s * Real.cos θ) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (div_pos hymin hcos_pos) hs.1
    let Ψ : E → Metric.sphere (0 : E) 1 → ℂ := fun u n ↦
      Complex.exp (-Complex.I * (⟪u, k⟫ : ℂ)) *
        (f (u + (s * Real.sin θ) • (n : E), s * Real.cos θ) : ℂ)
    have hΨ_cont : Continuous Ψ.uncurry := by fun_prop
    have hΨ_int : Integrable Ψ.uncurry (volume.prod (volume : Measure E).toSphere) := by
      have hcomp : IntegrableOn Ψ.uncurry (S_u ×ˢ (univ : Set (Metric.sphere (0 : E) 1)))
          (volume.prod (volume : Measure E).toSphere) :=
        hΨ_cont.continuousOn.integrableOn_compact ((isCompact_closedBall 0 _).prod isCompact_univ)
      have huniv : IntegrableOn Ψ.uncurry (univ : Set (E × Metric.sphere (0 : E) 1))
          (volume.prod (volume : Measure E).toSphere) := by
        refine hcomp.of_forall_sdiff_eq_zero MeasurableSet.univ fun p hp ↦ ?_
        have hnot : p.1 ∉ S_u := fun hm ↦ hp.2 ⟨hm, mem_univ _⟩
        have hz := fourierslice_zero_outside_u hymin hsupp hθ hnot hs p.2
        dsimp only [Function.uncurry, Ψ]
        rw [hz]
        simp
      rwa [integrableOn_univ] at huniv
    have hu_rew : (fun u : E ↦ Φ u s) = fun u : E ↦
        (((s * Real.sin θ) ^ (d - 2) : ℝ) : ℂ) * ∫ n : Metric.sphere (0 : E) 1, Ψ u n
          ∂(volume : Measure E).toSphere := by
      ext u
      dsimp only [Φ, Ψ]
      rw [integral_const_mul]
      ring
    rw [hu_rew, integral_const_mul, integral_integral_swap hΨ_int]
    have hinner : ∀ n : Metric.sphere (0 : E) 1, (∫ u : E, Ψ u n) =
        Complex.exp (Complex.I * (((s * Real.sin θ : ℝ) : ℂ) * (⟪k, (n : E)⟫ : ℂ))) *
          fourierFirst (fun q ↦ (f q : ℂ)) k (s * Real.cos θ) := by
      intro n
      have htr := MeasureTheory.fourierPhys_translate
        (fun x : E ↦ (f (x, s * Real.cos θ) : ℂ)) ((s * Real.sin θ) • (n : E)) k
      have hlhs : (∫ u : E, Ψ u n) =
          MeasureTheory.fourierPhys (fun x : E ↦ (f (x + (s * Real.sin θ) • (n : E),
            s * Real.cos θ) : ℂ)) k := by
        rw [MeasureTheory.fourierPhys_def]
        rfl
      rw [hlhs, htr, inner_smul_left, real_inner_comm, fourierFirst_def]
      congr 1
      simp only [conj_trivial, Complex.ofReal_mul]
    simp_rw [hinner, integral_mul_const,
      integral_toSphere_cexp_pos_mul_inner hd hk (mul_pos hs_pos hsin_pos)]
    have hr_pos : 0 < s * Real.sin θ := mul_pos hs_pos hsin_pos
    have hcast_d : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub hd]; norm_num
    have hpow_r : (s * Real.sin θ) ^ (d - 2) * (s * Real.sin θ) ^ ((3 - (d : ℝ)) / 2) =
        (s * Real.sin θ) ^ (((d : ℝ) - 1) / 2) := by
      rw [← Real.rpow_natCast, hcast_d, ← Real.rpow_add hr_pos]
      congr 1
      ring
    rw [← mul_assoc]
    congr 1
    simp only [← Complex.ofReal_mul]
    congr 1
    calc (s * Real.sin θ) ^ (d - 2) *
          ((2 * π) ^ (((d : ℝ) - 1) / 2) * ‖k‖ ^ ((3 - (d : ℝ)) / 2) *
            (s * Real.sin θ) ^ ((3 - (d : ℝ)) / 2) *
            Real.besselJ (((d : ℝ) - 3) / 2) (‖k‖ * (s * Real.sin θ)))
        = (2 * π) ^ (((d : ℝ) - 1) / 2) * ‖k‖ ^ ((3 - (d : ℝ)) / 2) *
            ((s * Real.sin θ) ^ (d - 2) * (s * Real.sin θ) ^ ((3 - (d : ℝ)) / 2)) *
            Real.besselJ (((d : ℝ) - 3) / 2) (‖k‖ * (s * Real.sin θ)) := by ring
      _ = (2 * π) ^ (((d : ℝ) - 1) / 2) * ‖k‖ ^ ((3 - (d : ℝ)) / 2) *
            (s * Real.sin θ) ^ (((d : ℝ) - 1) / 2) *
            Real.besselJ (((d : ℝ) - 3) / 2) (‖k‖ * (s * Real.sin θ)) := by rw [hpow_r]
  rw [setIntegral_congr_fun measurableSet_Icc hs_eval]
  have hsub_Ioi : K_s ⊆ Ioi (0 : ℝ) := fun s hs ↦ lt_of_lt_of_le (div_pos hymin hcos_pos) hs.1
  let G : ℝ → ℂ := fun y ↦
    (Real.besselJ (((d : ℝ) - 3) / 2) (y * (‖k‖ * Real.tan θ)) : ℂ) *
      fourierFirst (fun q ↦ ((rpowMulTestFun (((d : ℝ) - 3) / 2) f q : ℝ) : ℂ)) k y * (y : ℂ)
  let c : ℝ := (2 * π) ^ (((d : ℝ) - 1) / 2) * Real.tan θ ^ (((d : ℝ) - 1) / 2) *
    ‖k‖ ^ ((3 - (d : ℝ)) / 2)
  have hK_eq_Ioi :
      (∫ s in K_s,
        (((2 * π) ^ (((d : ℝ) - 1) / 2) * ‖k‖ ^ ((3 - (d : ℝ)) / 2) *
          (s * Real.sin θ) ^ (((d : ℝ) - 1) / 2) *
          Real.besselJ (((d : ℝ) - 3) / 2) (‖k‖ * (s * Real.sin θ)) : ℝ) : ℂ) *
        fourierFirst (fun q ↦ (f q : ℂ)) k (s * Real.cos θ)) =
      (c : ℂ) * ∫ s in Ioi (0 : ℝ), G (Real.cos θ * s) := by
    have hcongr_K :
        (∫ s in K_s,
          (((2 * π) ^ (((d : ℝ) - 1) / 2) * ‖k‖ ^ ((3 - (d : ℝ)) / 2) *
            (s * Real.sin θ) ^ (((d : ℝ) - 1) / 2) *
            Real.besselJ (((d : ℝ) - 3) / 2) (‖k‖ * (s * Real.sin θ)) : ℝ) : ℂ) *
          fourierFirst (fun q ↦ (f q : ℂ)) k (s * Real.cos θ)) =
        ∫ s in K_s, (c : ℂ) * G (Real.cos θ * s) := by
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      have hs_pos : 0 < s := lt_of_lt_of_le (div_pos hymin hcos_pos) hs.1
      have hy_pos : 0 < Real.cos θ * s := mul_pos hcos_pos hs_pos
      have hssin : s * Real.sin θ = (Real.cos θ * s) * Real.tan θ := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']
      have hrpow_y : (s * Real.sin θ) ^ (((d : ℝ) - 1) / 2) =
          Real.tan θ ^ (((d : ℝ) - 1) / 2) *
            ((Real.cos θ * s) ^ (((d : ℝ) - 3) / 2) * (Real.cos θ * s)) := by
        rw [hssin, Real.mul_rpow hy_pos.le htan_pos.le, mul_comm ((Real.cos θ * s) ^ _)]
        congr 1
        rw [← Real.rpow_add_one hy_pos.ne']
        congr 1
        ring
      have hfour_y : fourierFirst (fun q ↦ ((rpowMulTestFun (((d : ℝ) - 3) / 2) f q : ℝ) : ℂ))
            k (Real.cos θ * s) =
          (((Real.cos θ * s) ^ (((d : ℝ) - 3) / 2) : ℝ) : ℂ) *
            fourierFirst (fun q ↦ (f q : ℂ)) k (Real.cos θ * s) := by
        rw [fourierFirst_def, fourierFirst_def, MeasureTheory.fourierPhys_def,
          MeasureTheory.fourierPhys_def, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [rpowMulTestFun_apply]
        push_cast
        ring
      dsimp only [G, c]
      rw [mul_comm s (Real.cos θ), hfour_y, hrpow_y, hssin,
        show ‖k‖ * (Real.cos θ * s * Real.tan θ) = Real.cos θ * s * (‖k‖ * Real.tan θ) by ring]
      push_cast
      ring
    rw [hcongr_K, integral_const_mul]
    congr 1
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub_Ioi fun s hs ↦ ?_
    have hzero_rpow :
        fourierFirst (fun q ↦ ((rpowMulTestFun (((d : ℝ) - 3) / 2) f q : ℝ) : ℂ))
          k (Real.cos θ * s) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hm ↦ hs.2 ?_
      have hsupp' : tsupport (rpowMulTestFun (((d : ℝ) - 3) / 2) f) ⊆
          closedBall (0 : E) R ×ˢ Icc ymin ymax :=
        (tsupport_rpowMulTestFun_subset _ f).trans hsupp
      have hbox := tsupport_fourierFirst_testFun_subset hsupp' k hm
      exact ⟨(div_le_iff₀ hcos_pos).mpr (by linarith [hbox.1]),
        (le_div_iff₀ hcos_pos).mpr (by linarith [hbox.2])⟩
    dsimp only [G]
    rw [hzero_rpow]
    simp
  have hG_hankel :
      (∫ y in Ioi (0 : ℝ), G y) =
        hankelSecond d
          (fun p ↦ fourierFirst
            (fun q ↦ ((rpowMulTestFun (((d : ℝ) - 3) / 2) f q : ℝ) : ℂ)) p.1 p.2)
          k (‖k‖ * Real.tan θ) := by
    rw [hankelSecond_def, MeasureTheory.unweightedHankel_def]
  rw [hK_eq_Ioi, integral_comp_mul_left_Ioi G 0 hcos_pos, mul_zero, Complex.real_smul,
    hG_hankel, ← mul_assoc]
  congr 1
  dsimp only [c]
  push_cast
  ring

/-- Theorem 1.3, Eq. (1.5) (`thm:fourierslice`, `eq:fourierslice`, `cone.tex:384-404`): Fourier
slice identity for the conical Radon transform. For `d ≥ 2`, `p : ℝ`, `f : 𝓓(upperHalfSpace d, ℝ)`,
nonzero `k : EuclideanSpace ℝ (Fin (d - 1))` (repairing the printed `ℝ` typo at `cone.tex:386` and
excluding the `k = 0` singularity), and `θ ∈ (0, π / 2)`,
`(ℋ_{(d-3)/2} ℱ (y^((d-3)/2 - p) f))(k, ‖k‖ tan θ) =
  (2π)^((1-d)/2) (cos(θ)^(1-p) / tan(θ)^((d-1)/2)) ‖k‖^((d-3)/2) (ℱ ℛ^{(p)} f)(k, θ)`. -/
theorem fourierslice {d : ℕ} (hd : 2 ≤ d) (p : ℝ) (f : 𝓓(upperHalfSpace d, ℝ))
    {k : EuclideanSpace ℝ (Fin (d - 1))} (hk : k ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    hankelSecond d
        (fun q ↦ fourierFirst
          (fun r ↦ ((rpowMulTestFun (((d : ℝ) - 3) / 2 - p) f r : ℝ) : ℂ)) q.1 q.2)
        k (‖k‖ * Real.tan θ) =
      (((2 * π) ^ ((1 - (d : ℝ)) / 2) *
        (Real.cos θ ^ (1 - p) / Real.tan θ ^ (((d : ℝ) - 1) / 2)) *
        ‖k‖ ^ (((d : ℝ) - 3) / 2) : ℝ) : ℂ) *
      fourierFirst (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) k θ := by
  have hcos_pos : 0 < Real.cos θ := cos_pos_Ioo hθ
  have htan_pos : 0 < Real.tan θ := tan_pos_Ioo hθ
  have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hfour_p :
      fourierFirst (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) k θ =
        ((Real.cos θ ^ p : ℝ) : ℂ) *
          fourierFirst (fun q ↦ (conicalRadon d 0 (rpowMulTestFun (-p) f) q.1 q.2 : ℂ))
            k θ := by
    rw [fourierFirst_def, fourierFirst_def, MeasureTheory.fourierPhys_def,
      MeasureTheory.fourierPhys_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [conicalRadon_eq_cos_rpow_mul hd p f u hθ]
    push_cast
    ring
  have hfs := fourierslice_zero hd (rpowMulTestFun (-p) f) hk hθ
  have hrpow_comp : rpowMulTestFun (((d : ℝ) - 3) / 2) (rpowMulTestFun (-p) f) =
      rpowMulTestFun (((d : ℝ) - 3) / 2 - p) f := by
    rw [rpowMulTestFun_rpowMulTestFun]
    ring_nf
  rw [hrpow_comp] at hfs
  rw [hfour_p, hfs, ← mul_assoc, ← mul_assoc]
  have hcoeff :
      (((2 * π) ^ ((1 - (d : ℝ)) / 2) *
        (Real.cos θ ^ (1 - p) / Real.tan θ ^ (((d : ℝ) - 1) / 2)) *
        ‖k‖ ^ (((d : ℝ) - 3) / 2) : ℝ) : ℂ) *
      ((Real.cos θ ^ p : ℝ) : ℂ) *
      (((2 * π) ^ (((d : ℝ) - 1) / 2) * (Real.tan θ ^ (((d : ℝ) - 1) / 2) / Real.cos θ) *
        ‖k‖ ^ ((3 - (d : ℝ)) / 2) : ℝ) : ℂ) = 1 := by
    simp only [← Complex.ofReal_mul]
    congr 1
    have h1 : (2 * π) ^ ((1 - (d : ℝ)) / 2) * (2 * π) ^ (((d : ℝ) - 1) / 2) = 1 := by
      rw [← Real.rpow_add h2pi_pos, show (1 - (d : ℝ)) / 2 + ((d : ℝ) - 1) / 2 = 0 by ring,
        Real.rpow_zero]
    have h2 : ‖k‖ ^ (((d : ℝ) - 3) / 2) * ‖k‖ ^ ((3 - (d : ℝ)) / 2) = 1 := by
      rw [← Real.rpow_add hk_pos, show ((d : ℝ) - 3) / 2 + (3 - (d : ℝ)) / 2 = 0 by ring,
        Real.rpow_zero]
    have h3 : Real.cos θ ^ (1 - p) * Real.cos θ ^ p / Real.cos θ = 1 := by
      rw [← Real.rpow_add hcos_pos, show (1 - p) + p = 1 by ring, Real.rpow_one,
        div_self hcos_pos.ne']
    have h4 : Real.tan θ ^ (((d : ℝ) - 1) / 2) / Real.tan θ ^ (((d : ℝ) - 1) / 2) = 1 :=
      div_self (Real.rpow_pos_of_pos htan_pos _).ne'
    calc _ = ((2 * π) ^ ((1 - (d : ℝ)) / 2) * (2 * π) ^ (((d : ℝ) - 1) / 2)) *
            (‖k‖ ^ (((d : ℝ) - 3) / 2) * ‖k‖ ^ ((3 - (d : ℝ)) / 2)) *
            (Real.cos θ ^ (1 - p) * Real.cos θ ^ p / Real.cos θ) *
            (Real.tan θ ^ (((d : ℝ) - 1) / 2) / Real.tan θ ^ (((d : ℝ) - 1) / 2)) := by ring
      _ = 1 := by rw [h1, h2, h3, h4]; ring
  rw [hcoeff, one_mul]

end FourierSliceIdentity

section SliceIntegrabilityAndRiesz

/-- For `d ≥ 2`, `k ↦ (1 + ‖k‖) ^ (-d)` is Lebesgue integrable on `ℝ^{d - 1}`. -/
theorem integrable_one_add_norm_rpow_neg {d : ℕ} (hd : 2 ≤ d) :
    Integrable
      (fun k : EuclideanSpace ℝ (Fin (d - 1)) ↦ (1 + ‖k‖) ^ (-(d : ℝ))) volume := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have hne : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := inferInstance
  have hcont : Continuous fun k : E ↦ (1 + ‖k‖) ^ (-(d : ℝ)) := by
    refine Continuous.rpow_const (continuous_const.add continuous_norm) fun k ↦ Or.inl ?_
    linarith [norm_nonneg k]
  have hshift : IntegrableOn (fun r : ℝ ↦ (1 + r) ^ (-2 : ℝ)) (Ioi (0 : ℝ)) := by
    have hIoi1 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    have hmp : MeasurePreserving (fun r : ℝ ↦ 1 + r) volume volume := by
      simpa only [add_comm] using measurePreserving_add_left volume (1 : ℝ)
    have hpre : (fun r : ℝ ↦ 1 + r) ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) := by ext r; simp [mem_Ioi]
    have h := (hmp.integrableOn_comp_preimage
      (Homeomorph.addLeft (1 : ℝ)).measurableEmbedding).mpr hIoi1
    rwa [hpre] at h
  have hlint_r : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((1 + r) ^ (-2 : ℝ))) < ⊤ := by
    refine (hasFiniteIntegral_iff_ofReal ?_).mp hshift.hasFiniteIntegral
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    exact Real.rpow_nonneg (by linarith) _
  have hm : Measurable fun k : E ↦ ENNReal.ofReal ((1 + ‖k‖) ^ (-(d : ℝ))) :=
    hcont.measurable.ennreal_ofReal
  have hfin : (∫⁻ k : E, ENNReal.ofReal ((1 + ‖k‖) ^ (-(d : ℝ)))) < ⊤ := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hm, finrank_euclideanSpace_fin]
    have hdim : d - 1 - 1 = d - 2 := by omega
    rw [hdim]
    have hmono : ∀ u : Metric.sphere (0 : E) 1,
        (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d - 2)) * ENNReal.ofReal ((1 + ‖r • (u : E)‖) ^ (-(d : ℝ)))) ≤
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((1 + r) ^ (-2 : ℝ)) := fun u ↦ by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      have hr1 : 0 < 1 + r := by linarith
      have hnorm : ‖r • (u : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
      rw [hnorm, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcast_d2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub hd]; norm_num
      have hpow_le : r ^ (d - 2) ≤ (1 + r) ^ ((d : ℝ) - 2) := by
        rw [← hcast_d2, Real.rpow_natCast]
        exact pow_le_pow_left₀ hr.le (by linarith) _
      calc r ^ (d - 2) * (1 + r) ^ (-(d : ℝ))
          ≤ (1 + r) ^ ((d : ℝ) - 2) * (1 + r) ^ (-(d : ℝ)) := by gcongr
        _ = (1 + r) ^ (-2 : ℝ) := by rw [← Real.rpow_add hr1]; congr 1; ring
    refine (lintegral_mono hmono).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hlint_r (measure_lt_top _ _)
  refine ⟨hcont.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ?_).mpr hfin⟩
  exact Eventually.of_forall fun k ↦ Real.rpow_nonneg (by linarith [norm_nonneg k]) _

/-- For `d ≥ 2`, `θ ∈ (0, π / 2)`, and `α ≥ 0`, the weighted slice Fourier norm
`k ↦ ‖k‖ ^ α * ‖(ℱ ℛ^{(p)} f)(k, θ)‖` is integrable on `ℝ^{d - 1}`. -/
theorem integrable_norm_rpow_mul_fourierFirst_conicalRadon {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2))
    {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun k : EuclideanSpace ℝ (Fin (d - 1)) ↦
      ‖k‖ ^ α * ‖fourierFirst (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) k θ‖)
      volume := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let g : E → ℂ := fun u ↦ (conicalRadon d p f u θ : ℂ)
  have hg_smooth : ContDiff ℝ ∞ g :=
    Complex.ofRealCLM.contDiff.comp (contDiff_conicalRadon_left d p f hθ)
  have hg_supp : HasCompactSupport g :=
    (hasCompactSupport_conicalRadon_left p f hθ).comp_left Complex.ofReal_zero
  have hg_int : Integrable g volume :=
    hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp
  have hFg_cont : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg_int
  have hpow_cont : Continuous fun k : E ↦ ‖k‖ ^ α :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hα
  have hmeas : AEStronglyMeasurable
      (fun k : E ↦ ‖k‖ ^ α * ‖𝓕 g ((2 * π)⁻¹ • k)‖) volume :=
    (hpow_cont.mul (hFg_cont.comp (continuous_id.const_smul ((2 * π)⁻¹ : ℝ))).norm)
      |>.aestronglyMeasurable
  let N : ℕ := Nat.ceil α + d
  obtain ⟨C, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hg_smooth hg_supp N
  let C₁ : ℝ := (2 * π) ^ N * max C 0
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hint_F : Integrable (fun k : E ↦ ‖k‖ ^ α * ‖𝓕 g ((2 * π)⁻¹ • k)‖) volume := by
    refine (integrable_one_add_norm_rpow_neg hd |>.const_mul C₁).mono' hmeas
      (Eventually.of_forall fun k ↦ ?_)
    have hk1_pos : 0 < 1 + ‖k‖ := by linarith [norm_nonneg k]
    have hnorm_nn : 0 ≤ ‖k‖ ^ α * ‖𝓕 g ((2 * π)⁻¹ • k)‖ :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg k) _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hnorm_nn]
    have hscale : 1 + ‖k‖ ≤ (2 * π) * (1 + ‖(2 * π)⁻¹ • k‖) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi_pos.le), mul_add, mul_one,
        ← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul]
      linarith [Real.two_le_pi]
    have hN_bd : (1 + ‖k‖) ^ N * ‖𝓕 g ((2 * π)⁻¹ • k)‖ ≤ C₁ := by
      calc (1 + ‖k‖) ^ N * ‖𝓕 g ((2 * π)⁻¹ • k)‖
          ≤ ((2 * π) * (1 + ‖(2 * π)⁻¹ • k‖)) ^ N * ‖𝓕 g ((2 * π)⁻¹ • k)‖ := by gcongr
        _ = (2 * π) ^ N * ((1 + ‖(2 * π)⁻¹ • k‖) ^ N * ‖𝓕 g ((2 * π)⁻¹ • k)‖) := by
            rw [mul_pow, mul_assoc]
        _ ≤ (2 * π) ^ N * max C 0 := by gcongr; exact (hC ((2 * π)⁻¹ • k)).trans (le_max_left _ _)
    have hα_N : α - (N : ℝ) ≤ -(d : ℝ) := by
      have hceil : α ≤ (Nat.ceil α : ℝ) := Nat.le_ceil α
      have hN_cast : (N : ℝ) = (Nat.ceil α : ℝ) + (d : ℝ) := by push_cast [N]; rfl
      linarith
    have hk1_ge : (1 : ℝ) ≤ 1 + ‖k‖ := by linarith [norm_nonneg k]
    have hk_pow : ‖k‖ ^ α ≤ (1 + ‖k‖) ^ (-(d : ℝ)) * (1 + ‖k‖) ^ N := by
      calc ‖k‖ ^ α ≤ (1 + ‖k‖) ^ α := Real.rpow_le_rpow (norm_nonneg k) (by linarith) hα
        _ = (1 + ‖k‖) ^ (α - (N : ℝ)) * (1 + ‖k‖) ^ (N : ℝ) := by
            rw [← Real.rpow_add hk1_pos, sub_add_cancel]
        _ ≤ (1 + ‖k‖) ^ (-(d : ℝ)) * (1 + ‖k‖) ^ (N : ℝ) := by gcongr
        _ = (1 + ‖k‖) ^ (-(d : ℝ)) * (1 + ‖k‖) ^ N := by rw [Real.rpow_natCast]
    calc ‖k‖ ^ α * ‖𝓕 g ((2 * π)⁻¹ • k)‖
        ≤ ((1 + ‖k‖) ^ (-(d : ℝ)) * (1 + ‖k‖) ^ N) * ‖𝓕 g ((2 * π)⁻¹ • k)‖ := by gcongr
      _ = (1 + ‖k‖) ^ (-(d : ℝ)) * ((1 + ‖k‖) ^ N * ‖𝓕 g ((2 * π)⁻¹ • k)‖) := by ring
      _ ≤ (1 + ‖k‖) ^ (-(d : ℝ)) * C₁ := by gcongr
      _ = C₁ * (1 + ‖k‖) ^ (-(d : ℝ)) := by ring
  refine hint_F.congr (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [fourierFirst_def, MeasureTheory.fourierPhys_eq_fourier]

/-- For `d ≥ 2` and `θ ∈ (0, π / 2)`, the spatial slice Fourier transform
`k ↦ (ℱ ℛ^{(p)} f)(k, θ)` is integrable on `ℝ^{d - 1}`. -/
theorem integrable_fourierFirst_conicalRadon {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    Integrable (fun k : EuclideanSpace ℝ (Fin (d - 1)) ↦
      fourierFirst (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) k θ) volume := by
  have hnorm := integrable_norm_rpow_mul_fourierFirst_conicalRadon hd p f hθ le_rfl
  simp only [Real.rpow_zero, one_mul] at hnorm
  have hg_int : Integrable (fun u : EuclideanSpace ℝ (Fin (d - 1)) ↦
      (conicalRadon d p f u θ : ℂ)) volume :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_conicalRadon_left d p f hθ)).continuous
      |>.integrable_of_hasCompactSupport
      ((hasCompactSupport_conicalRadon_left p f hθ).comp_left Complex.ofReal_zero)
  have hcont : Continuous fun k : EuclideanSpace ℝ (Fin (d - 1)) ↦
      fourierFirst (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) k θ := by
    have heq : (fun k : EuclideanSpace ℝ (Fin (d - 1)) ↦
        fourierFirst (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) k θ) =
        fun k ↦ 𝓕 (fun u ↦ (conicalRadon d p f u θ : ℂ)) ((2 * π)⁻¹ • k) := by
      ext k
      rw [fourierFirst_def, MeasureTheory.fourierPhys_eq_fourier]
    rw [heq]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg_int).comp (continuous_id.const_smul ((2 * π)⁻¹ : ℝ))
  exact (integrable_norm_iff hcont.aestronglyMeasurable).mp hnorm

/-- Convergent Fourier-integral expression for the first-variable Riesz potential
`ℐ^{(1 - d)} ℛ^{(p)} f`. -/
theorem rieszFirst_conicalRadon_eq_integral {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) (u : EuclideanSpace ℝ (Fin (d - 1))) (θ : ℝ) :
    rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) u θ =
      (((2 * π) ^ (1 - (d : ℝ)) : ℝ) : ℂ) *
        ∫ k : EuclideanSpace ℝ (Fin (d - 1)),
          Complex.exp (Complex.I * (⟪u, k⟫ : ℂ)) *
            ((‖k‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) *
            fourierFirst (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) k θ := by
  rw [rieszFirst_def, MeasureTheory.rieszNegOrder_eq_fourierPhys_integral,
    finrank_euclideanSpace_fin]
  have hcast : -((d - 1 : ℕ) : ℝ) = 1 - (d : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  rw [hcast, Complex.real_smul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, fourierFirst_def, mul_assoc]

/-- Radial-weight reduction for `ℐ^{(1 - d)} ℛ^{(p)} f`: for `d ≥ 2` and `θ ∈ (0, π / 2)`,
`ℐ^{(1 - d)} ℛ^{(p)} f (u, θ) = cos(θ) ^ p * ℐ^{(1 - d)} ℛ^{(0)} (y ^ (-p) f) (u, θ)`. -/
theorem rieszFirst_conicalRadon_eq_cos_rpow_mul {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) (u : EuclideanSpace ℝ (Fin (d - 1))) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) u θ =
      ((Real.cos θ ^ p : ℝ) : ℂ) *
        rieszFirst d (fun q ↦ (conicalRadon d 0 (rpowMulTestFun (-p) f) q.1 q.2 : ℂ)) u θ := by
  have hslice : rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) u θ =
      rieszFirst d (fun q ↦ ((Real.cos θ ^ p : ℝ) : ℂ) *
        (conicalRadon d 0 (rpowMulTestFun (-p) f) q.1 θ : ℂ)) u θ := by
    rw [rieszFirst_def, rieszFirst_def]
    congr 1
    ext v
    rw [conicalRadon_eq_cos_rpow_mul hd p f v hθ, Complex.ofReal_mul]
  have hsame : rieszFirst d (fun q ↦ (conicalRadon d 0 (rpowMulTestFun (-p) f) q.1 θ : ℂ)) u θ =
      rieszFirst d (fun q ↦ (conicalRadon d 0 (rpowMulTestFun (-p) f) q.1 q.2 : ℂ)) u θ := by
    rw [rieszFirst_def, rieszFirst_def]
  rw [hslice, rieszFirst_const_mul, hsame]

/-- For any real-valued function `g : ℝ^{d - 1} × ℝ → ℝ`, the Riesz potential `rieszFirst d` of
`(g · : ℂ)` has zero imaginary part everywhere. -/
theorem rieszFirst_real_im_eq_zero (d : ℕ)
    (g : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin (d - 1))) (θ : ℝ) :
    (rieszFirst d (fun q ↦ (g q : ℂ)) u θ).im = 0 := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  rw [rieszFirst_def, MeasureTheory.rieszNegOrder_eq_fourierPhys_integral, Complex.real_smul]
  refine Complex.conj_eq_iff_im.mp ?_
  rw [map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  have hconj_fourier : ∀ k : E,
      (starRingEnd ℂ) (MeasureTheory.fourierPhys (fun v : E ↦ (g (v, θ) : ℂ)) k) =
        MeasureTheory.fourierPhys (fun v : E ↦ (g (v, θ) : ℂ)) (-k) := by
    intro k
    rw [MeasureTheory.fourierPhys_def, MeasureTheory.fourierPhys_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only [smul_eq_mul]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [inner_neg_right]
  let Φ : E → ℂ := fun k ↦
    Complex.exp (Complex.I * (⟪u, k⟫ : ℂ)) •
      (((‖k‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) •
        MeasureTheory.fourierPhys (fun v : E ↦ (g (v, θ) : ℂ)) k)
  have hΦ_conj : ∀ k : E, (starRingEnd ℂ) (Φ k) = Φ (-k) := by
    intro k
    dsimp only [Φ, smul_eq_mul]
    rw [map_mul, map_mul, Complex.conj_ofReal, hconj_fourier, ← Complex.exp_conj, norm_neg]
    congr 2
    simp [inner_neg_right]
  change (∫ k : E, (starRingEnd ℂ) (Φ k)) = ∫ k : E, Φ k
  simp_rw [hΦ_conj]
  exact integral_neg_eq_self Φ volume

/-- For any real test function `f : 𝓓(upperHalfSpace d, ℝ)`, `ℐ^{(1 - d)} ℛ^{(p)} f` is
real-valued (`im = 0`). -/
theorem rieszFirst_conicalRadon_im_eq_zero (d : ℕ) (p : ℝ) (f : 𝓓(upperHalfSpace d, ℝ))
    (u : EuclideanSpace ℝ (Fin (d - 1))) (θ : ℝ) :
    (rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) u θ).im = 0 :=
  rieszFirst_real_im_eq_zero d (fun q ↦ conicalRadon d p f q.1 q.2) u θ

end SliceIntegrabilityAndRiesz

end Papers.arxiv_1310_0239
