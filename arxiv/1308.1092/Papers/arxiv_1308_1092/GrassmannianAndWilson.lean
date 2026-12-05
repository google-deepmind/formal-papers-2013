module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott T Alsid, Mario A Serna, "Unifying
   Geometrical Representations of Gauge Theory", arXiv:1308.1092 (v1),
   https://arxiv.org/abs/1308.1092, DOI: https://doi.org/10.1007/s10701-014-9841-x. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1308_1092.Defs
public import TauCeti.Analysis.Green.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rectangular Wilson Loops and Five-Dimensional Kaluza–Klein Geometry

Formalizes the foundational abelian Wilson-loop and Kaluza–Klein identities of Section 2 and
Section 2.1 of Alsid and Serna (2015), *Unifying Geometrical Representations of Gauge Theory*
(`arXiv:1308.1092v1`), proved under standard Lean axioms. (Sections 2.2 and 2.4 on the
Grassmannian school and hidden time dependence of electric fields are formalized in
`GrassmannianSchool.lean`.)

## Main declarations

- `rectWilsonLoop`, `greenOneForm_eq_pair`, `greenCurl_eq_abelianFieldStrength`,
  `rectWilsonLoop_eq_double_integral`, `rectWilsonLoop_div_area_eq_avg_fieldStrength`,
  `rectWilsonLoop_div_area_of_const_fieldStrength`, `tendsto_rectWilsonLoop_div_area`: oriented
  rectangular Wilson loops, Green's theorem on axis-aligned rectangles, exactness for constant
  field strength, and the infinitesimal area-ratio limit (Eq. (1), `\label{sec2}`, `\label{Bmag}`).
- `spatialXYWilsonLoop`, `spatiotemporalTXWilsonLoop`, `tendsto_spatialXYWilsonLoop_div_area`,
  `tendsto_spatiotemporalTXWilsonLoop_div_area`: 4D spatial `xy`-slice and spatiotemporal
  `tx`-slice Wilson loop area-ratio limits recovering magnetic and electric field components
  (`\label{magdisk}`, `\label{elecdisk}`).
- `dotProduct_kaluzaKleinMetric_mulVec`, `dotProduct_kaluzaKleinDilatonMetric_mulVec`,
  `isSymm_kaluzaKleinMetric_iff`, `det_kaluzaKleinMetric`, `det_kaluzaKleinDilatonMetric`,
  `kkGaugeCoordShift`, `pullback_kaluzaKleinMetric_kkGaugeCoordShift`, `kkFourierMode`,
  `kkFourierMode_periodic`, `neg_deriv_deriv_kkFourierMode`, `kaluzaKleinMassSq_pos_iff`,
  `one_div_sq_le_kaluzaKleinMassSq`: 5D Kaluza–Klein line element (Eq. (2)), dilaton quadratic
  form, determinant identities, fifth-coordinate gauge shift, and Fourier mass spectrum
  (`\label{Sec2.1}`).

## Source correspondence

- `FOOP-ThreeSchools.tex` (`arXiv:1308.1092v1`), Section 2
  (`\label{sec2}`, `\label{Bmag}`, `\label{magdisk}`, `\label{elecdisk}`, lines 118–148) and
  Section 2.1 (`\label{Sec2.1}`, lines 149–162).
-/

public section

open scoped Matrix
open TauCeti MeasureTheory Set Filter

namespace Papers.arxiv_1308_1092

noncomputable section

/-! ### 1. Rectangular Wilson Loops, Stokes Identity, and Infinitesimal Limit -/

/-- Oriented line integral of a 2D covector `(A₁, A₂)` around the boundary of the axis-aligned
rectangle `[x₀, x₀ + Δx] × [y₀, y₀ + Δy]` (`\label{Bmag}`). -/
def rectWilsonLoop (A₁ A₂ : (Fin 2 → ℝ) → ℝ) (x₀ y₀ Δx Δy : ℝ) : ℝ :=
  (∫ x in x₀..(x₀ + Δx), A₁ ![x, y₀]) + (∫ y in y₀..(y₀ + Δy), A₂ ![x₀ + Δx, y]) -
    (∫ x in x₀..(x₀ + Δx), A₁ ![x, y₀ + Δy]) - (∫ y in y₀..(y₀ + Δy), A₂ ![x₀, y])

/-- Definitional formula for `rectWilsonLoop`. -/
theorem rectWilsonLoop_def (A₁ A₂ : (Fin 2 → ℝ) → ℝ) (x₀ y₀ Δx Δy : ℝ) :
    rectWilsonLoop A₁ A₂ x₀ y₀ Δx Δy =
      (∫ x in x₀..(x₀ + Δx), A₁ ![x, y₀]) + (∫ y in y₀..(y₀ + Δy), A₂ ![x₀ + Δx, y]) -
        (∫ x in x₀..(x₀ + Δx), A₁ ![x, y₀ + Δy]) - (∫ y in y₀..(y₀ + Δy), A₂ ![x₀, y]) := by
  rfl

private lemma continuous_pair2 : Continuous (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private lemma continuous_partialDeriv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin d → ℝ) → F} (hf : ContDiff ℝ 1 f) (μ : Fin d) :
    Continuous (partialDeriv f μ) := by
  have h : partialDeriv f μ = fun x ↦ fderiv ℝ f x (Pi.single μ 1) := by
    funext x; exact partialDeriv_def f μ x
  rw [h]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasDerivAt_slice_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin 2 → ℝ) → F} {x y : ℝ} (hf : DifferentiableAt ℝ f ![x, y]) :
    HasDerivAt (fun t ↦ f ![t, y]) (partialDeriv f 0 ![x, y]) x := by
  let L : ℝ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℝ, 0]
  have hL : HasFDerivAt (fun t : ℝ ↦ (![t, y] : Fin 2 → ℝ)) L x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hasFDerivAt_id x
    · exact hasFDerivAt_const y x
  have hslice : HasDerivAt (fun t : ℝ ↦ (![t, y] : Fin 2 → ℝ)) (Pi.single 0 1) x := by
    have hd := hL.hasDerivAt
    have h1 : (L 1 : Fin 2 → ℝ) = Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [L]
    rwa [h1] at hd
  rw [partialDeriv_def]
  exact hf.hasFDerivAt.comp_hasDerivAt x hslice

private lemma hasDerivAt_slice_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin 2 → ℝ) → F} {x y : ℝ} (hf : DifferentiableAt ℝ f ![x, y]) :
    HasDerivAt (fun t ↦ f ![x, t]) (partialDeriv f 1 ![x, y]) y := by
  let L : ℝ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![0, ContinuousLinearMap.id ℝ ℝ]
  have hL : HasFDerivAt (fun t : ℝ ↦ (![x, t] : Fin 2 → ℝ)) L y := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hasFDerivAt_const x y
    · exact hasFDerivAt_id y
  have hslice : HasDerivAt (fun t : ℝ ↦ (![x, t] : Fin 2 → ℝ)) (Pi.single 1 1) y := by
    have hd := hL.hasDerivAt
    have h1 : (L 1 : Fin 2 → ℝ) = Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [L]
    rwa [h1] at hd
  rw [partialDeriv_def]
  exact hf.hasFDerivAt.comp_hasDerivAt y hslice

/-- Bridge identifying the evaluation of `TauCeti.Green.oneForm` on `ℂ` with the 2D covector
pairing `A 0 ![z.re, z.im] * v.re + A 1 ![z.re, z.im] * v.im`. -/
theorem greenOneForm_eq_pair (A : Fin 2 → (Fin 2 → ℝ) → ℝ) (z v : ℂ) :
    TauCeti.Green.oneForm (fun w ↦ A 0 ![w.re, w.im]) (fun w ↦ A 1 ![w.re, w.im]) z v =
      A 0 ![z.re, z.im] * v.re + A 1 ![z.re, z.im] * v.im :=
  TauCeti.Green.oneForm_apply _ _ z v

/-- Bridge identifying `TauCeti.Green.curl` on `ℂ` with the 2D scalar curl
`abelianFieldStrength A 0 1 ![z.re, z.im]` (`\label{Bmag}`). -/
theorem greenCurl_eq_abelianFieldStrength {A : Fin 2 → (Fin 2 → ℝ) → ℝ} {z : ℂ}
    (hA0 : DifferentiableAt ℝ (A 0) ![z.re, z.im])
    (hA1 : DifferentiableAt ℝ (A 1) ![z.re, z.im]) :
    TauCeti.Green.curl (fun w ↦ A 0 ![w.re, w.im]) (fun w ↦ A 1 ![w.re, w.im]) z =
      abelianFieldStrength A 0 1 ![z.re, z.im] := by
  have hplane : DifferentiableAt ℝ (fun w : ℂ ↦ (![w.re, w.im] : Fin 2 → ℝ)) z := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · exact Complex.reCLM.differentiableAt
    · exact Complex.imCLM.differentiableAt
  have hP : DifferentiableAt ℝ (fun w : ℂ ↦ A 0 ![w.re, w.im]) z := hA0.comp z hplane
  have hQ : DifferentiableAt ℝ (fun w : ℂ ↦ A 1 ![w.re, w.im]) z := hA1.comp z hplane
  rw [TauCeti.Green.curl_eq_deriv_slices hP hQ, abelianFieldStrength_def]
  exact congrArg₂ Sub.sub (hasDerivAt_slice_zero hA1).deriv (hasDerivAt_slice_one hA0).deriv

/-- Green's theorem on an axis-aligned rectangle (`\label{Bmag}`, Eq. (1)): the circulation
`rectWilsonLoop` of a `C¹` covector `(A₁, A₂)` equals the double integral of its scalar curl. -/
theorem rectWilsonLoop_eq_double_integral {A₁ A₂ : (Fin 2 → ℝ) → ℝ}
    (hA₁ : ContDiff ℝ 1 A₁) (hA₂ : ContDiff ℝ 1 A₂) (x₀ y₀ Δx Δy : ℝ) :
    rectWilsonLoop A₁ A₂ x₀ y₀ Δx Δy =
      ∫ x in x₀..(x₀ + Δx), ∫ y in y₀..(y₀ + Δy),
        (partialDeriv A₂ 0 ![x, y] - partialDeriv A₁ 1 ![x, y]) := by
  have hc1 : Continuous (Function.uncurry fun x y : ℝ ↦ partialDeriv A₁ 1 ![x, y]) :=
    (continuous_partialDeriv hA₁ 1).comp continuous_pair2
  have hc2 : Continuous (Function.uncurry fun x y : ℝ ↦ partialDeriv A₂ 0 ![x, y]) :=
    (continuous_partialDeriv hA₂ 0).comp continuous_pair2
  have hint1 : ∀ x, IntervalIntegrable (fun y ↦ partialDeriv A₁ 1 ![x, y])
      volume y₀ (y₀ + Δy) :=
    fun x ↦ (hc1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hint2x : ∀ y, IntervalIntegrable (fun x ↦ partialDeriv A₂ 0 ![x, y])
      volume x₀ (x₀ + Δx) :=
    fun y ↦ (hc2.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hint2y : ∀ x, IntervalIntegrable (fun y ↦ partialDeriv A₂ 0 ![x, y])
      volume y₀ (y₀ + Δy) :=
    fun x ↦ (hc2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hftc1 : ∀ x, (∫ y in y₀..(y₀ + Δy), partialDeriv A₁ 1 ![x, y]) =
      A₁ ![x, y₀ + Δy] - A₁ ![x, y₀] := fun x ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hasDerivAt_slice_one (hA₁.differentiable one_ne_zero _)) (hint1 x)
  have hftc2 : ∀ y, (∫ x in x₀..(x₀ + Δx), partialDeriv A₂ 0 ![x, y]) =
      A₂ ![x₀ + Δx, y] - A₂ ![x₀, y] := fun y ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_slice_zero (hA₂.differentiable one_ne_zero _)) (hint2x y)
  have hswap : (∫ x in x₀..(x₀ + Δx), ∫ y in y₀..(y₀ + Δy), partialDeriv A₂ 0 ![x, y]) =
      ∫ y in y₀..(y₀ + Δy), ∫ x in x₀..(x₀ + Δx), partialDeriv A₂ 0 ![x, y] := by
    refine intervalIntegral_intervalIntegral_swap ?_
    exact (hc2.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hsub : ∀ x, (∫ y in y₀..(y₀ + Δy),
      (partialDeriv A₂ 0 ![x, y] - partialDeriv A₁ 1 ![x, y])) =
      (∫ y in y₀..(y₀ + Δy), partialDeriv A₂ 0 ![x, y]) -
        (∫ y in y₀..(y₀ + Δy), partialDeriv A₁ 1 ![x, y]) :=
    fun x ↦ intervalIntegral.integral_sub (hint2y x) (hint1 x)
  simp_rw [hsub]
  have h_outer2 : IntervalIntegrable
      (fun x ↦ ∫ y in y₀..(y₀ + Δy), partialDeriv A₂ 0 ![x, y]) volume x₀ (x₀ + Δx) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2
      y₀ (y₀ + Δy)).intervalIntegrable _ _
  have h_outer1 : IntervalIntegrable
      (fun x ↦ ∫ y in y₀..(y₀ + Δy), partialDeriv A₁ 1 ![x, y]) volume x₀ (x₀ + Δx) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1
      y₀ (y₀ + Δy)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h_outer2 h_outer1, hswap]
  simp_rw [hftc1, hftc2]
  have hiA₂_r : IntervalIntegrable (fun y ↦ A₂ ![x₀ + Δx, y]) volume y₀ (y₀ + Δy) :=
    (hA₂.continuous.comp (continuous_pair2.comp
      (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  have hiA₂_l : IntervalIntegrable (fun y ↦ A₂ ![x₀, y]) volume y₀ (y₀ + Δy) :=
    (hA₂.continuous.comp (continuous_pair2.comp
      (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  have hiA₁_t : IntervalIntegrable (fun x ↦ A₁ ![x, y₀ + Δy]) volume x₀ (x₀ + Δx) :=
    (hA₁.continuous.comp (continuous_pair2.comp
      (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  have hiA₁_b : IntervalIntegrable (fun x ↦ A₁ ![x, y₀]) volume x₀ (x₀ + Δx) :=
    (hA₁.continuous.comp (continuous_pair2.comp
      (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hiA₂_r hiA₂_l,
    intervalIntegral.integral_sub hiA₁_t hiA₁_b, rectWilsonLoop_def]
  ring

/-- Area-ratio form of Eq. (1) (`\label{Bmag}`): dividing `rectWilsonLoop` by `Δx * Δy` yields
the rectangle-averaged abelian field strength `abelianFieldStrength A 0 1`. -/
theorem rectWilsonLoop_div_area_eq_avg_fieldStrength {A : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hA0 : ContDiff ℝ 1 (A 0)) (hA1 : ContDiff ℝ 1 (A 1)) (x₀ y₀ Δx Δy : ℝ) :
    rectWilsonLoop (A 0) (A 1) x₀ y₀ Δx Δy / (Δx * Δy) =
      (∫ x in x₀..(x₀ + Δx), ∫ y in y₀..(y₀ + Δy),
        abelianFieldStrength A 0 1 ![x, y]) / (Δx * Δy) := by
  rw [rectWilsonLoop_eq_double_integral hA0 hA1]
  simp only [abelianFieldStrength_def]

/-- Exactness of the finite Wilson loop ratio for a spatially constant field strength `Bz`:
whenever `0 < Δx`, `0 < Δy`, and `abelianFieldStrength A 0 1` is identically `Bz`, the loop
area ratio equals `Bz` without taking a limit. -/
theorem rectWilsonLoop_div_area_of_const_fieldStrength {A : Fin 2 → (Fin 2 → ℝ) → ℝ} {Bz : ℝ}
    (hA0 : ContDiff ℝ 1 (A 0)) (hA1 : ContDiff ℝ 1 (A 1))
    (hB : ∀ p, abelianFieldStrength A 0 1 p = Bz)
    {x₀ y₀ Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy) :
    rectWilsonLoop (A 0) (A 1) x₀ y₀ Δx Δy / (Δx * Δy) = Bz := by
  rw [rectWilsonLoop_div_area_eq_avg_fieldStrength hA0 hA1]
  simp only [hB, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
  have hne : Δx * Δy ≠ 0 := mul_ne_zero hΔx.ne' hΔy.ne'
  field_simp

/-- Infinitesimal rectangular Wilson loop limit (`\label{Bmag}`, Eq. (1)): as `(Δx, Δy) → (0, 0)`
through positive side lengths `Ioi 0 ×ˢ Ioi 0`, the phase shift per unit area converges to
`abelianFieldStrength A 0 1 ![x₀, y₀]`. -/
theorem tendsto_rectWilsonLoop_div_area {A : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hA0 : ContDiff ℝ 1 (A 0)) (hA1 : ContDiff ℝ 1 (A 1)) (x₀ y₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ rectWilsonLoop (A 0) (A 1) x₀ y₀ p.1 p.2 / (p.1 * p.2))
      (nhdsWithin (0, 0) (Ioi 0 ×ˢ Ioi 0)) (nhds (abelianFieldStrength A 0 1 ![x₀, y₀])) := by
  let F : (Fin 2 → ℝ) → ℝ := abelianFieldStrength A 0 1
  have hFcont : Continuous (Function.uncurry fun x y : ℝ ↦ F ![x, y]) := by
    have hF : F = fun z ↦ partialDeriv (A 1) 0 z - partialDeriv (A 0) 1 z := by
      funext z; exact abelianFieldStrength_def A 0 1 z
    rw [hF]
    exact ((continuous_partialDeriv hA1 0).sub (continuous_partialDeriv hA0 1)).comp
      continuous_pair2
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hAt : ContinuousAt (Function.uncurry fun x y : ℝ ↦ F ![x, y]) (x₀, y₀) :=
    hFcont.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hAt (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun p hp hpdist ↦ ?_⟩
  rcases hp with ⟨hp1 : 0 < p.1, hp2 : 0 < p.2⟩
  rw [Prod.dist_eq] at hpdist
  have hp1δ : p.1 < δ := by
    have h := lt_of_le_of_lt (le_max_left _ _) hpdist
    simpa [Real.dist_eq, abs_of_pos hp1] using h
  have hp2δ : p.2 < δ := by
    have h := lt_of_le_of_lt (le_max_right _ _) hpdist
    simpa [Real.dist_eq, abs_of_pos hp2] using h
  have hloop : rectWilsonLoop (A 0) (A 1) x₀ y₀ p.1 p.2 / (p.1 * p.2) - F ![x₀, y₀] =
      (∫ x in x₀..(x₀ + p.1), ∫ y in y₀..(y₀ + p.2), (F ![x, y] - F ![x₀, y₀])) /
        (p.1 * p.2) := by
    rw [rectWilsonLoop_div_area_eq_avg_fieldStrength hA0 hA1]
    have hconst : F ![x₀, y₀] =
        (∫ _x in x₀..(x₀ + p.1), ∫ _y in y₀..(y₀ + p.2), F ![x₀, y₀]) / (p.1 * p.2) := by
      simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
      have hne : p.1 * p.2 ≠ 0 := mul_ne_zero hp1.ne' hp2.ne'
      field_simp
    conv_lhs => rw [hconst]
    rw [← sub_div]
    congr 1
    have hiF : ∀ x, IntervalIntegrable (fun y ↦ F ![x, y]) volume y₀ (y₀ + p.2) :=
      fun x ↦ (hFcont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hiO : IntervalIntegrable (fun x ↦ ∫ y in y₀..(y₀ + p.2), F ![x, y])
        volume x₀ (x₀ + p.1) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFcont
        y₀ (y₀ + p.2)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hiO (intervalIntegrable_const)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    exact (intervalIntegral.integral_sub (hiF x) intervalIntegrable_const).symm
  rw [Real.dist_eq, hloop, abs_div, abs_of_pos (mul_pos hp1 hp2)]
  have hbound_pt : ∀ x ∈ uIoc x₀ (x₀ + p.1), ∀ y ∈ uIoc y₀ (y₀ + p.2),
      ‖F ![x, y] - F ![x₀, y₀]‖ ≤ ε / 2 := by
    intro x hx y hy
    rw [uIoc_of_le (by linarith : x₀ ≤ x₀ + p.1)] at hx
    rw [uIoc_of_le (by linarith : y₀ ≤ y₀ + p.2)] at hy
    rcases hx with ⟨hx1, hx2⟩
    rcases hy with ⟨hy1, hy2⟩
    have hxy : dist (x, y) (x₀, y₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      dsimp only
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith), abs_of_pos (by linarith)]
      exact ⟨by linarith, by linarith⟩
    exact le_of_lt (by simpa [Real.dist_eq] using hball hxy)
  have hbound_inner : ∀ x ∈ uIoc x₀ (x₀ + p.1),
      ‖∫ y in y₀..(y₀ + p.2), (F ![x, y] - F ![x₀, y₀])‖ ≤ (ε / 2) * p.2 := by
    intro x hx
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (hbound_pt x hx)
    simpa [abs_of_pos hp2] using h
  have hbound_outer :
      ‖∫ x in x₀..(x₀ + p.1), ∫ y in y₀..(y₀ + p.2), (F ![x, y] - F ![x₀, y₀])‖ ≤
        ((ε / 2) * p.2) * p.1 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound_inner
    simpa [abs_of_pos hp1] using h
  rw [← Real.norm_eq_abs]
  have hdiv : ‖∫ x in x₀..(x₀ + p.1), ∫ y in y₀..(y₀ + p.2), (F ![x, y] - F ![x₀, y₀])‖ /
      (p.1 * p.2) ≤ (((ε / 2) * p.2) * p.1) / (p.1 * p.2) :=
    div_le_div_of_nonneg_right hbound_outer (mul_pos hp1 hp2).le
  have heq : (((ε / 2) * p.2) * p.1) / (p.1 * p.2) = ε / 2 := by
    have hne : p.1 * p.2 ≠ 0 := mul_ne_zero hp1.ne' hp2.ne'
    field_simp
  linarith

/-- Rectangular Wilson loop on a 4D spatial `xy`-slice `(t₀, x, y, z₀)` (`\label{magdisk}`). -/
def spatialXYWilsonLoop (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (t₀ x₀ y₀ z₀ Δx Δy : ℝ) : ℝ :=
  rectWilsonLoop (fun u ↦ A 1 ![t₀, u 0, u 1, z₀]) (fun u ↦ A 2 ![t₀, u 0, u 1, z₀]) x₀ y₀ Δx Δy

/-- Definitional formula for `spatialXYWilsonLoop`. -/
theorem spatialXYWilsonLoop_def (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (t₀ x₀ y₀ z₀ Δx Δy : ℝ) :
    spatialXYWilsonLoop A t₀ x₀ y₀ z₀ Δx Δy =
      rectWilsonLoop (fun u ↦ A 1 ![t₀, u 0, u 1, z₀])
        (fun u ↦ A 2 ![t₀, u 0, u 1, z₀]) x₀ y₀ Δx Δy := by rfl

/-- Rectangular Wilson loop on a 4D spatiotemporal `tx`-slice `(t, x, y₀, z₀)`
(`\label{elecdisk}`). -/
def spatiotemporalTXWilsonLoop (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (t₀ x₀ y₀ z₀ Δt Δx : ℝ) : ℝ :=
  rectWilsonLoop (fun u ↦ A 0 ![u 0, u 1, y₀, z₀]) (fun u ↦ A 1 ![u 0, u 1, y₀, z₀]) t₀ x₀ Δt Δx

/-- Definitional formula for `spatiotemporalTXWilsonLoop`. -/
theorem spatiotemporalTXWilsonLoop_def (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (t₀ x₀ y₀ z₀ Δt Δx : ℝ) :
    spatiotemporalTXWilsonLoop A t₀ x₀ y₀ z₀ Δt Δx =
      rectWilsonLoop (fun u ↦ A 0 ![u 0, u 1, y₀, z₀])
        (fun u ↦ A 1 ![u 0, u 1, y₀, z₀]) t₀ x₀ Δt Δx := by rfl

private lemma partialDeriv_comp_xySlice {f : (Fin 4 → ℝ) → ℝ} {t₀ x y z₀ : ℝ}
    (hf : DifferentiableAt ℝ f ![t₀, x, y, z₀]) :
    partialDeriv (fun u : Fin 2 → ℝ ↦ f ![t₀, u 0, u 1, z₀]) 0 ![x, y] =
      partialDeriv f 1 ![t₀, x, y, z₀] ∧
    partialDeriv (fun u : Fin 2 → ℝ ↦ f ![t₀, u 0, u 1, z₀]) 1 ![x, y] =
      partialDeriv f 2 ![t₀, x, y, z₀] := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let φ : (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun u ↦ ![t₀, u 0, u 1, z₀]
  let φ' : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi ![0, p0, p1, 0]
  have hφ : HasFDerivAt φ φ' ![x, y] := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hasFDerivAt_const t₀ (![x, y] : Fin 2 → ℝ)
    · exact p0.hasFDerivAt
    · exact p1.hasFDerivAt
    · exact hasFDerivAt_const z₀ (![x, y] : Fin 2 → ℝ)
  have hcomp : HasFDerivAt (fun u ↦ f (φ u)) ((fderiv ℝ f ![t₀, x, y, z₀]).comp φ') ![x, y] :=
    hf.hasFDerivAt.comp ![x, y] hφ
  constructor
  · rw [partialDeriv_eq_of_hasFDerivAt hcomp, partialDeriv_def, ContinuousLinearMap.comp_apply]
    have h0 : (φ' (Pi.single 0 1) : Fin 4 → ℝ) = Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [φ', p0, p1]
    rw [h0]
  · rw [partialDeriv_eq_of_hasFDerivAt hcomp, partialDeriv_def, ContinuousLinearMap.comp_apply]
    have h1 : (φ' (Pi.single 1 1) : Fin 4 → ℝ) = Pi.single 2 1 := by
      ext i; fin_cases i <;> simp [φ', p0, p1]
    rw [h1]

private lemma partialDeriv_comp_txSlice {f : (Fin 4 → ℝ) → ℝ} {t x y₀ z₀ : ℝ}
    (hf : DifferentiableAt ℝ f ![t, x, y₀, z₀]) :
    partialDeriv (fun u : Fin 2 → ℝ ↦ f ![u 0, u 1, y₀, z₀]) 0 ![t, x] =
      partialDeriv f 0 ![t, x, y₀, z₀] ∧
    partialDeriv (fun u : Fin 2 → ℝ ↦ f ![u 0, u 1, y₀, z₀]) 1 ![t, x] =
      partialDeriv f 1 ![t, x, y₀, z₀] := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let φ : (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun u ↦ ![u 0, u 1, y₀, z₀]
  let φ' : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi ![p0, p1, 0, 0]
  have hφ : HasFDerivAt φ φ' ![t, x] := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact p0.hasFDerivAt
    · exact p1.hasFDerivAt
    · exact hasFDerivAt_const y₀ (![t, x] : Fin 2 → ℝ)
    · exact hasFDerivAt_const z₀ (![t, x] : Fin 2 → ℝ)
  have hcomp : HasFDerivAt (fun u ↦ f (φ u)) ((fderiv ℝ f ![t, x, y₀, z₀]).comp φ') ![t, x] :=
    hf.hasFDerivAt.comp ![t, x] hφ
  constructor
  · rw [partialDeriv_eq_of_hasFDerivAt hcomp, partialDeriv_def, ContinuousLinearMap.comp_apply]
    have h0 : (φ' (Pi.single 0 1) : Fin 4 → ℝ) = Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [φ', p0, p1]
    rw [h0]
  · rw [partialDeriv_eq_of_hasFDerivAt hcomp, partialDeriv_def, ContinuousLinearMap.comp_apply]
    have h1 : (φ' (Pi.single 1 1) : Fin 4 → ℝ) = Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [φ', p0, p1]
    rw [h1]

/-- Infinitesimal 4D spatial `xy`-slice Wilson loop limit recovering the magnetic field component
`B_z = F_{xy} = abelianFieldStrength A 1 2 ![t₀, x₀, y₀, z₀]` (Fig. 2a, `\label{Bmag}`). -/
theorem tendsto_spatialXYWilsonLoop_div_area {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA1 : ContDiff ℝ 1 (A 1)) (hA2 : ContDiff ℝ 1 (A 2)) (t₀ x₀ y₀ z₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ spatialXYWilsonLoop A t₀ x₀ y₀ z₀ p.1 p.2 / (p.1 * p.2))
      (nhdsWithin (0, 0) (Ioi 0 ×ˢ Ioi 0))
      (nhds (abelianFieldStrength A 1 2 ![t₀, x₀, y₀, z₀])) := by
  have hslice : ContDiff ℝ 1 (fun u : Fin 2 → ℝ ↦ (![t₀, u 0, u 1, z₀] : Fin 4 → ℝ)) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact contDiff_const
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
    · exact contDiff_const
  let B : Fin 2 → (Fin 2 → ℝ) → ℝ :=
    ![fun u ↦ A 1 ![t₀, u 0, u 1, z₀], fun u ↦ A 2 ![t₀, u 0, u 1, z₀]]
  have hB0 : ContDiff ℝ 1 (B 0) := hA1.comp hslice
  have hB1 : ContDiff ℝ 1 (B 1) := hA2.comp hslice
  have hF : abelianFieldStrength B 0 1 ![x₀, y₀] =
      abelianFieldStrength A 1 2 ![t₀, x₀, y₀, z₀] := by
    rw [abelianFieldStrength_def, abelianFieldStrength_def]
    have d2 := (partialDeriv_comp_xySlice
      (hA2.differentiable one_ne_zero ![t₀, x₀, y₀, z₀])).1
    have d1 := (partialDeriv_comp_xySlice
      (hA1.differentiable one_ne_zero ![t₀, x₀, y₀, z₀])).2
    exact congrArg₂ Sub.sub d2 d1
  rw [← hF]
  exact tendsto_rectWilsonLoop_div_area hB0 hB1 x₀ y₀

/-- Infinitesimal 4D spatiotemporal `tx`-slice Wilson loop limit recovering the electric field
component `E_x = F_{tx} = abelianFieldStrength A 0 1 ![t₀, x₀, y₀, z₀]` (Fig. 2b, line 144). -/
theorem tendsto_spatiotemporalTXWilsonLoop_div_area {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA0 : ContDiff ℝ 1 (A 0)) (hA1 : ContDiff ℝ 1 (A 1)) (t₀ x₀ y₀ z₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ spatiotemporalTXWilsonLoop A t₀ x₀ y₀ z₀ p.1 p.2 / (p.1 * p.2))
      (nhdsWithin (0, 0) (Ioi 0 ×ˢ Ioi 0))
      (nhds (abelianFieldStrength A 0 1 ![t₀, x₀, y₀, z₀])) := by
  have hslice : ContDiff ℝ 1 (fun u : Fin 2 → ℝ ↦ (![u 0, u 1, y₀, z₀] : Fin 4 → ℝ)) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
    · exact contDiff_const
    · exact contDiff_const
  let B : Fin 2 → (Fin 2 → ℝ) → ℝ :=
    ![fun u ↦ A 0 ![u 0, u 1, y₀, z₀], fun u ↦ A 1 ![u 0, u 1, y₀, z₀]]
  have hB0 : ContDiff ℝ 1 (B 0) := hA0.comp hslice
  have hB1 : ContDiff ℝ 1 (B 1) := hA1.comp hslice
  have hF : abelianFieldStrength B 0 1 ![t₀, x₀] =
      abelianFieldStrength A 0 1 ![t₀, x₀, y₀, z₀] := by
    rw [abelianFieldStrength_def, abelianFieldStrength_def]
    have d1 := (partialDeriv_comp_txSlice
      (hA1.differentiable one_ne_zero ![t₀, x₀, y₀, z₀])).1
    have d0 := (partialDeriv_comp_txSlice
      (hA0.differentiable one_ne_zero ![t₀, x₀, y₀, z₀])).2
    exact congrArg₂ Sub.sub d1 d0
  rw [← hF]
  exact tendsto_rectWilsonLoop_div_area hB0 hB1 t₀ x₀

/-! ### 2. Kaluza–Klein Line Element, Determinant, Gauge Shift, and Mass Tower -/

/-- Quadratic form of `kaluzaKleinMetric g R A` reproducing the 5D Kaluza–Klein line element
`ds² = g_{μν} dx^μ dx^ν + (R A_μ dx^μ + dx^5)²` from Eq. (2) (`\label{Sec2.1}`). -/
theorem dotProduct_kaluzaKleinMetric_mulVec {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (R : ℝ) (A : Fin d → ℝ) (v : Fin (d + 1) → ℝ) :
    dotProduct v (kaluzaKleinMetric g R A *ᵥ v) =
      (∑ μ : Fin d, ∑ ν : Fin d, v μ.castSucc * g μ ν * v ν.castSucc) +
        (R * ∑ μ : Fin d, A μ * v μ.castSucc + v (Fin.last d)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc,
    kaluzaKleinMetric_castSucc_castSucc, kaluzaKleinMetric_castSucc_last,
    kaluzaKleinMetric_last_castSucc, kaluzaKleinMetric_last_last]
  have lhs_eq :
      (∑ x : Fin d, v x.castSucc *
          ((∑ y : Fin d, (g x y + R ^ 2 * A x * A y) * v y.castSucc) +
            R * A x * v (Fin.last d))) +
        v (Fin.last d) * ((∑ y : Fin d, R * A y * v y.castSucc) + 1 * v (Fin.last d)) =
      (∑ x : Fin d, ∑ y : Fin d, v x.castSucc * g x y * v y.castSucc) +
        (∑ x : Fin d, ∑ y : Fin d, R ^ 2 * (A x * v x.castSucc) * (A y * v y.castSucc)) +
        2 * R * v (Fin.last d) * (∑ x : Fin d, A x * v x.castSucc) +
        v (Fin.last d) ^ 2 := by
    conv_lhs => simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_add_distrib, one_mul]
    have h1 : (∑ x : Fin d, ∑ y : Fin d, v x.castSucc * (g x y * v y.castSucc)) =
        ∑ x : Fin d, ∑ y : Fin d, v x.castSucc * g x y * v y.castSucc :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    have h2 : (∑ x : Fin d, ∑ y : Fin d,
        v x.castSucc * (R ^ 2 * A x * A y * v y.castSucc)) =
        ∑ x : Fin d, ∑ y : Fin d, R ^ 2 * (A x * v x.castSucc) * (A y * v y.castSucc) :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    have h3 : (∑ x : Fin d, v x.castSucc * (R * A x * v (Fin.last d))) =
        R * v (Fin.last d) * ∑ x : Fin d, A x * v x.castSucc := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    have h4 : (∑ y : Fin d, v (Fin.last d) * (R * A y * v y.castSucc)) =
        R * v (Fin.last d) * ∑ x : Fin d, A x * v x.castSucc := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    linear_combination h1 + h2 + h3 + h4
  have rhs_eq :
      (R * ∑ μ : Fin d, A μ * v μ.castSucc) ^ 2 =
        ∑ x : Fin d, ∑ y : Fin d, R ^ 2 * (A x * v x.castSucc) * (A y * v y.castSucc) := by
    rw [mul_pow, sq (∑ μ : Fin d, _), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  linear_combination lhs_eq - rhs_eq

/-- Quadratic form of `kaluzaKleinDilatonMetric g R Φ A` reproducing
`ds² = g_{μν} dx^μ dx^ν + Φ² (R A_μ dx^μ + dx^5)²`. -/
theorem dotProduct_kaluzaKleinDilatonMetric_mulVec {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (R Φ : ℝ) (A : Fin d → ℝ) (v : Fin (d + 1) → ℝ) :
    dotProduct v (kaluzaKleinDilatonMetric g R Φ A *ᵥ v) =
      (∑ μ : Fin d, ∑ ν : Fin d, v μ.castSucc * g μ ν * v ν.castSucc) +
        Φ ^ 2 * (R * ∑ μ : Fin d, A μ * v μ.castSucc + v (Fin.last d)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc,
    kaluzaKleinDilatonMetric_castSucc_castSucc, kaluzaKleinDilatonMetric_castSucc_last,
    kaluzaKleinDilatonMetric_last_castSucc, kaluzaKleinDilatonMetric_last_last]
  have lhs_eq :
      (∑ x : Fin d, v x.castSucc *
          ((∑ y : Fin d, (g x y + R ^ 2 * Φ ^ 2 * A x * A y) * v y.castSucc) +
            R * Φ ^ 2 * A x * v (Fin.last d))) +
        v (Fin.last d) * ((∑ y : Fin d, R * Φ ^ 2 * A y * v y.castSucc) +
          Φ ^ 2 * v (Fin.last d)) =
      (∑ x : Fin d, ∑ y : Fin d, v x.castSucc * g x y * v y.castSucc) +
        Φ ^ 2 * (∑ x : Fin d, ∑ y : Fin d,
          R ^ 2 * (A x * v x.castSucc) * (A y * v y.castSucc)) +
        2 * Φ ^ 2 * R * v (Fin.last d) * (∑ x : Fin d, A x * v x.castSucc) +
        Φ ^ 2 * v (Fin.last d) ^ 2 := by
    conv_lhs => simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : (∑ x : Fin d, ∑ y : Fin d, v x.castSucc * (g x y * v y.castSucc)) =
        ∑ x : Fin d, ∑ y : Fin d, v x.castSucc * g x y * v y.castSucc :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    have h2 : (∑ x : Fin d, ∑ y : Fin d,
        v x.castSucc * (R ^ 2 * Φ ^ 2 * A x * A y * v y.castSucc)) =
        Φ ^ 2 * ∑ x : Fin d, ∑ y : Fin d,
          R ^ 2 * (A x * v x.castSucc) * (A y * v y.castSucc) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    have h3 : (∑ x : Fin d, v x.castSucc * (R * Φ ^ 2 * A x * v (Fin.last d))) =
        Φ ^ 2 * R * v (Fin.last d) * ∑ x : Fin d, A x * v x.castSucc := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    have h4 : (∑ y : Fin d, v (Fin.last d) * (R * Φ ^ 2 * A y * v y.castSucc)) =
        Φ ^ 2 * R * v (Fin.last d) * ∑ x : Fin d, A x * v x.castSucc := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    linear_combination h1 + h2 + h3 + h4
  have rhs_eq :
      (R * ∑ μ : Fin d, A μ * v μ.castSucc) ^ 2 =
        ∑ x : Fin d, ∑ y : Fin d, R ^ 2 * (A x * v x.castSucc) * (A y * v y.castSucc) := by
    rw [mul_pow, sq (∑ μ : Fin d, _), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  linear_combination lhs_eq - Φ ^ 2 * rhs_eq

/-- `kaluzaKleinMetric g R A` is symmetric if and only if the base metric `g` is symmetric. -/
theorem isSymm_kaluzaKleinMetric_iff {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (R : ℝ) (A : Fin d → ℝ) :
    (kaluzaKleinMetric g R A).IsSymm ↔ g.IsSymm := by
  simp only [Matrix.IsSymm]
  constructor
  · intro h
    ext μ ν
    have hμν := congr_fun (congr_fun h μ.castSucc) ν.castSucc
    simp only [Matrix.transpose_apply, kaluzaKleinMetric_castSucc_castSucc] at hμν
    simp only [Matrix.transpose_apply]
    linear_combination hμν
  · intro h
    ext i j
    refine Fin.lastCases ?_ (fun μ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun ν ↦ ?_) j
    · simp
    · simp
    · simp
    · have hμν := congr_fun (congr_fun h μ) ν
      simp only [Matrix.transpose_apply] at hμν ⊢
      simp [hμν, mul_assoc, mul_comm (A ν) (A μ)]

/-- Determinant identity `det (kaluzaKleinMetric g R A) = det g`: the Kaluza–Klein gauge off-block
has unit Schur complement and leaves the determinant equal to `det g`. -/
theorem det_kaluzaKleinMetric {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) (R : ℝ) (A : Fin d → ℝ) :
    (kaluzaKleinMetric g R A).det = g.det := by
  let B : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun μ _ ↦ R * A μ
  let C : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ ν ↦ R * A ν
  have hcast : ∀ μ : Fin d, Fin.castAdd 1 μ = μ.castSucc := fun _ ↦ Fin.ext rfl
  have hlast : Fin.natAdd d (0 : Fin 1) = Fin.last d := Fin.ext (Nat.add_zero d)
  have hsub : (kaluzaKleinMetric g R A).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (g + B * C) B C 1 := by
    ext i j
    cases i with
    | inl μ =>
      cases j with
      | inl ν =>
        simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, hcast,
          kaluzaKleinMetric_castSucc_castSucc, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
          Matrix.mul_apply, Fin.sum_univ_one, B, C, Matrix.of_apply]
        ring
      | inr z =>
        fin_cases z
        simp [B, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hlast]
    | inr z =>
      fin_cases z
      cases j with
      | inl ν =>
        simp [C, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hlast]
      | inr w =>
        fin_cases w
        simp [finSumFinEquiv_apply_right, hlast]
  have hdet := Matrix.det_submatrix_equiv_self finSumFinEquiv (kaluzaKleinMetric g R A)
  rw [← hdet, hsub, Matrix.det_fromBlocks_one₂₂, add_sub_cancel_right]

/-- Determinant identity `det (kaluzaKleinDilatonMetric g R Φ A) = Φ ^ 2 * det g` for the dilaton
Kaluza–Klein metric. -/
theorem det_kaluzaKleinDilatonMetric {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (R Φ : ℝ) (A : Fin d → ℝ) :
    (kaluzaKleinDilatonMetric g R Φ A).det = Φ ^ 2 * g.det := by
  let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 1 0 j)
        (fun μ ↦ Fin.lastCases (R * A μ) (fun ν ↦ if μ = ν then 1 else 0) j) i
  let D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases (Φ ^ 2) 0 j)
        (fun μ ↦ Fin.lastCases 0 (fun ν ↦ g μ ν) j) i
  have hfact : kaluzaKleinDilatonMetric g R Φ A = L * D * Lᵀ := by
    ext i j
    refine Fin.lastCases ?_ (fun μ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun ν ↦ ?_) j
    · simp only [kaluzaKleinDilatonMetric_last_last, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_castSucc, L, D, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, one_mul, mul_one]
    · simp only [kaluzaKleinDilatonMetric_last_castSucc, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_castSucc, L, D, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, one_mul]
      ring
    · simp only [kaluzaKleinDilatonMetric_castSucc_last, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_castSucc, L, D, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_one]
      ring
    · simp only [kaluzaKleinDilatonMetric_castSucc_castSucc, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_castSucc, L, D, Matrix.of_apply,
        Fin.lastCases_last, Fin.lastCases_castSucc, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
  have hL : L.det = 1 := by
    have htri : L.BlockTriangular id := by
      intro i j
      refine Fin.lastCases ?_ (fun μ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun ν ↦ ?_) j <;>
        intro hij
      · exact absurd rfl hij.ne
      · simp [L]
      · exact absurd (Fin.castSucc_lt_last μ) hij.not_gt
      · have hne : μ ≠ ν := fun h ↦ hij.ne (congrArg Fin.castSucc h.symm)
        simp [L, hne]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    refine Fin.lastCases ?_ (fun μ ↦ ?_) i <;> simp [L]
  have hD : D.det = g.det * Φ ^ 2 := by
    have hcast : ∀ μ : Fin d, Fin.castAdd 1 μ = μ.castSucc := fun _ ↦ Fin.ext rfl
    have hlast : Fin.natAdd d (0 : Fin 1) = Fin.last d := Fin.ext (Nat.add_zero d)
    have hsub : D.submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks g 0 0 (Matrix.of fun _ _ : Fin 1 ↦ Φ ^ 2) := by
      ext i j
      cases i with
      | inl μ =>
        cases j with
        | inl ν => simp [D, finSumFinEquiv_apply_left, hcast]
        | inr z =>
          fin_cases z
          simp [D, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hlast]
      | inr z =>
        fin_cases z
        cases j with
        | inl ν =>
          simp [D, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hlast]
        | inr w =>
          fin_cases w
          simp [D, finSumFinEquiv_apply_right, hlast]
    have hdet := Matrix.det_submatrix_equiv_self finSumFinEquiv D
    have hΦdet : (Matrix.of fun _ _ : Fin 1 ↦ Φ ^ 2).det = Φ ^ 2 := by
      simp [Matrix.det_unique]
    rw [← hdet, hsub, Matrix.det_fromBlocks_zero₂₁, hΦdet]
  rw [hfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL, hD]
  ring

/-- Fifth-coordinate Kaluza–Klein gauge diffeomorphism `(x, x^5) ↦ (x, x^5 - R * Λ(x))`
(`\label{Sec2.1}`). -/
def kkGaugeCoordShift {d : ℕ} (R : ℝ) (Λ : (Fin d → ℝ) → ℝ)
    (z : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  Fin.lastCases (z (Fin.last d) - R * Λ (fun μ ↦ z μ.castSucc)) (fun μ ↦ z μ.castSucc)

/-- Definitional formula for `kkGaugeCoordShift`. -/
theorem kkGaugeCoordShift_def {d : ℕ} (R : ℝ) (Λ : (Fin d → ℝ) → ℝ)
    (z : Fin (d + 1) → ℝ) :
    kkGaugeCoordShift R Λ z =
      Fin.lastCases (z (Fin.last d) - R * Λ (fun μ ↦ z μ.castSucc))
        (fun μ ↦ z μ.castSucc) := by rfl

/-- Fifth-coordinate gauge invariance of the Kaluza–Klein line element (`\label{Sec2.1}`, line
160): pulling back `kaluzaKleinMetric g R (A x)` along `kkGaugeCoordShift R Λ` shifts the gauge
potential `A_μ` to `A_μ - ∂_μ Λ`. -/
theorem pullback_kaluzaKleinMetric_kkGaugeCoordShift {d : ℕ}
    (g : Matrix (Fin d) (Fin d) ℝ) (R : ℝ) (A : (Fin d → ℝ) → Fin d → ℝ)
    {Λ : (Fin d → ℝ) → ℝ} {z : Fin (d + 1) → ℝ}
    (hΛ : DifferentiableAt ℝ Λ (fun μ ↦ z μ.castSucc)) (v : Fin (d + 1) → ℝ) :
    let x : Fin d → ℝ := fun μ ↦ z μ.castSucc
    let w : Fin (d + 1) → ℝ := fderiv ℝ (kkGaugeCoordShift R Λ) z v
    dotProduct w (kaluzaKleinMetric g R (A x) *ᵥ w) =
      dotProduct v (kaluzaKleinMetric g R (fun μ ↦ A x μ - partialDeriv Λ μ x) *ᵥ v) := by
  intro x w
  let pCast : ∀ μ : Fin d, (Fin (d + 1) → ℝ) →L[ℝ] ℝ := fun μ ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) μ.castSucc
  let pLast : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
  let projBase : (Fin (d + 1) → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.pi pCast
  have hΛz : HasFDerivAt (fun q : Fin (d + 1) → ℝ ↦ Λ (projBase q))
      ((fderiv ℝ Λ x).comp projBase) z :=
    hΛ.hasFDerivAt.comp z projBase.hasFDerivAt
  let φ' : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      Fin.lastCases (pLast - R • ((fderiv ℝ Λ x).comp projBase)) pCast i
  have hshift : HasFDerivAt (kkGaugeCoordShift R Λ) φ' z := by
    rw [hasFDerivAt_pi]
    intro i
    refine Fin.lastCases ?_ (fun μ ↦ ?_) i
    · simp only [kkGaugeCoordShift_def, Fin.lastCases_last]
      exact pLast.hasFDerivAt.sub (hΛz.const_smul R)
    · simp only [kkGaugeCoordShift_def, Fin.lastCases_castSucc]
      exact (pCast μ).hasFDerivAt
  have hw : w = φ' v := by simp [w, hshift.fderiv]
  have hw_cast : ∀ μ : Fin d, w μ.castSucc = v μ.castSucc := fun μ ↦ by
    simp [hw, φ', pCast]
  have hw_last : w (Fin.last d) =
      v (Fin.last d) - R * ∑ μ : Fin d, partialDeriv Λ μ x * v μ.castSucc := by
    simp only [hw, φ', pLast, ContinuousLinearMap.pi_apply, Fin.lastCases_last,
      sub_apply, ContinuousLinearMap.proj_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    congr 2
    have hv : projBase v = ∑ μ : Fin d, v μ.castSucc • Pi.single μ (1 : ℝ) := by
      ext ν; simp [projBase, pCast, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← partialDeriv_def, mul_comm]
  rw [dotProduct_kaluzaKleinMetric_mulVec, dotProduct_kaluzaKleinMetric_mulVec]
  simp only [hw_cast, hw_last]
  congr 1
  have hlin : (∑ μ : Fin d, (A x μ - partialDeriv Λ μ x) * v μ.castSucc) =
      (∑ μ : Fin d, A x μ * v μ.castSucc) - ∑ μ : Fin d, partialDeriv Λ μ x * v μ.castSucc := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ sub_mul _ _ _
  rw [hlin]
  ring

/-- The `n`-th Kaluza–Klein Fourier mode `exp(i n x^5 / R)` along the compact fifth coordinate
`x^5` of radius `R` (`\label{Sec2.1}`). -/
def kkFourierMode (n : ℤ) (R : ℝ) (x5 : ℝ) : ℂ :=
  Complex.exp (Complex.I * (n : ℂ) * (x5 : ℂ) / (R : ℂ))

/-- Definitional formula for `kkFourierMode`. -/
theorem kkFourierMode_def (n : ℤ) (R : ℝ) (x5 : ℝ) :
    kkFourierMode n R x5 = Complex.exp (Complex.I * (n : ℂ) * (x5 : ℂ) / (R : ℂ)) := by rfl

/-- `2 π R`-periodicity of `kkFourierMode n R` around the compactified fifth coordinate when
`R ≠ 0`. -/
theorem kkFourierMode_periodic (n : ℤ) {R : ℝ} (hR : R ≠ 0) :
    Function.Periodic (kkFourierMode n R) (2 * Real.pi * R) := by
  intro x5
  simp only [kkFourierMode_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hexp : Complex.I * (n : ℂ) * ((x5 : ℂ) + 2 * (Real.pi : ℂ) * (R : ℂ)) / (R : ℂ) =
      Complex.I * (n : ℂ) * (x5 : ℂ) / (R : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Mass-tower eigenvalue equation `-d²/d(x^5)² ψ_n = (n / R)² ψ_n` for `kkFourierMode n R`
(`\label{Sec2.1}`, line 161). -/
theorem neg_deriv_deriv_kkFourierMode (n : ℤ) (R x5 : ℝ) :
    -deriv (deriv (kkFourierMode n R)) x5 =
      (kaluzaKleinMassSq n R : ℂ) * kkFourierMode n R x5 := by
  let c : ℂ := Complex.I * (n : ℂ) / (R : ℂ)
  have hmode : kkFourierMode n R = fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) := by
    funext y
    simp only [kkFourierMode_def, c]
    ring_nf
  have hd1 : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
      (c * Complex.exp (c * (y : ℂ))) y := fun y ↦ by
    simpa [mul_comm] using ((hasDerivAt_id y).ofReal_comp.const_mul c).cexp
  have hderiv1 : deriv (kkFourierMode n R) = fun y : ℝ ↦ c * Complex.exp (c * (y : ℂ)) := by
    rw [hmode]; funext y; exact (hd1 y).deriv
  have hd2 : HasDerivAt (deriv (kkFourierMode n R))
      (c * (c * Complex.exp (c * (x5 : ℂ)))) x5 := by
    rw [hderiv1]
    exact (hd1 x5).const_mul c
  rw [hd2.deriv, hmode, kaluzaKleinMassSq_def]
  simp only [c, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_intCast]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(n : ℂ) ^ 2 / (R : ℂ) ^ 2 * Complex.exp (c * (x5 : ℂ)) * hI

/-- Positivity characterization of the Kaluza–Klein mass tower: `0 < kaluzaKleinMassSq n R` holds
if and only if `n ≠ 0` and `R ≠ 0`. -/
theorem kaluzaKleinMassSq_pos_iff (n : ℤ) (R : ℝ) :
    0 < kaluzaKleinMassSq n R ↔ n ≠ 0 ∧ R ≠ 0 := by
  rw [kaluzaKleinMassSq_def, sq_pos_iff, div_ne_zero_iff, Int.cast_ne_zero]

/-- Spectral gap of non-zero Kaluza–Klein modes: every excited mode `n ≠ 0` satisfies
`(1 / R)² ≤ kaluzaKleinMassSq n R` (`\label{Sec2.1}`, line 161). -/
theorem one_div_sq_le_kaluzaKleinMassSq {n : ℤ} (hn : n ≠ 0) (R : ℝ) :
    (1 / R) ^ 2 ≤ kaluzaKleinMassSq n R := by
  rw [kaluzaKleinMassSq_def, div_pow, div_pow, one_pow]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    have hr : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast habs
    nlinarith [sq_abs (n : ℝ)]
  exact div_le_div_of_nonneg_right hn1 (sq_nonneg R)

end

end Papers.arxiv_1308_1092
