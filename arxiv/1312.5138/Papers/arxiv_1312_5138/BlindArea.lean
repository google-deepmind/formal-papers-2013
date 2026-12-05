module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Song, Yongcai Wang, "Locating Multiple
   Ultrasound Targets in Chorus", arXiv:1312.5138 (v1), https://arxiv.org/abs/1312.5138.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_1312_5138.Ranging

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Form Blind-Region Area Integration, Monotonicity, and Appendix Counterexamples

This module establishes the Fubini slice integration, closed-form blind-region area formula,
inter-target distance monotonicity, boundary limits, and Appendix formula counterexamples for
Lei Song and Yongcai Wang, *Locating Multiple Ultrasound Targets in Chorus* (`arXiv:1312.5138v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1312.5138».blindArea_eq_repairedBlindArea`: exact closed-form evaluation of the
  planar Lebesgue area `blindArea r ω x_a x_b` across all positive target separation regimes.
- `Papers.«arxiv-1312.5138».antitoneOn_repairedBlindArea`: monotonicity (`AntitoneOn`) of
  `d ↦ repairedBlindArea r ω d` on `(0, ∞)`.
- `Papers.«arxiv-1312.5138».tendsto_repairedBlindArea_nhdsWithin_zero`,
  `Papers.«arxiv-1312.5138».repairedBlindArea_eq_zero_of_two_mul_le`: right-hand limit `π r² / 2`
  as `d → 0⁺` and vanishing for `d ≥ 2 r`.
- `Papers.«arxiv-1312.5138».paperBlindArea_neg_counterexample`,
  `Papers.«arxiv-1312.5138».paperBlindArea_ne_blindArea`: concrete counterexamples demonstrating
  that the verbatim Appendix integral formula yields negative area (`paperBlindArea 3 1 1 3 < 0`
  and `paperBlindArea 3 (1 / 340) 340 3 < 0`) and disagrees with `blindArea` at both `v_u = 1`
  and `v_u = 340`.

## Source correspondence

- `chorus-2.tex` lines 610–621, 1196–1215 (Eq. (2) and Appendix Eqs. (12)–(15)):
  `blindArea_eq_repairedBlindArea`, `antitoneOn_repairedBlindArea`,
  `tendsto_repairedBlindArea_nhdsWithin_zero`, `repairedBlindArea_eq_zero_of_two_mul_le`,
  `paperBlindArea_neg_counterexample`, `paperBlindArea_ne_blindArea`.

## Formalization Notes

In `arXiv:1312.5138v1`, the Appendix expansion of `S_e` (Eqs. (13)–(15))
omits the `-d_{a,b}` chord-offset term in the horizontal slice width, retains an extra factor of
`v_u` alongside `ω = L_max v_u`, and uses `c_h = √(a_h² + b_h²)` rather than the hyperbola-circle
intersection ordinate `hyperbolaCircleInterY`. Evaluating `paperBlindArea` at valid physical
parameters (`r = 3`, `ω = 1`, `d = 3`) yields strictly negative area and disagrees with
`blindArea` under both `v_u = 1` and `v_u = 340`, whereas `repairedBlindArea` matches `blindArea`
identically. See `Papers/arxiv-1312.5138/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1312_5138

open EuclideanGeometry Filter MeasureTheory Metric Set
open scoped Topology

/-! ### Horizontal Slice Integration and Closed-Form Blind-Region Area -/

private noncomputable def xHyp (ω d y : ℝ) : ℝ :=
  (ω / 2) * Real.sqrt (1 + y ^ 2 / ((d / 2) ^ 2 - (ω / 2) ^ 2))

private noncomputable def blindSliceLen (r ω d y : ℝ) : ℝ :=
  if d ≤ ω then
    max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2))
  else
    max 0 (min (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2)) (xHyp ω d y))

private lemma continuous_blindSliceLen (r ω d : ℝ) : Continuous (blindSliceLen r ω d) := by
  unfold blindSliceLen
  by_cases hdω : d ≤ ω
  · simp only [hdω, ↓reduceIte]
    fun_prop
  · simp only [hdω, ↓reduceIte, xHyp]
    fun_prop

private lemma blindSliceLen_neg (r ω d y : ℝ) :
    blindSliceLen r ω d (-y) = blindSliceLen r ω d y := by
  simp only [blindSliceLen, xHyp, neg_sq]

private lemma dist_planarPoint_canonical_le_iff {r d x y : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hx : 0 < x) :
    dist (planarPoint x y) (planarPoint (-d / 2) 0) ≤ r ↔
      y ∈ Icc (-r) r ∧ x ≤ -d / 2 + Real.sqrt (r ^ 2 - y ^ 2) := by
  rw [← sq_le_sq₀ dist_nonneg hr.le, dist_sq_eq]
  simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_zero, mem_Icc]
  have hadd : (x - -d / 2) ^ 2 + y ^ 2 = (x + d / 2) ^ 2 + y ^ 2 := by ring
  rw [hadd]
  constructor
  · intro hsq
    have hy_sq : y ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (x + d / 2)]
    have hy_abs : |y| ≤ r := by
      have := Real.sqrt_le_sqrt hy_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr.le] at this
    have hx_sq : (x + d / 2) ^ 2 ≤ r ^ 2 - y ^ 2 := by linarith
    have hx_le : x + d / 2 ≤ Real.sqrt (r ^ 2 - y ^ 2) := by
      have := Real.sqrt_le_sqrt hx_sq
      rwa [Real.sqrt_sq (by linarith)] at this
    exact ⟨abs_le.mp hy_abs, by linarith⟩
  · rintro ⟨⟨hy1, hy2⟩, hx_le⟩
    have hy_sq : 0 ≤ r ^ 2 - y ^ 2 := by nlinarith
    have hxd_pos : 0 ≤ x + d / 2 := by linarith
    have hx_le' : x + d / 2 ≤ Real.sqrt (r ^ 2 - y ^ 2) := by linarith
    have hx_sq : (x + d / 2) ^ 2 ≤ r ^ 2 - y ^ 2 := by
      have := (sq_le_sq₀ hxd_pos (Real.sqrt_nonneg _)).mpr hx_le'
      rwa [Real.sq_sqrt hy_sq] at this
    linarith

private lemma dist_planarPoint_canonical_lt_iff {d x y : ℝ} (hd : 0 < d) :
    0 < dist (planarPoint x y) (planarPoint (-d / 2) 0) -
        dist (planarPoint x y) (planarPoint (d / 2) 0) ↔ 0 < x := by
  rw [sub_pos, ← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq]
  simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
  constructor <;> intro h <;> nlinarith

private lemma dist_sub_le_iff_le_xHyp {ω d x y : ℝ} (hω : 0 < ω) (hdω : ω < d) (hx : 0 ≤ x) :
    dist (planarPoint x y) (planarPoint (-d / 2) 0) -
        dist (planarPoint x y) (planarPoint (d / 2) 0) ≤ ω ↔
      x ≤ xHyp ω d y := by
  set D₁ := dist (planarPoint x y) (planarPoint (-d / 2) 0)
  set D₂ := dist (planarPoint x y) (planarPoint (d / 2) 0)
  set b_sq := (d / 2) ^ 2 - (ω / 2) ^ 2
  have hb_pos : 0 < b_sq := by
    simp only [b_sq]
    nlinarith
  have hD₁_sq : D₁ ^ 2 = (x + d / 2) ^ 2 + y ^ 2 := by
    simp only [D₁, dist_sq_eq, planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
    ring
  have hD₂_sq : D₂ ^ 2 = (x - d / 2) ^ 2 + y ^ 2 := by
    simp only [D₂, dist_sq_eq, planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
  have hD₁_nn : 0 ≤ D₁ := dist_nonneg
  have hD₂_nn : 0 ≤ D₂ := dist_nonneg
  have hrad_pos : 1 ≤ 1 + y ^ 2 / b_sq := by
    have : 0 ≤ y ^ 2 / b_sq := div_nonneg (sq_nonneg y) hb_pos.le
    linarith
  have hxHyp_ge : ω / 2 ≤ xHyp ω d y := by
    simp only [xHyp]
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + y ^ 2 / b_sq) := by
      simpa using Real.sqrt_le_sqrt hrad_pos
    nlinarith
  have hxHyp_sq : xHyp ω d y ^ 2 = (ω / 2) ^ 2 * (1 + y ^ 2 / b_sq) := by
    simp only [xHyp, b_sq, mul_pow]
    rw [Real.sq_sqrt (by positivity)]
  have hpoly :
      (2 * ω * D₂) ^ 2 - (2 * d * x - ω ^ 2) ^ 2 = 16 * b_sq * (xHyp ω d y ^ 2 - x ^ 2) := by
    rw [mul_pow, hD₂_sq, hxHyp_sq]
    have hy_b : b_sq * (1 + y ^ 2 / b_sq) = b_sq + y ^ 2 := by
      field_simp [hb_pos.ne']
    have h16 : 16 * b_sq * ((ω / 2) ^ 2 * (1 + y ^ 2 / b_sq) - x ^ 2) =
        4 * ω ^ 2 * (b_sq + y ^ 2) - 16 * b_sq * x ^ 2 := by
      linear_combination 4 * ω ^ 2 * hy_b
    rw [h16]
    simp only [b_sq]
    ring
  rw [sub_le_iff_le_add, ← sq_le_sq₀ hD₁_nn (by positivity)]
  have hlin : D₁ ^ 2 ≤ (ω + D₂) ^ 2 ↔ 2 * d * x - ω ^ 2 ≤ 2 * ω * D₂ := by
    rw [hD₁_sq]
    constructor <;> intro h
    · have : (ω + D₂) ^ 2 = D₂ ^ 2 + 2 * ω * D₂ + ω ^ 2 := by ring
      rw [this, hD₂_sq] at h
      linarith
    · have : (ω + D₂) ^ 2 = D₂ ^ 2 + 2 * ω * D₂ + ω ^ 2 := by ring
      rw [this, hD₂_sq]
      linarith
  rw [hlin]
  constructor
  · intro hle
    by_contra hgt
    rw [not_le] at hgt
    have hx_gt : ω / 2 < x := hxHyp_ge.trans_lt hgt
    have hpos_lhs : 0 < 2 * d * x - ω ^ 2 := by nlinarith
    have hsq_le : (2 * d * x - ω ^ 2) ^ 2 ≤ (2 * ω * D₂) ^ 2 :=
      (sq_le_sq₀ hpos_lhs.le (by positivity)).mpr hle
    have hxh_lt : xHyp ω d y ^ 2 < x ^ 2 :=
      (sq_lt_sq₀ (by linarith) (by linarith)).mpr hgt
    nlinarith [hpoly]
  · intro hle
    by_cases hsign : 2 * d * x - ω ^ 2 ≤ 0
    · exact hsign.trans (by positivity)
    · rw [not_le] at hsign
      have hxh_le : x ^ 2 ≤ xHyp ω d y ^ 2 :=
        (sq_le_sq₀ hx (by linarith)).mpr hle
      have hsq_le : (2 * d * x - ω ^ 2) ^ 2 ≤ (2 * ω * D₂) ^ 2 := by nlinarith [hpoly]
      exact (sq_le_sq₀ hsign.le (by positivity)).mp hsq_le

private lemma ofReal_eq_ofReal_max_zero (z : ℝ) :
    ENNReal.ofReal z = ENNReal.ofReal (max 0 z) := by
  rcases le_total 0 z with hz | hz
  · rw [max_eq_right hz]
  · rw [max_eq_left hz, ENNReal.ofReal_of_nonpos hz, ENNReal.ofReal_zero]

private lemma blindArea_canonical_eq_slice_integral {r ω d : ℝ} (hr : 0 < r) (hω : 0 < ω)
    (hd : 0 < d) :
    blindArea r ω (planarPoint (-d / 2) 0) (planarPoint (d / 2) 0) =
      2 * ∫ y in (0 : ℝ)..r, blindSliceLen r ω d y := by
  set a₀ := planarPoint (-d / 2) 0
  set b₀ := planarPoint (d / 2) 0
  have hdist_ab : dist a₀ b₀ = d := by
    rw [dist_planarPoint]
    have : (-d / 2 - d / 2) ^ 2 + (0 - 0 : ℝ) ^ 2 = d ^ 2 := by ring
    rw [this, Real.sqrt_sq hd.le]
  set T : Set (ℝ × ℝ) := planarMeasurableEquiv.symm ⁻¹' blindRegion r ω a₀ b₀
  have hT_meas : MeasurableSet T :=
    planarMeasurableEquiv.symm.measurable (measurableSet_blindRegion r ω a₀ b₀)
  have hpre_equiv : planarMeasurableEquiv ⁻¹' T = blindRegion r ω a₀ b₀ := by
    ext p
    simp [T]
  have hvol_eq : volume (blindRegion r ω a₀ b₀) = (volume.prod volume) T := by
    rw [← hpre_equiv, volume_preserving_planarMeasurableEquiv.measure_preimage
      hT_meas.nullMeasurableSet]
  have hsec : ∀ y : ℝ, volume ((fun x ↦ (x, y)) ⁻¹' T) =
      (Icc (-r) r).indicator (fun y ↦ ENNReal.ofReal (blindSliceLen r ω d y)) y := by
    intro y
    by_cases hy : y ∈ Icc (-r) r
    · rw [Set.indicator_of_mem hy]
      by_cases hdω : d ≤ ω
      · have hslice : (fun x ↦ (x, y)) ⁻¹' T = Ioc 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2)) := by
          ext x
          simp only [T, mem_preimage, planarMeasurableEquiv_symm_apply, mem_blindRegion_iff,
            mem_Ioc]
          constructor
          · rintro ⟨h1, h2, _⟩
            have hx : 0 < x := (dist_planarPoint_canonical_lt_iff hd).mp h2
            exact ⟨hx, ((dist_planarPoint_canonical_le_iff hr hd hx).mp h1).2⟩
          · rintro ⟨hx, hx_ub⟩
            refine ⟨(dist_planarPoint_canonical_le_iff hr hd hx).mpr ⟨hy, hx_ub⟩,
              (dist_planarPoint_canonical_lt_iff hd).mpr hx, ?_⟩
            have htri : dist (planarPoint x y) a₀ - dist (planarPoint x y) b₀ ≤ dist a₀ b₀ := by
              have h := dist_triangle (planarPoint x y) b₀ a₀
              rw [dist_comm b₀ a₀] at h
              linarith
            linarith
        rw [hslice, Real.volume_Ioc, sub_zero, ofReal_eq_ofReal_max_zero]
        simp only [blindSliceLen, hdω, ↓reduceIte]
      · have hdω' : ω < d := not_le.mp hdω
        have hslice :
            (fun x ↦ (x, y)) ⁻¹' T =
              Ioc 0 (min (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2)) (xHyp ω d y)) := by
          ext x
          simp only [T, mem_preimage, planarMeasurableEquiv_symm_apply, mem_blindRegion_iff,
            mem_Ioc, le_min_iff]
          constructor
          · rintro ⟨h1, h2, h3⟩
            have hx : 0 < x := (dist_planarPoint_canonical_lt_iff hd).mp h2
            exact ⟨hx, ((dist_planarPoint_canonical_le_iff hr hd hx).mp h1).2,
              (dist_sub_le_iff_le_xHyp hω hdω' hx.le).mp h3⟩
          · rintro ⟨hx, hx_ub, hx_hyp⟩
            exact ⟨(dist_planarPoint_canonical_le_iff hr hd hx).mpr ⟨hy, hx_ub⟩,
              (dist_planarPoint_canonical_lt_iff hd).mpr hx,
              (dist_sub_le_iff_le_xHyp hω hdω' hx.le).mpr hx_hyp⟩
        rw [hslice, Real.volume_Ioc, sub_zero, ofReal_eq_ofReal_max_zero]
        simp only [blindSliceLen, hdω, ↓reduceIte]
    · rw [Set.indicator_of_notMem hy]
      have hslice : (fun x ↦ (x, y)) ⁻¹' T = ∅ := by
        ext x
        simp only [T, mem_preimage, planarMeasurableEquiv_symm_apply, mem_blindRegion_iff,
          mem_empty_iff_false, iff_false, not_and]
        intro h1 h2 _
        have hx : 0 < x := (dist_planarPoint_canonical_lt_iff hd).mp h2
        exact absurd ((dist_planarPoint_canonical_le_iff hr hd hx).mp h1).1 hy
      rw [hslice, measure_empty]
  have hf_cont : Continuous (blindSliceLen r ω d) := continuous_blindSliceLen r ω d
  have hf_int : IntegrableOn (blindSliceLen r ω d) (Icc (-r) r) volume :=
    hf_cont.integrableOn_Icc
  have hf_nn : ∀ y : ℝ, 0 ≤ blindSliceLen r ω d y := by
    intro y
    by_cases hdω : d ≤ ω <;> simp [blindSliceLen, hdω]
  have hf_ae_nn : ∀ᵐ y ∂volume.restrict (Icc (-r) r), 0 ≤ blindSliceLen r ω d y :=
    Filter.Eventually.of_forall hf_nn
  rw [blindArea_def, measureReal_def, hvol_eq, Measure.prod_apply_symm hT_meas]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hf_int hf_ae_nn,
    ENNReal.toReal_ofReal (integral_nonneg hf_nn), MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    ← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable (-r) 0)
      (hf_cont.intervalIntegrable 0 r)]
  have hsym : ∫ y in (-r)..(0 : ℝ), blindSliceLen r ω d y =
      ∫ y in (0 : ℝ)..r, blindSliceLen r ω d y := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := r)
      (f := blindSliceLen r ω d)
    simp only [neg_zero, blindSliceLen_neg] at hcomp
    exact hcomp.symm
  rw [hsym, two_mul]

private lemma hasDerivAt_diskSlicePrimitive {r : ℝ} (hr : 0 < r) {y : ℝ}
    (hy1 : -r < y) (hy2 : y < r) :
    HasDerivAt (fun t ↦ (t * Real.sqrt (r ^ 2 - t ^ 2) + r ^ 2 * Real.arcsin (t / r)) / 2)
      (Real.sqrt (r ^ 2 - y ^ 2)) y := by
  have hrad_pos : 0 < r ^ 2 - y ^ 2 := by nlinarith
  have hyr_gt : -1 < y / r := by
    rw [lt_div_iff₀ hr]
    linarith
  have hyr_lt : y / r < 1 := by
    rw [div_lt_iff₀ hr]
    linarith
  have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have hd_poly : HasDerivAt (fun t : ℝ ↦ r ^ 2 - t ^ 2) (-2 * y) y := by
    simpa only [neg_mul] using ht2.const_sub (r ^ 2)
  have hd_sqrt : HasDerivAt (fun t ↦ Real.sqrt (r ^ 2 - t ^ 2))
      ((-2 * y) / (2 * Real.sqrt (r ^ 2 - y ^ 2))) y :=
    hd_poly.sqrt hrad_pos.ne'
  have hd_prod : HasDerivAt (fun t ↦ t * Real.sqrt (r ^ 2 - t ^ 2))
      (1 * Real.sqrt (r ^ 2 - y ^ 2) + y * ((-2 * y) / (2 * Real.sqrt (r ^ 2 - y ^ 2)))) y :=
    (hasDerivAt_id y).mul hd_sqrt
  have hd_div : HasDerivAt (fun t : ℝ ↦ t / r) (1 / r) y := by
    simpa using (hasDerivAt_id y).div_const r
  have hd_asin : HasDerivAt (fun t ↦ Real.arcsin (t / r))
      ((1 / Real.sqrt (1 - (y / r) ^ 2)) * (1 / r)) y :=
    (Real.hasDerivAt_arcsin hyr_gt.ne' hyr_lt.ne).comp_of_eq y hd_div rfl
  have hd_full := (hd_prod.add (hd_asin.const_mul (r ^ 2))).div_const 2
  refine hd_full.congr_deriv ?_
  have h1 : 1 - (y / r) ^ 2 = (r ^ 2 - y ^ 2) / r ^ 2 := by
    field_simp [hr.ne']
  have hsqrt_div : Real.sqrt (1 - (y / r) ^ 2) = Real.sqrt (r ^ 2 - y ^ 2) / r := by
    rw [h1, Real.sqrt_div hrad_pos.le, Real.sqrt_sq hr.le]
  rw [hsqrt_div]
  have hsq_s : Real.sqrt (r ^ 2 - y ^ 2) ^ 2 = r ^ 2 - y ^ 2 := Real.sq_sqrt hrad_pos.le
  have hs_ne : Real.sqrt (r ^ 2 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  field_simp [hr.ne', hs_ne]
  linear_combination -hsq_s

private lemma integral_cap_eq_circularSegmentArea {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hd2r : d ≤ 2 * r) :
    2 * ∫ y in (0 : ℝ)..r, max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2)) =
      circularSegmentArea r d := by
  set Y := Real.sqrt (r ^ 2 - (d / 2) ^ 2)
  have hrad_nn : 0 ≤ r ^ 2 - (d / 2) ^ 2 := by nlinarith
  have hY_nn : 0 ≤ Y := Real.sqrt_nonneg _
  have hY_lt : Y < r := by
    have hlt : r ^ 2 - (d / 2) ^ 2 < r ^ 2 := by nlinarith
    have := Real.sqrt_lt_sqrt hrad_nn hlt
    rwa [Real.sqrt_sq hr.le] at this
  have hcap_c : Continuous (fun y : ℝ ↦ max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2))) := by
    fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := Y) (c := r)
    (hcap_c.intervalIntegrable 0 Y) (hcap_c.intervalIntegrable Y r)
  rw [← hsplit]
  have htail_zero : ∫ y in Y..r, max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2)) = 0 := by
    have hcongr : ∫ y in Y..r, max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2)) =
        ∫ _ in Y..r, (0 : ℝ) := by
      refine intervalIntegral.integral_congr ?_
      intro y hy
      rw [uIcc_of_le hY_lt.le] at hy
      have hy_sq : r ^ 2 - y ^ 2 ≤ (d / 2) ^ 2 := by
        have hY_sq : Y ^ 2 = r ^ 2 - (d / 2) ^ 2 := Real.sq_sqrt hrad_nn
        have : Y ^ 2 ≤ y ^ 2 := sq_le_sq₀ hY_nn (hY_nn.trans hy.1) |>.mpr hy.1
        linarith
      have hsqrt_le : Real.sqrt (r ^ 2 - y ^ 2) ≤ d / 2 := by
        calc Real.sqrt (r ^ 2 - y ^ 2) ≤ Real.sqrt ((d / 2) ^ 2) := Real.sqrt_le_sqrt hy_sq
          _ = d / 2 := Real.sqrt_sq (by linarith)
      exact max_eq_left (by linarith)
    rw [hcongr, intervalIntegral.integral_zero]
  rw [htail_zero, add_zero]
  have hhead : ∫ y in (0 : ℝ)..Y, max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2)) =
      ∫ y in (0 : ℝ)..Y, (Real.sqrt (r ^ 2 - y ^ 2) - d / 2) := by
    refine intervalIntegral.integral_congr ?_
    intro y hy
    rw [uIcc_of_le hY_nn] at hy
    have hy_sq : (d / 2) ^ 2 ≤ r ^ 2 - y ^ 2 := by
      have hY_sq : Y ^ 2 = r ^ 2 - (d / 2) ^ 2 := Real.sq_sqrt hrad_nn
      have : y ^ 2 ≤ Y ^ 2 := sq_le_sq₀ hy.1 hY_nn |>.mpr hy.2
      linarith
    have hsqrt_ge : d / 2 ≤ Real.sqrt (r ^ 2 - y ^ 2) := by
      calc d / 2 = Real.sqrt ((d / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (r ^ 2 - y ^ 2) := Real.sqrt_le_sqrt hy_sq
    dsimp only
    rw [max_eq_right (by linarith)]
    ring
  rw [hhead]
  let F : ℝ → ℝ := fun t ↦
    (t * Real.sqrt (r ^ 2 - t ^ 2) + r ^ 2 * Real.arcsin (t / r)) / 2 - (d / 2) * t
  have hderiv : ∀ y ∈ uIcc 0 Y, HasDerivAt F (Real.sqrt (r ^ 2 - y ^ 2) - d / 2) y := by
    intro y hy
    rw [uIcc_of_le hY_nn] at hy
    have h1 := hasDerivAt_diskSlicePrimitive hr (by linarith [hy.1]) (hy.2.trans_lt hY_lt)
    have h2 : HasDerivAt (fun t ↦ (d / 2) * t) (d / 2) y := by
      simpa using (hasDerivAt_id y).const_mul (d / 2)
    exact h1.sub h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 Y)]
  have hF0 : F 0 = 0 := by
    simp [F, Real.arcsin_zero]
  rw [hF0, sub_zero, circularSegmentArea_def, chordAngle_def]
  set θ := Real.arccos (d / (2 * r))
  have hx0 : 0 ≤ d / (2 * r) := by positivity
  have hx1 : d / (2 * r) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hcos : Real.cos θ = d / (2 * r) := Real.cos_arccos (by linarith) hx1
  have hsin : Real.sin θ = Y / r := by
    rw [Real.sin_arccos]
    have h1 : 1 - (d / (2 * r)) ^ 2 = (r ^ 2 - (d / 2) ^ 2) / r ^ 2 := by
      field_simp [hr.ne']
    rw [h1, Real.sqrt_div hrad_nn, Real.sqrt_sq hr.le]
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_le : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hx0
  have hasin : Real.arcsin (Y / r) = θ := by
    rw [← hsin, Real.arcsin_sin (by linarith [Real.pi_pos]) hθ_le]
  have hsqrt_Y : Real.sqrt (r ^ 2 - Y ^ 2) = d / 2 := by
    have hY_sq : Y ^ 2 = r ^ 2 - (d / 2) ^ 2 := Real.sq_sqrt hrad_nn
    rw [hY_sq, show r ^ 2 - (r ^ 2 - (d / 2) ^ 2) = (d / 2) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  simp only [F, hsqrt_Y, hasin, hsin, hcos]
  field_simp [hr.ne']
  ring

private lemma xHyp_le_cap_iff {r ω d y : ℝ} (hr : 0 < r) (hω : 0 < ω) (hdω : ω < d)
    (hd2r : d < 2 * r - ω) (hy_nn : 0 ≤ y) (hy_r : y ≤ r) :
    xHyp ω d y ≤ -d / 2 + Real.sqrt (r ^ 2 - y ^ 2) ↔ y ≤ hyperbolaCircleInterY r ω d := by
  set b_sq := (d / 2) ^ 2 - (ω / 2) ^ 2
  have hb_pos : 0 < b_sq := by
    simp only [b_sq]
    nlinarith
  have hd_pos : 0 < d := hω.trans hdω
  set S := Real.sqrt (1 + y ^ 2 / b_sq)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = 1 + y ^ 2 / b_sq := Real.sq_sqrt (by positivity)
  have hy_sq_S : y ^ 2 = b_sq * (S ^ 2 - 1) := by
    have hb_div : b_sq * (y ^ 2 / b_sq) = y ^ 2 := by field_simp [hb_pos.ne']
    linear_combination b_sq * hS_sq.symm - hb_div
  have hperf_sq : (d / 2 + (ω / 2) * S) ^ 2 + y ^ 2 = ((d / 2) * S + ω / 2) ^ 2 := by
    rw [hy_sq_S]
    simp only [b_sq]
    ring
  have hrad_inter_eq :
      r ^ 2 - ((d ^ 2 + 2 * r * ω - ω ^ 2) / (2 * d)) ^ 2 =
        b_sq * (((2 * r - ω) / d) ^ 2 - 1) := by
    simp only [b_sq]
    field_simp [hd_pos.ne']
    ring
  have hratio_gt_one : 1 < (2 * r - ω) / d := by
    rw [one_lt_div hd_pos]
    linarith
  have hrad_inter_pos : 0 < r ^ 2 - ((d ^ 2 + 2 * r * ω - ω ^ 2) / (2 * d)) ^ 2 := by
    rw [hrad_inter_eq]
    exact mul_pos hb_pos (sub_pos.mpr (by nlinarith))
  have hy_rad_nn : 0 ≤ r ^ 2 - y ^ 2 := by nlinarith
  have hstep1 : xHyp ω d y ≤ -d / 2 + Real.sqrt (r ^ 2 - y ^ 2) ↔
      d / 2 + (ω / 2) * S ≤ Real.sqrt (r ^ 2 - y ^ 2) := by
    simp only [xHyp, S, b_sq]
    constructor <;> intro h <;> linarith
  have hstep2 : d / 2 + (ω / 2) * S ≤ Real.sqrt (r ^ 2 - y ^ 2) ↔
      (d / 2 + (ω / 2) * S) ^ 2 + y ^ 2 ≤ r ^ 2 := by
    rw [← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _), Real.sq_sqrt hy_rad_nn]
    constructor <;> intro h <;> linarith
  have hstep3 : ((d / 2) * S + ω / 2) ^ 2 ≤ r ^ 2 ↔ S ≤ (2 * r - ω) / d := by
    rw [sq_le_sq₀ (by positivity) hr.le]
    constructor <;> intro h
    · rw [le_div_iff₀ hd_pos]
      linarith
    · rw [le_div_iff₀ hd_pos] at h
      linarith
  have hstep4 : S ≤ (2 * r - ω) / d ↔ y ≤ hyperbolaCircleInterY r ω d := by
    rw [hyperbolaCircleInterY_def, ← sq_le_sq₀ hS_pos.le (by positivity), hS_sq,
      ← sq_le_sq₀ hy_nn (Real.sqrt_nonneg _), Real.sq_sqrt hrad_inter_pos.le, hrad_inter_eq,
      mul_comm b_sq]
    constructor <;> intro h
    · have : y ^ 2 / b_sq ≤ ((2 * r - ω) / d) ^ 2 - 1 := by linarith
      exact (div_le_iff₀ hb_pos).mp this
    · have : y ^ 2 / b_sq ≤ ((2 * r - ω) / d) ^ 2 - 1 := (div_le_iff₀ hb_pos).mpr h
      linarith
  rw [hstep1, hstep2, hperf_sq, hstep3, hstep4]

/-- Exact closed-form evaluation of the blind-region area `blindArea r ω x_a x_b` across all
target separation regimes for positive audible range `0 < r`, positive confident separation
distance `0 < ω`, and distinct targets `x_a ≠ x_b`. -/
theorem blindArea_eq_repairedBlindArea {r ω : ℝ} (hr : 0 < r) (hω : 0 < ω) {x_a x_b : Plane}
    (hne : x_a ≠ x_b) :
    blindArea r ω x_a x_b = repairedBlindArea r ω (dist x_a x_b) := by
  set d := dist x_a x_b
  have hd : 0 < d := dist_pos.mpr hne
  rw [blindArea_eq_canonical, blindArea_canonical_eq_slice_integral hr hω hd, repairedBlindArea_def]
  by_cases h1 : 2 * r < d
  · simp only [h1, ↓reduceIte]
    have hzero : ∫ y in (0 : ℝ)..r, blindSliceLen r ω d y = ∫ _ in (0 : ℝ)..r, (0 : ℝ) := by
      refine intervalIntegral.integral_congr ?_
      intro y hy
      rw [uIcc_of_le hr.le] at hy
      have hsqrt_le : Real.sqrt (r ^ 2 - y ^ 2) ≤ r := by
        calc Real.sqrt (r ^ 2 - y ^ 2) ≤ Real.sqrt (r ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
          _ = r := Real.sqrt_sq hr.le
      by_cases hdω : d ≤ ω
      · simp only [blindSliceLen, hdω, ↓reduceIte]
        exact max_eq_left (by linarith)
      · simp only [blindSliceLen, hdω, ↓reduceIte]
        exact max_eq_left ((min_le_left _ _).trans (by linarith))
    rw [hzero, intervalIntegral.integral_zero, mul_zero]
  · have hd2r : d ≤ 2 * r := not_lt.mp h1
    simp only [h1, ↓reduceIte]
    by_cases h2 : 2 * r - ω ≤ d
    · simp only [h2, ↓reduceIte]
      have hcongr : ∫ y in (0 : ℝ)..r, blindSliceLen r ω d y =
          ∫ y in (0 : ℝ)..r, max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2)) := by
        refine intervalIntegral.integral_congr ?_
        intro y hy
        rw [uIcc_of_le hr.le] at hy
        by_cases hdω : d ≤ ω
        · simp only [blindSliceLen, hdω, ↓reduceIte]
        · have hdω' : ω < d := not_le.mp hdω
          simp only [blindSliceLen, hdω, ↓reduceIte]
          have hsqrt_le : Real.sqrt (r ^ 2 - y ^ 2) ≤ r := by
            calc Real.sqrt (r ^ 2 - y ^ 2) ≤ Real.sqrt (r ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
              _ = r := Real.sqrt_sq hr.le
          have hb_pos : 0 < (d / 2) ^ 2 - (ω / 2) ^ 2 := by nlinarith
          have hxHyp_ge : ω / 2 ≤ xHyp ω d y := by
            simp only [xHyp]
            have h1' : (1 : ℝ) ≤ Real.sqrt (1 + y ^ 2 / ((d / 2) ^ 2 - (ω / 2) ^ 2)) := by
              have : 0 ≤ y ^ 2 / ((d / 2) ^ 2 - (ω / 2) ^ 2) := div_nonneg (sq_nonneg y) hb_pos.le
              simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + _)
            nlinarith
          rw [min_eq_left (by linarith)]
      rw [hcongr, integral_cap_eq_circularSegmentArea hr hd hd2r]
    · have hd2rω : d < 2 * r - ω := not_le.mp h2
      simp only [h2, ↓reduceIte]
      by_cases h3 : ω < d
      · simp only [h3, ↓reduceIte]
        set y_β := hyperbolaCircleInterY r ω d
        have hyβ_nn : 0 ≤ y_β := by
          simp only [y_β, hyperbolaCircleInterY_def]
          exact Real.sqrt_nonneg _
        have hyβ_le_r : y_β ≤ r := by
          simp only [y_β, hyperbolaCircleInterY_def]
          have hsq_nn := sq_nonneg ((d ^ 2 + 2 * r * ω - ω ^ 2) / (2 * d))
          calc Real.sqrt (r ^ 2 - ((d ^ 2 + 2 * r * ω - ω ^ 2) / (2 * d)) ^ 2)
              ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt (by linarith)
            _ = r := Real.sqrt_sq hr.le
        have hdecomp : ∀ y ∈ Icc (0 : ℝ) r,
            blindSliceLen r ω d y =
              max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2)) -
                if y ≤ y_β then (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2) - xHyp ω d y) else 0 := by
          intro y hy
          have hdω : ¬(d ≤ ω) := not_le.mpr h3
          simp only [blindSliceLen, hdω, ↓reduceIte]
          have hb_pos : 0 < (d / 2) ^ 2 - (ω / 2) ^ 2 := by nlinarith
          have hxHyp_pos : 0 < xHyp ω d y := by
            simp only [xHyp]
            have : 0 < 1 + y ^ 2 / ((d / 2) ^ 2 - (ω / 2) ^ 2) := by positivity
            exact mul_pos (by positivity) (Real.sqrt_pos.mpr this)
          by_cases hyβ : y ≤ y_β
          · have hle : xHyp ω d y ≤ -d / 2 + Real.sqrt (r ^ 2 - y ^ 2) :=
              (xHyp_le_cap_iff hr hω h3 hd2rω hy.1 hy.2).mpr hyβ
            simp only [hyβ, ↓reduceIte, min_eq_right hle, max_eq_right hxHyp_pos.le,
              max_eq_right (hxHyp_pos.le.trans hle)]
            ring
          · have hgt : -d / 2 + Real.sqrt (r ^ 2 - y ^ 2) < xHyp ω d y :=
              not_le.mp fun hle ↦ hyβ ((xHyp_le_cap_iff hr hω h3 hd2rω hy.1 hy.2).mp hle)
            simp only [hyβ, ↓reduceIte, min_eq_left hgt.le, sub_zero]
        let g : ℝ → ℝ := fun y ↦ -d / 2 + Real.sqrt (r ^ 2 - y ^ 2) - xHyp ω d y
        have hg_cont : Continuous g := by
          simp only [g, xHyp]
          fun_prop
        have hcap_cont : Continuous (fun y : ℝ ↦ max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2))) := by
          fun_prop
        have hsplit_main := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (a := (0 : ℝ)) (b := y_β) (c := r)
          ((continuous_blindSliceLen r ω d).intervalIntegrable 0 y_β)
          ((continuous_blindSliceLen r ω d).intervalIntegrable y_β r)
        have hsplit_cap := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (a := (0 : ℝ)) (b := y_β) (c := r)
          (hcap_cont.intervalIntegrable 0 y_β)
          (hcap_cont.intervalIntegrable y_β r)
        have hhead_eq :
            ∫ y in (0 : ℝ)..y_β, blindSliceLen r ω d y =
              (∫ y in (0 : ℝ)..y_β, max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2))) -
                ∫ y in (0 : ℝ)..y_β, g y := by
          rw [← intervalIntegral.integral_sub (hcap_cont.intervalIntegrable 0 y_β)
            (hg_cont.intervalIntegrable 0 y_β)]
          refine intervalIntegral.integral_congr ?_
          intro y hy
          rw [uIcc_of_le hyβ_nn] at hy
          have hd_y := hdecomp y ⟨hy.1, hy.2.trans hyβ_le_r⟩
          simpa only [g, hy.2, ↓reduceIte] using hd_y
        have htail_eq :
            ∫ y in y_β..r, blindSliceLen r ω d y =
              ∫ y in y_β..r, max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2)) := by
          refine intervalIntegral.integral_congr_ae ?_
          exact Filter.Eventually.of_forall fun y hy_u ↦ by
            rw [uIoc_of_le hyβ_le_r] at hy_u
            have hnot : ¬(y ≤ y_β) := not_le.mpr hy_u.1
            have hd_y := hdecomp y ⟨hyβ_nn.trans hy_u.1.le, hy_u.2⟩
            simpa only [hnot, ↓reduceIte, sub_zero] using hd_y
        have hexcl_eq : 2 * ∫ y in (0 : ℝ)..y_β, g y = repairedExcludedArea r ω d := by
          rw [repairedExcludedArea_def, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr ?_
          intro y _
          simp only [g, xHyp]
          ring
        rw [← hsplit_main, hhead_eq, htail_eq]
        calc 2 * ((∫ y in (0 : ℝ)..y_β, max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2))) -
              (∫ y in (0 : ℝ)..y_β, g y) +
              ∫ y in y_β..r, max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2)))
            = 2 * ((∫ y in (0 : ℝ)..y_β, max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2))) +
                ∫ y in y_β..r, max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2))) -
                2 * ∫ y in (0 : ℝ)..y_β, g y := by ring
          _ = 2 * (∫ y in (0 : ℝ)..r, max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2))) -
                repairedExcludedArea r ω d := by rw [hsplit_cap, hexcl_eq]
          _ = circularSegmentArea r d - repairedExcludedArea r ω d := by
                rw [integral_cap_eq_circularSegmentArea hr hd hd2r]
      · have hdω : d ≤ ω := not_lt.mp h3
        simp only [h3, hd, ↓reduceIte]
        have hcongr : ∫ y in (0 : ℝ)..r, blindSliceLen r ω d y =
            ∫ y in (0 : ℝ)..r, max 0 (-d / 2 + Real.sqrt (r ^ 2 - y ^ 2)) := by
          refine intervalIntegral.integral_congr ?_
          intro y _
          simp only [blindSliceLen, hdω, ↓reduceIte]
        rw [hcongr, integral_cap_eq_circularSegmentArea hr hd hd2r]

/-! ### Monotonicity and Boundary Limits of `repairedBlindArea` -/

/-- For `0 ≤ r` and `0 < ω`, the closed-form blind-region area `d ↦ repairedBlindArea r ω d` is
monotone non-increasing on `(0, ∞)`. -/
theorem antitoneOn_repairedBlindArea {r ω : ℝ} (hr : 0 ≤ r) (hω : 0 < ω) :
    AntitoneOn (repairedBlindArea r ω) (Ioi 0) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · intro d₁ hd₁ d₂ hd₂ _
    rw [mem_Ioi] at hd₁ hd₂
    rw [repairedBlindArea_def, repairedBlindArea_def]
    simp [hd₁, hd₂]
  · intro d₁ hd₁ d₂ hd₂ hle
    rw [mem_Ioi] at hd₁ hd₂
    have hne1 : planarPoint (-d₁ / 2) 0 ≠ planarPoint (d₁ / 2) 0 := by
      intro heq
      rw [planarPoint_inj] at heq
      linarith [heq.1]
    have hne2 : planarPoint (-d₂ / 2) 0 ≠ planarPoint (d₂ / 2) 0 := by
      intro heq
      rw [planarPoint_inj] at heq
      linarith [heq.1]
    have hdist1 : dist (planarPoint (-d₁ / 2) 0) (planarPoint (d₁ / 2) 0) = d₁ := by
      rw [dist_planarPoint]
      have : (-d₁ / 2 - d₁ / 2) ^ 2 + (0 - 0 : ℝ) ^ 2 = d₁ ^ 2 := by ring
      rw [this, Real.sqrt_sq hd₁.le]
    have hdist2 : dist (planarPoint (-d₂ / 2) 0) (planarPoint (d₂ / 2) 0) = d₂ := by
      rw [dist_planarPoint]
      have : (-d₂ / 2 - d₂ / 2) ^ 2 + (0 - 0 : ℝ) ^ 2 = d₂ ^ 2 := by ring
      rw [this, Real.sqrt_sq hd₂.le]
    have hrep1 : repairedBlindArea r ω d₁ = 2 * ∫ y in (0 : ℝ)..r, blindSliceLen r ω d₁ y := by
      rw [← hdist1, ← blindArea_eq_repairedBlindArea hr_pos hω hne1, hdist1,
        blindArea_canonical_eq_slice_integral hr_pos hω hd₁]
    have hrep2 : repairedBlindArea r ω d₂ = 2 * ∫ y in (0 : ℝ)..r, blindSliceLen r ω d₂ y := by
      rw [← hdist2, ← blindArea_eq_repairedBlindArea hr_pos hω hne2, hdist2,
        blindArea_canonical_eq_slice_integral hr_pos hω hd₂]
    rw [hrep1, hrep2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine intervalIntegral.integral_mono_on hr_pos.le
      ((continuous_blindSliceLen r ω d₂).intervalIntegrable 0 r)
      ((continuous_blindSliceLen r ω d₁).intervalIntegrable 0 r) ?_
    intro y _
    have hcap : -d₂ / 2 + Real.sqrt (r ^ 2 - y ^ 2) ≤ -d₁ / 2 + Real.sqrt (r ^ 2 - y ^ 2) := by
      linarith
    by_cases hc1 : d₁ ≤ ω
    · by_cases hc2 : d₂ ≤ ω
      · simp only [blindSliceLen, hc1, hc2, ↓reduceIte]
        exact max_le_max_left 0 hcap
      · simp only [blindSliceLen, hc1, hc2, ↓reduceIte]
        exact max_le_max_left 0 ((min_le_left _ _).trans hcap)
    · have hd₁_gt : ω < d₁ := not_le.mp hc1
      have hc2 : ¬(d₂ ≤ ω) := not_le.mpr (hd₁_gt.trans_le hle)
      simp only [blindSliceLen, hc1, hc2, ↓reduceIte]
      refine max_le_max_left 0 (min_le_min hcap ?_)
      simp only [xHyp]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
      have hb1 : 0 < (d₁ / 2) ^ 2 - (ω / 2) ^ 2 := by nlinarith
      have hb_le : (d₁ / 2) ^ 2 - (ω / 2) ^ 2 ≤ (d₂ / 2) ^ 2 - (ω / 2) ^ 2 := by nlinarith
      have hdiv : y ^ 2 / ((d₂ / 2) ^ 2 - (ω / 2) ^ 2) ≤
          y ^ 2 / ((d₁ / 2) ^ 2 - (ω / 2) ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg y) hb1 hb_le
      linarith

/-- As the inter-target distance `d → 0⁺` (for `0 ≤ r` and `0 < ω`), `repairedBlindArea r ω d`
converges to the half-disk area `π r² / 2`. -/
theorem tendsto_repairedBlindArea_nhdsWithin_zero {r ω : ℝ} (hr : 0 ≤ r) (hω : 0 < ω) :
    Tendsto (repairedBlindArea r ω) (𝓝[>] 0) (𝓝 (Real.pi * r ^ 2 / 2)) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hev : repairedBlindArea 0 ω =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with d hd
      rw [mem_Ioi] at hd
      rw [repairedBlindArea_def]
      simp [hd]
    simpa using tendsto_const_nhds.congr' hev.symm
  · set δ := min ω (2 * r)
    have hδ : 0 < δ := lt_min hω (by positivity)
    have hev : repairedBlindArea r ω =ᶠ[𝓝[>] 0] circularSegmentArea r := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with d hd
      have hd_pos : 0 < d := hd.1
      have hd_lt_ω : d < ω := hd.2.trans_le (min_le_left _ _)
      have hd_lt_2r : d < 2 * r := hd.2.trans_le (min_le_right _ _)
      have hnot_2r : ¬(2 * r < d) := not_lt.mpr hd_lt_2r.le
      have hnot_ω : ¬(ω < d) := not_lt.mpr hd_lt_ω.le
      rw [repairedBlindArea_def]
      by_cases h2rω : 2 * r - ω ≤ d <;> simp [hnot_2r, h2rω, hnot_ω, hd_pos]
    have hcont : Continuous (circularSegmentArea r) := by
      have : circularSegmentArea r = fun d ↦
          r ^ 2 * (Real.arccos (d / (2 * r)) -
            Real.sin (Real.arccos (d / (2 * r))) * Real.cos (Real.arccos (d / (2 * r)))) := by
        ext d
        rw [circularSegmentArea_def, chordAngle_def]
      rw [this]
      fun_prop
    have hval0 : circularSegmentArea r 0 = Real.pi * r ^ 2 / 2 := by
      rw [circularSegmentArea_def, chordAngle_def, zero_div, Real.arccos_zero, Real.cos_pi_div_two,
        mul_zero, sub_zero]
      ring
    rw [← hval0]
    exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Whenever the inter-target separation satisfies `2 * r ≤ d` (`0 ≤ r`, `0 ≤ ω`), the closed-form
blind-region area `repairedBlindArea r ω d` vanishes identically. -/
theorem repairedBlindArea_eq_zero_of_two_mul_le {r ω d : ℝ} (hr : 0 ≤ r) (hω : 0 ≤ ω)
    (hd : 2 * r ≤ d) :
    repairedBlindArea r ω d = 0 := by
  rw [repairedBlindArea_def]
  rcases hd.lt_or_eq with hlt | rfl
  · simp [hlt]
  · rcases hr.eq_or_lt with rfl | hr_pos
    · have hnot : ¬(2 * (0 : ℝ) < 2 * 0) := lt_irrefl _
      have h0 : 2 * (0 : ℝ) - ω ≤ 2 * 0 := by linarith
      simp only [hnot, h0, ↓reduceIte, circularSegmentArea_def]
      ring
    · have hnot : ¬(2 * r < 2 * r) := lt_irrefl _
      have h2rω : 2 * r - ω ≤ 2 * r := by linarith
      simp only [hnot, h2rω, ↓reduceIte, circularSegmentArea_def, chordAngle_def]
      rw [div_self (by positivity), Real.arccos_one, Real.sin_zero, zero_mul, sub_zero, mul_zero]

/-! ### Counterexamples to the Verbatim Appendix Formula (`paperBlindArea`) -/

private lemma circularSegmentArea_three_three_lt :
    circularSegmentArea 3 3 < (608 / 100 : ℝ) := by
  rw [circularSegmentArea_def, chordAngle_def]
  have hdiv : (3 : ℝ) / (2 * 3) = 1 / 2 := by norm_num
  have harc : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [hdiv, harc, Real.sin_pi_div_three, Real.cos_pi_div_three]
  have hsqrt3 : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith

private lemma paperExcludedArea_three_one_one_three_gt :
    (648 / 100 : ℝ) ≤ paperExcludedArea 3 1 1 3 := by
  rw [paperExcludedArea_def]
  set a_h : ℝ := 1 * 1 / 2
  set b_h : ℝ := 3 / 2
  set c_h : ℝ := Real.sqrt (a_h ^ 2 + b_h ^ 2)
  set y_β : ℝ := (b_h / c_h) * Real.sqrt (3 ^ 2 - b_h ^ 2 - 2 * a_h * 3)
  have hc_pos : 0 < c_h := Real.sqrt_pos.mpr (by positivity)
  have hyβ_nn : 0 ≤ y_β := mul_nonneg (div_nonneg (by positivity) hc_pos.le) (Real.sqrt_nonneg _)
  have hyβ_sq : y_β ^ 2 = 27 / 8 := by
    simp only [y_β, mul_pow, div_pow]
    have hc_sq : c_h ^ 2 = 10 / 4 := by
      simp only [c_h, a_h, b_h]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hr_sq : Real.sqrt (3 ^ 2 - b_h ^ 2 - 2 * a_h * 3) ^ 2 = 15 / 4 := by
      simp only [a_h, b_h]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hc_sq, hr_sq]
    simp only [b_h]
    norm_num
  have hyβ_ge : (9 / 5 : ℝ) ≤ y_β := by
    rw [← sq_le_sq₀ (by norm_num) hyβ_nn, hyβ_sq]
    norm_num
  have hyβ_le : y_β ≤ 2 := by
    rw [← sq_le_sq₀ hyβ_nn (by norm_num), hyβ_sq]
    norm_num
  let g : ℝ → ℝ := fun y ↦
    2 * Real.sqrt (3 ^ 2 - y ^ 2) -
      1 * 1 * Real.sqrt (1 + y ^ 2 / (3 ^ 2 - (1 / 4 : ℝ) * 1 ^ 2 * 1 ^ 2))
  have hg_cont : Continuous g := by
    simp only [g]
    fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := 9 / 5) (c := y_β)
    (hg_cont.intervalIntegrable 0 (9 / 5))
    (hg_cont.intervalIntegrable (9 / 5) y_β)
  change (648 / 100 : ℝ) ≤ ∫ y in (0 : ℝ)..y_β, g y
  rw [← hsplit]
  have hhead : (648 / 100 : ℝ) ≤ ∫ y in (0 : ℝ)..(9 / 5), g y := by
    have hconst : ∫ _ in (0 : ℝ)..(9 / 5), (18 / 5 : ℝ) = 648 / 100 := by
      rw [intervalIntegral.integral_const]
      norm_num
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
      intervalIntegrable_const (hg_cont.intervalIntegrable 0 (9 / 5)) ?_
    intro y hy
    have hy_sq : y ^ 2 ≤ 81 / 25 := by nlinarith [hy.1, hy.2]
    have h1 : (12 / 5 : ℝ) ≤ Real.sqrt (3 ^ 2 - y ^ 2) :=
      Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have h2 : Real.sqrt (1 + y ^ 2 / (3 ^ 2 - (1 / 4 : ℝ) * 1 ^ 2 * 1 ^ 2)) ≤ 6 / 5 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith⟩
    simp only [g, one_mul]
    linarith
  have htail : 0 ≤ ∫ y in (9 / 5 : ℝ)..y_β, g y := by
    have h0 : (0 : ℝ) = ∫ _ in (9 / 5 : ℝ)..y_β, (0 : ℝ) :=
      intervalIntegral.integral_zero.symm
    rw [h0]
    refine intervalIntegral.integral_mono_on (μ := volume) hyβ_ge
      intervalIntegrable_const (hg_cont.intervalIntegrable (9 / 5) y_β) ?_
    intro y hy
    have hy_le2 : y ≤ 2 := hy.2.trans hyβ_le
    have hy_sq : y ^ 2 ≤ 4 := by nlinarith [hy.1, hy_le2]
    have h1 : (2 : ℝ) ≤ Real.sqrt (3 ^ 2 - y ^ 2) :=
      Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have h2 : Real.sqrt (1 + y ^ 2 / (3 ^ 2 - (1 / 4 : ℝ) * 1 ^ 2 * 1 ^ 2)) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith⟩
    dsimp only [g]
    rw [one_mul, one_mul, sub_nonneg]
    exact h2.trans (by linarith [h1])
  linarith

/-- Concrete counterexample to the unedited closed-form blind-area formula: at valid physical
parameters `r = 3`, `ω = 1`, `d = 3` (`0 < ω < r` and `ω < d < 2 r - ω`), evaluating
`paperBlindArea` yields a strictly negative number both under normalized speed `v_u = 1` and when
substituting `L_max = 1 / 340` at ultrasound speed `v_u = 340` (`L_max v_u = 1`). -/
theorem paperBlindArea_neg_counterexample :
    paperBlindArea 3 1 1 3 < 0 ∧ paperBlindArea 3 (1 / 340) 340 3 < 0 := by
  have h1 : paperBlindArea 3 1 1 3 < 0 := by
    rw [paperBlindArea_def]
    have hc1 : ¬(2 * (3 : ℝ) < 3) := by norm_num
    have hc2 : ¬(2 * (3 : ℝ) - 1 ≤ 3) := by norm_num
    have hc3 : (1 : ℝ) < 3 := by norm_num
    simp only [hc1, hc2, hc3, ↓reduceIte]
    linarith [circularSegmentArea_three_three_lt, paperExcludedArea_three_one_one_three_gt]
  refine ⟨h1, ?_⟩
  have heq : paperBlindArea 3 (1 / 340) 340 3 = paperBlindArea 3 1 1 3 := by
    rw [paperBlindArea_def, paperBlindArea_def]
    have hc1 : ¬(2 * (3 : ℝ) < 3) := by norm_num
    have hc2 : ¬(2 * (3 : ℝ) - 1 / 340 ≤ 3) := by norm_num
    have hc3 : (1 / 340 : ℝ) < 3 := by norm_num
    have hc2' : ¬(2 * (3 : ℝ) - 1 ≤ 3) := by norm_num
    have hc3' : (1 : ℝ) < 3 := by norm_num
    simp only [hc1, hc2, hc3, hc2', hc3', ↓reduceIte]
    congr 1
    rw [paperExcludedArea_def, paperExcludedArea_def]
    norm_num
  rwa [heq]

/-- At valid physical parameters `r = 3`, `ω = 1`, and targets `a₀ = (-3 / 2, 0)`,
`b₀ = (3 / 2, 0)` at separation `d = 3` (`0 < ω < r` and `ω < d < 2 r - ω`), the verbatim Appendix
expression `paperBlindArea 3 1 v_u 3` disagrees with the true Lebesgue area
`blindArea 3 1 a₀ b₀` for both `v_u = 1` and `v_u = 340` (at `v_u = 340`, the Appendix radicand
`r² - b_h² - 2 a_h r` is strictly negative). -/
theorem paperBlindArea_ne_blindArea :
    let a₀ := planarPoint (-3 / 2) 0
    let b₀ := planarPoint (3 / 2) 0
    dist a₀ b₀ = 3 ∧
      paperBlindArea 3 1 1 3 ≠ blindArea 3 1 a₀ b₀ ∧
      (3 : ℝ) ^ 2 - (3 / 2 : ℝ) ^ 2 - 2 * (340 * 1 / 2 : ℝ) * 3 < 0 ∧
      paperBlindArea 3 1 340 3 ≠ blindArea 3 1 a₀ b₀ := by
  set a₀ := planarPoint (-3 / 2) 0
  set b₀ := planarPoint (3 / 2) 0
  have hdist : dist a₀ b₀ = 3 := by
    rw [dist_planarPoint]
    have : (-3 / 2 - 3 / 2 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2 = 3 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hne_ab : a₀ ≠ b₀ := by
    intro heq
    rw [heq, dist_self] at hdist
    norm_num at hdist
  refine ⟨hdist, ?_, by norm_num, ?_⟩
  · intro heq
    have hlt := paperBlindArea_neg_counterexample.1
    have hnn := blindArea_nonneg 3 1 a₀ b₀
    linarith
  · have hpap340 : paperBlindArea 3 1 340 3 = circularSegmentArea 3 3 := by
      rw [paperBlindArea_def, paperExcludedArea_def]
      have hc1 : ¬(2 * (3 : ℝ) < 3) := by norm_num
      have hc2 : ¬(2 * (3 : ℝ) - 1 ≤ 3) := by norm_num
      have hc3 : (1 : ℝ) < 3 := by norm_num
      simp only [hc1, hc2, hc3, ↓reduceIte]
      have hrad_neg : (3 : ℝ) ^ 2 - (3 / 2 : ℝ) ^ 2 - 2 * (340 * 1 / 2) * 3 ≤ 0 := by norm_num
      rw [Real.sqrt_eq_zero_of_nonpos hrad_neg, mul_zero, intervalIntegral.integral_same, sub_zero]
    have htrue : blindArea 3 1 a₀ b₀ = circularSegmentArea 3 3 - repairedExcludedArea 3 1 3 := by
      rw [blindArea_eq_repairedBlindArea (by norm_num) (by norm_num) hne_ab, hdist,
        repairedBlindArea_def]
      have hc1 : ¬(2 * (3 : ℝ) < 3) := by norm_num
      have hc2 : ¬(2 * (3 : ℝ) - 1 ≤ 3) := by norm_num
      have hc3 : (1 : ℝ) < 3 := by norm_num
      simp only [hc1, hc2, hc3, ↓reduceIte]
    have hexcl_pos : 0 < repairedExcludedArea 3 1 3 := by
      rw [repairedExcludedArea_def]
      set y_β := hyperbolaCircleInterY 3 1 3
      have hyβ_sq : y_β ^ 2 = 32 / 9 := by
        simp only [y_β, hyperbolaCircleInterY_def]
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      have hyβ_nn : 0 ≤ y_β := by
        simp only [y_β, hyperbolaCircleInterY_def]
        exact Real.sqrt_nonneg _
      have hyβ_ge1 : 1 ≤ y_β := by
        rw [← sq_le_sq₀ (by norm_num) hyβ_nn, hyβ_sq]
        norm_num
      have hyβ_le2 : y_β ≤ 2 := by
        rw [← sq_le_sq₀ hyβ_nn (by norm_num), hyβ_sq]
        norm_num
      let f : ℝ → ℝ := fun y ↦
        2 * Real.sqrt (3 ^ 2 - y ^ 2) - 3 -
          1 * Real.sqrt (1 + y ^ 2 / ((3 / 2 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2))
      have hf_cont : Continuous f := by
        simp only [f]
        fun_prop
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := 1) (c := y_β)
        (hf_cont.intervalIntegrable 0 1) (hf_cont.intervalIntegrable 1 y_β)
      change 0 < ∫ y in (0 : ℝ)..y_β, f y
      rw [← hsplit]
      have hhead_pos : (1 / 2 : ℝ) ≤ ∫ y in (0 : ℝ)..1, f y := by
        have hc : ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) = 1 / 2 := by
          rw [intervalIntegral.integral_const]
          norm_num
        rw [← hc]
        refine intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
          intervalIntegrable_const (hf_cont.intervalIntegrable 0 1) ?_
        intro y hy
        have hy_sq : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
        have h1 : (5 / 2 : ℝ) ≤ Real.sqrt (3 ^ 2 - y ^ 2) :=
          Real.le_sqrt_of_sq_le (by norm_num; linarith)
        have h2 : Real.sqrt (1 + y ^ 2 / ((3 / 2 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2)) ≤ 3 / 2 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith⟩
        simp only [f, one_mul]
        linarith
      have htail_nn : 0 ≤ ∫ y in (1 : ℝ)..y_β, f y := by
        have h0 : (0 : ℝ) = ∫ _ in (1 : ℝ)..y_β, (0 : ℝ) :=
          intervalIntegral.integral_zero.symm
        rw [h0]
        refine intervalIntegral.integral_mono_on (μ := volume) hyβ_ge1
          intervalIntegrable_const (hf_cont.intervalIntegrable 1 y_β) ?_
        intro y hy
        have hy_nn : 0 ≤ y := by linarith [hy.1]
        have hy_r : y ≤ 3 := by linarith [hy.2, hyβ_le2]
        have hle := (xHyp_le_cap_iff (r := 3) (ω := 1) (d := 3)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) hy_nn hy_r).mpr hy.2
        simp only [xHyp, f, one_mul] at hle ⊢
        linarith
      linarith
    intro heq
    linarith [hpap340, htrue, hexcl_pos]

end Papers.arxiv_1312_5138
