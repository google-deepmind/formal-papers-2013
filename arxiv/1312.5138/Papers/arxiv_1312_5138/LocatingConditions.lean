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
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import Papers.arxiv_1312_5138.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Poisson.Tail
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Papers.arxiv_1312_5138.Ranging

/-!
# Conditions for Chorus Locating and Three-Receiver Coverage

This module formalizes the multi-target blind-region algebra, inscribed-disk TOA detectable region
(TDR) area bounds, and homogeneous planar Poisson receiver coverage bounds from Section IV of
Lei Song and Yongcai Wang, *Locating Multiple Ultrasound Targets in Chorus* (`arXiv:1312.5138v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1312.5138».blindRegion_self_empty`,
  `Papers.«arxiv-1312.5138».blindRegionSet_eq_biUnion_diff_singleton`,
  `Papers.«arxiv-1312.5138».blindRegionSet_congr_ne_self`,
  `Papers.«arxiv-1312.5138».toaDetectableRegion_congr_ne_self`: self-blindness vanishing and
  invariance of the multi-target blind region and TDR under adding or removing the target itself.
- `Papers.«arxiv-1312.5138».measurableSet_blindRegionSet`,
  `Papers.«arxiv-1312.5138».measurableSet_toaDetectableRegion`,
  `Papers.«arxiv-1312.5138».tdrArea_eq_audible_sub_blind`,
  `Papers.«arxiv-1312.5138».blindAreaSet_le_sum_blindArea`,
  `Papers.«arxiv-1312.5138».blindAreaSet_eq_sum_blindArea`: measurability, finite volume,
  audible-minus-blind area decomposition, subadditivity, and disjoint additivity of multi-target
  blind areas.
- `Papers.«arxiv-1312.5138».mem_toaDetectableRegion_iff_nonmasking`,
  `Papers.«arxiv-1312.5138».canDetectTwoTOAs_of_mem_toaDetectableRegion`: physical non-masking
  characterization of receiver locations in the TDR.
- `Papers.«arxiv-1312.5138».closedBall_subset_toaDetectableRegion`,
  `Papers.«arxiv-1312.5138».closedBall_half_subset_toaDetectableRegion`,
  `Papers.«arxiv-1312.5138».pi_mul_min_sq_le_tdrArea`,
  `Papers.«arxiv-1312.5138».pi_mul_half_sq_le_tdrArea`,
  `Papers.«arxiv-1312.5138».monotoneOn_pi_mul_half_sq`: inscribed-disk inclusion inside the TDR,
  the `π (d / 2)²` lower bound on TDR area, and monotonicity in target separation `d`.
- `Papers.«arxiv-1312.5138».regularizedGamma_three_eq_poissonAtLeastThreeProb`,
  `Papers.«arxiv-1312.5138».measureReal_three_le_of_isPoissonRandomMeasure`,
  `Papers.«arxiv-1312.5138».measureReal_three_le_homogeneous_planar`: exact three-or-more count
  tail formula for general and homogeneous planar Poisson random measures.
- `Papers.«arxiv-1312.5138».repairedThreeReceiverLowerBound_le_prob_tdr`,
  `Papers.«arxiv-1312.5138».repairedThreeReceiverLowerBound_le_prob_tdr_of_pairwise_lt`,
  `Papers.«arxiv-1312.5138».repairedThreeReceiverLowerBound_le_poissonLaw_tdr`: repaired lower
  bound on the probability of observing at least three Poisson-distributed receivers in the TDR
  under `0 ≤ d ≤ 2 r`.
- `Papers.«arxiv-1312.5138».paperThreeReceiverLowerBound_gt_prob_tdr_counterexample`,
  `Papers.«arxiv-1312.5138».repairedThreeReceiverLowerBound_gt_prob_tdr_of_two_mul_lt`: concrete
  disproof of the unedited exponent `λ π d² / 2` even when `0 < d < 2 r`, and sharpness of the
  radius cap `d ≤ 2 r` for the repaired bound.

## Source correspondence

- `chorus-2.tex` lines 631–650 (Eq. (3) and multi-target TDR set/area relations):
  `blindRegion_self_empty`, `blindRegionSet_eq_biUnion_diff_singleton`,
  `measurableSet_blindRegionSet`, `measurableSet_toaDetectableRegion`,
  `tdrArea_eq_audible_sub_blind`, `blindAreaSet_le_sum_blindArea`, `blindAreaSet_eq_sum_blindArea`.
- `chorus-2.tex` lines 644–648 (Eq. (4): inscribed circle of radius `d / 2` and TDR area bound):
  `closedBall_subset_toaDetectableRegion`, `closedBall_half_subset_toaDetectableRegion`,
  `pi_mul_min_sq_le_tdrArea`, `pi_mul_half_sq_le_tdrArea`,
  `pi_mul_half_sq_le_tdrArea_of_pairwise`, `monotoneOn_pi_mul_half_sq`.
- `chorus-2.tex` lines 709–722 (Eq. (5) and Theorem 2, Eq. (6)):
  `measureReal_three_le_homogeneous_planar`, `repairedThreeReceiverLowerBound_le_prob_tdr`,
  `repairedThreeReceiverLowerBound_le_prob_tdr_of_pairwise_lt`,
  `repairedThreeReceiverLowerBound_le_poissonLaw_tdr`,
  `paperThreeReceiverLowerBound_gt_prob_tdr_counterexample`,
  `repairedThreeReceiverLowerBound_gt_prob_tdr_of_two_mul_lt`.

## Formalization Notes

In `arXiv:1312.5138v1` lines 709–720 (Eq. (5) and Theorem 2, Eq. (6)), substituting the
inscribed-disk area `π (d / 2)² = π d² / 4` into the Poisson `≥ 3` tail
`1 - e^{-μ} (1 + μ + μ² / 2)` yields mean `μ = λ π d² / 4` (`repairedThreeReceiverLowerBound`),
whereas the printed display writes `μ = λ π d² / 2` (`paperThreeReceiverLowerBound`). In addition,
the inscribed circle of radius `d / 2` lies inside the audible disk of radius `r` only when
`d ≤ 2 r`. Both statement discrepancies are documented in `Papers/arxiv-1312.5138/README.md`
(`## Formalization Notes`) and witnessed below by
`paperThreeReceiverLowerBound_gt_prob_tdr_counterexample` and
`repairedThreeReceiverLowerBound_gt_prob_tdr_of_two_mul_lt`.
-/

public section

namespace Papers.arxiv_1312_5138

open EuclideanGeometry Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### Multi-Target Blind Region & TDR Set/Area Algebra -/

/-- No target masks itself: the blind region of `x_a` caused by `x_a` itself is empty. -/
@[simp]
theorem blindRegion_self_empty (r ω : ℝ) (x_a : Plane) :
    blindRegion r ω x_a x_a = ∅ := by
  ext x
  simp

/-- The planar Lebesgue area of a target's self-blind region vanishes. -/
@[simp]
theorem blindArea_self_zero (r ω : ℝ) (x_a : Plane) :
    blindArea r ω x_a x_a = 0 := by
  rw [blindArea_def, blindRegion_self_empty, measureReal_empty]

/-- With no concurrent interferers, the multi-target blind region is empty. -/
@[simp]
theorem blindRegionSet_empty (r ω : ℝ) (x_a : Plane) :
    blindRegionSet r ω x_a ∅ = ∅ := by
  rw [blindRegionSet_def]
  simp

/-- The multi-target blind region caused solely by the target itself is empty. -/
@[simp]
theorem blindRegionSet_singleton_self (r ω : ℝ) (x_a : Plane) :
    blindRegionSet r ω x_a {x_a} = ∅ := by
  ext x
  simp

/-- Because `blindRegion r ω x_a x_a = ∅`, the multi-target blind region caused by `T` coincides
with the union restricted to concurrent interferers in `(T : Set Plane) \ {x_a}`. -/
theorem blindRegionSet_eq_biUnion_diff_singleton (r ω : ℝ) (x_a : Plane) (T : Finset Plane) :
    blindRegionSet r ω x_a T = ⋃ x_s ∈ (T : Set Plane) \ {x_a}, blindRegion r ω x_a x_s := by
  ext x
  simp only [mem_blindRegionSet_iff, mem_iUnion, mem_sdiff, Finset.mem_coe, mem_singleton_iff,
    exists_prop]
  constructor
  · rintro ⟨x_s, hT, hx⟩
    refine ⟨x_s, ⟨hT, ?_⟩, hx⟩
    rintro rfl
    simp at hx
  · rintro ⟨x_s, ⟨hT, _⟩, hx⟩
    exact ⟨x_s, hT, hx⟩

/-- Two finite target sets that contain the same interferers distinct from `x_a` induce identical
multi-target blind regions for `x_a`. -/
theorem blindRegionSet_congr_ne_self {r ω : ℝ} {x_a : Plane} {T₁ T₂ : Finset Plane}
    (h : ∀ x_s, x_s ≠ x_a → (x_s ∈ T₁ ↔ x_s ∈ T₂)) :
    blindRegionSet r ω x_a T₁ = blindRegionSet r ω x_a T₂ := by
  rw [blindRegionSet_eq_biUnion_diff_singleton, blindRegionSet_eq_biUnion_diff_singleton]
  ext x
  simp only [mem_iUnion, mem_sdiff, Finset.mem_coe, mem_singleton_iff, exists_prop]
  constructor <;> rintro ⟨x_s, ⟨hmem, hne⟩, hx⟩
  · exact ⟨x_s, ⟨(h x_s hne).mp hmem, hne⟩, hx⟩
  · exact ⟨x_s, ⟨(h x_s hne).mpr hmem, hne⟩, hx⟩

/-- Adding or removing `x_a` itself from the interfering target set leaves the TOA detectable
region of `x_a` unchanged. -/
theorem toaDetectableRegion_congr_ne_self {r ω : ℝ} {x_a : Plane} {T₁ T₂ : Finset Plane}
    (h : ∀ x_s, x_s ≠ x_a → (x_s ∈ T₁ ↔ x_s ∈ T₂)) :
    toaDetectableRegion r ω x_a T₁ = toaDetectableRegion r ω x_a T₂ := by
  rw [toaDetectableRegion_def, toaDetectableRegion_def, blindRegionSet_congr_ne_self h]

/-- Adding or removing `x_a` itself from the interfering target set leaves the multi-target blind
area of `x_a` unchanged. -/
theorem blindAreaSet_congr_ne_self {r ω : ℝ} {x_a : Plane} {T₁ T₂ : Finset Plane}
    (h : ∀ x_s, x_s ≠ x_a → (x_s ∈ T₁ ↔ x_s ∈ T₂)) :
    blindAreaSet r ω x_a T₁ = blindAreaSet r ω x_a T₂ := by
  rw [blindAreaSet_def, blindAreaSet_def, blindRegionSet_congr_ne_self h]

/-- Adding or removing `x_a` itself from the interfering target set leaves the TDR area of `x_a`
unchanged. -/
theorem tdrArea_congr_ne_self {r ω : ℝ} {x_a : Plane} {T₁ T₂ : Finset Plane}
    (h : ∀ x_s, x_s ≠ x_a → (x_s ∈ T₁ ↔ x_s ∈ T₂)) :
    tdrArea r ω x_a T₁ = tdrArea r ω x_a T₂ := by
  rw [tdrArea_def, tdrArea_def, toaDetectableRegion_congr_ne_self h]

/-- The audible region `audibleRegion r x_a` is Borel measurable in `Plane`. -/
theorem measurableSet_audibleRegion (r : ℝ) (x_a : Plane) :
    MeasurableSet (audibleRegion r x_a) := by
  rw [audibleRegion_def]
  exact measurableSet_closedBall

/-- The multi-target blind region `blindRegionSet r ω x_a T` is Borel measurable in `Plane`. -/
theorem measurableSet_blindRegionSet (r ω : ℝ) (x_a : Plane) (T : Finset Plane) :
    MeasurableSet (blindRegionSet r ω x_a T) := by
  rw [blindRegionSet_def]
  exact T.measurableSet_biUnion fun x_s _ ↦ measurableSet_blindRegion r ω x_a x_s

/-- The TOA detectable region `toaDetectableRegion r ω x_a T` is Borel measurable in `Plane`. -/
theorem measurableSet_toaDetectableRegion (r ω : ℝ) (x_a : Plane) (T : Finset Plane) :
    MeasurableSet (toaDetectableRegion r ω x_a T) := by
  rw [toaDetectableRegion_def]
  exact (measurableSet_audibleRegion r x_a).diff (measurableSet_blindRegionSet r ω x_a T)

/-- The multi-target blind region of `x_a` is contained in `x_a`'s audible disk. -/
theorem blindRegionSet_subset_audibleRegion (r ω : ℝ) (x_a : Plane) (T : Finset Plane) :
    blindRegionSet r ω x_a T ⊆ audibleRegion r x_a := by
  intro x hx
  rcases mem_blindRegionSet_iff.mp hx with ⟨x_s, _, hxs⟩
  exact blindRegion_subset_audibleRegion r ω x_a x_s hxs

/-- The TOA detectable region of `x_a` is contained in `x_a`'s audible disk. -/
theorem toaDetectableRegion_subset_audibleRegion (r ω : ℝ) (x_a : Plane) (T : Finset Plane) :
    toaDetectableRegion r ω x_a T ⊆ audibleRegion r x_a := by
  rw [toaDetectableRegion_def]
  exact sdiff_subset

/-- Planar Lebesgue measure of `audibleRegion r x_a` in `ℝ≥0∞`. -/
theorem volume_audibleRegion (r : ℝ) (x_a : Plane) :
    (volume : Measure Plane) (audibleRegion r x_a) =
      ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi := by
  rw [audibleRegion_def, EuclideanSpace.volume_closedBall_fin_two]

/-- Real-valued planar Lebesgue area `π r²` of `audibleRegion r x_a` for `0 ≤ r`. -/
theorem volume_real_audibleRegion {r : ℝ} (hr : 0 ≤ r) (x_a : Plane) :
    (volume : Measure Plane).real (audibleRegion r x_a) = Real.pi * r ^ 2 := by
  rw [Measure.real_def, volume_audibleRegion, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_nonneg, mul_comm]

/-- The audible disk has finite planar Lebesgue measure. -/
theorem volume_audibleRegion_lt_top (r : ℝ) (x_a : Plane) :
    (volume : Measure Plane) (audibleRegion r x_a) < ⊤ := by
  rw [audibleRegion_def]
  exact measure_closedBall_lt_top

/-- The multi-target blind region has finite planar Lebesgue measure. -/
theorem volume_blindRegionSet_lt_top (r ω : ℝ) (x_a : Plane) (T : Finset Plane) :
    (volume : Measure Plane) (blindRegionSet r ω x_a T) < ⊤ :=
  (measure_mono (blindRegionSet_subset_audibleRegion r ω x_a T)).trans_lt
    (volume_audibleRegion_lt_top r x_a)

/-- The TOA detectable region has finite planar Lebesgue measure. -/
theorem volume_toaDetectableRegion_lt_top (r ω : ℝ) (x_a : Plane) (T : Finset Plane) :
    (volume : Measure Plane) (toaDetectableRegion r ω x_a T) < ⊤ :=
  (measure_mono (toaDetectableRegion_subset_audibleRegion r ω x_a T)).trans_lt
    (volume_audibleRegion_lt_top r x_a)

/-- For `0 ≤ r`, the TDR area equals the audible disk area `π r²` minus the multi-target blind
area. -/
theorem tdrArea_eq_audible_sub_blind {r : ℝ} (hr : 0 ≤ r) (ω : ℝ) (x_a : Plane)
    (T : Finset Plane) :
    tdrArea r ω x_a T = Real.pi * r ^ 2 - blindAreaSet r ω x_a T := by
  rw [tdrArea_def, toaDetectableRegion_def, blindAreaSet_def,
    measureReal_sdiff (blindRegionSet_subset_audibleRegion r ω x_a T)
      (measurableSet_blindRegionSet r ω x_a T) (volume_audibleRegion_lt_top r x_a).ne,
    volume_real_audibleRegion hr x_a]

/-- For `0 ≤ r`, the TDR area of any target is bounded above by its audible disk area `π r²`. -/
theorem tdrArea_le_pi_mul_sq {r : ℝ} (hr : 0 ≤ r) (ω : ℝ) (x_a : Plane) (T : Finset Plane) :
    tdrArea r ω x_a T ≤ Real.pi * r ^ 2 := by
  rw [tdrArea_eq_audible_sub_blind hr, sub_le_self_iff, blindAreaSet_def]
  exact measureReal_nonneg

/-- Finite subadditivity of the multi-target blind area across individual interferers in `T`. -/
theorem blindAreaSet_le_sum_blindArea (r ω : ℝ) (x_a : Plane) (T : Finset Plane) :
    blindAreaSet r ω x_a T ≤ ∑ x_s ∈ T, blindArea r ω x_a x_s := by
  rw [blindAreaSet_def, blindRegionSet_def]
  simpa only [blindArea_def] using
    (measureReal_biUnion_finset_le T fun x_s ↦ blindRegion r ω x_a x_s :
      (volume : Measure Plane).real (⋃ x_s ∈ T, blindRegion r ω x_a x_s) ≤ _)

/-- When the individual blind regions caused by interferers in `T` are pairwise disjoint, the
multi-target blind area equals the sum of the individual blind areas. -/
theorem blindAreaSet_eq_sum_blindArea {r ω : ℝ} {x_a : Plane} {T : Finset Plane}
    (hdisj : (T : Set Plane).Pairwise (Disjoint on fun x_s ↦ blindRegion r ω x_a x_s)) :
    blindAreaSet r ω x_a T = ∑ x_s ∈ T, blindArea r ω x_a x_s := by
  rw [blindAreaSet_def, blindRegionSet_def]
  have hfin : ∀ x_s ∈ T, (volume : Measure Plane) (blindRegion r ω x_a x_s) ≠ ⊤ := fun x_s _ ↦
    ((measure_mono (blindRegion_subset_audibleRegion r ω x_a x_s)).trans_lt
      (volume_audibleRegion_lt_top r x_a)).ne
  simpa only [blindArea_def] using
    measureReal_biUnion_finset hdisj (fun x_s _ ↦ measurableSet_blindRegion r ω x_a x_s) hfin

/-- Physical non-masking characterization of the TOA detectable region: a receiver at `x` belongs
to `toaDetectableRegion r ω x_a T` if and only if `x` lies within audible range `r` of `x_a` and,
for every concurrent target `x_s ∈ T`, either `x_a` is at least as close to `x` as `x_s` or `x_a`'s
wavefront arrives strictly more than `ω` behind `x_s`'s wavefront. -/
theorem mem_toaDetectableRegion_iff_nonmasking {r ω : ℝ} {x_a x : Plane} {T : Finset Plane} :
    x ∈ toaDetectableRegion r ω x_a T ↔
      dist x x_a ≤ r ∧ ∀ x_s ∈ T, dist x x_a ≤ dist x x_s ∨ ω < dist x x_a - dist x x_s := by
  simp only [mem_toaDetectableRegion_iff, mem_audibleRegion_iff, mem_blindRegionSet_iff,
    mem_blindRegion_iff]
  push Not
  constructor
  · rintro ⟨hr, hno⟩
    refine ⟨hr, fun x_s hx_s ↦ ?_⟩
    rcases le_or_gt (dist x x_a) (dist x x_s) with hle | hgt
    · exact Or.inl hle
    · exact Or.inr (hno x_s hx_s hr (sub_pos.mpr hgt))
  · rintro ⟨hr, hcond⟩
    refine ⟨hr, fun x_s hx_s _ hpos ↦ ?_⟩
    rcases hcond x_s hx_s with hle | hgt
    · linarith
    · exact hgt

/-- If a receiver `x` lies in `toaDetectableRegion r ω x_a T` and an audible interferer `x_s ∈ T`
is strictly closer to `x` than `x_a`, then `x` satisfies the conflict-free two-target TOA condition
`CanDetectTwoTOAs r ω x_a x_s x`. -/
theorem canDetectTwoTOAs_of_mem_toaDetectableRegion {r ω : ℝ} {x_a x_s x : Plane}
    {T : Finset Plane} (hx : x ∈ toaDetectableRegion r ω x_a T) (hxs_mem : x_s ∈ T)
    (hxs_aud : dist x x_s ≤ r) (hcloser : dist x x_s < dist x x_a) :
    CanDetectTwoTOAs r ω x_a x_s x := by
  rcases mem_toaDetectableRegion_iff_nonmasking.mp hx with ⟨hxa_aud, hnonmask⟩
  rw [canDetectTwoTOAs_iff]
  have hsep : ω < dist x x_a - dist x x_s := by
    rcases hnonmask x_s hxs_mem with hle | hgt
    · linarith
    · exact hgt
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_comm x_a x, dist_comm x_s x]
    exact hsep.trans_le (le_abs_self _)
  · rwa [dist_comm]
  · rwa [dist_comm]

/-! ### Inscribed Disk Inclusion & Multi-Target TDR Area Lower Bound -/

/-- Whenever every concurrent interferer `x_s ∈ T` distinct from `x_a` is at distance at least `d`
from `x_a`, the closed disk around `x_a` of radius `min r (d / 2)` lies entirely inside
`toaDetectableRegion r ω x_a T`: every point in that disk is audible to `x_a` and closer to `x_a`
than to any other target in `T`. -/
theorem closedBall_subset_toaDetectableRegion {r ω d : ℝ} {x_a : Plane} {T : Finset Plane}
    (hsep : ∀ x_s ∈ T, x_s ≠ x_a → d ≤ dist x_a x_s) :
    closedBall x_a (min r (d / 2)) ⊆ toaDetectableRegion r ω x_a T := by
  intro x hx
  rw [mem_closedBall, le_min_iff] at hx
  rw [mem_toaDetectableRegion_iff_nonmasking]
  refine ⟨hx.1, fun x_s hx_s ↦ Or.inl ?_⟩
  by_cases hne : x_s = x_a
  · subst hne
    exact le_rfl
  · have htri : dist x_a x_s ≤ dist x x_a + dist x x_s := by
      simpa only [dist_comm x_a x] using dist_triangle x_a x x_s
    linarith [hsep x_s hx_s hne, hx.2]

/-- Under `d ≤ 2 * r` and pairwise separation `d ≤ dist x_a x_s` from every distinct interferer in
`T`, the inscribed closed disk `closedBall x_a (d / 2)` is contained in
`toaDetectableRegion r ω x_a T`. -/
theorem closedBall_half_subset_toaDetectableRegion {r ω d : ℝ} {x_a : Plane} {T : Finset Plane}
    (hdr : d ≤ 2 * r) (hsep : ∀ x_s ∈ T, x_s ≠ x_a → d ≤ dist x_a x_s) :
    closedBall x_a (d / 2) ⊆ toaDetectableRegion r ω x_a T := by
  have hmin : min r (d / 2) = d / 2 := min_eq_right (by linarith)
  simpa only [hmin] using closedBall_subset_toaDetectableRegion (r := r) (ω := ω) hsep

/-- General inscribed-disk lower bound `π (min r (d / 2))² ≤ tdrArea r ω x_a T` valid for all
`0 ≤ r` and `0 ≤ d` without assuming `d ≤ 2 * r`. -/
theorem pi_mul_min_sq_le_tdrArea {r ω d : ℝ} {x_a : Plane} {T : Finset Plane}
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hsep : ∀ x_s ∈ T, x_s ≠ x_a → d ≤ dist x_a x_s) :
    Real.pi * (min r (d / 2)) ^ 2 ≤ tdrArea r ω x_a T := by
  have hmin_nonneg : 0 ≤ min r (d / 2) := le_min hr (by positivity)
  have hvol : (volume : Measure Plane).real (closedBall x_a (min r (d / 2))) =
      Real.pi * (min r (d / 2)) ^ 2 := by
    rw [Measure.real_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hmin_nonneg,
      ENNReal.toReal_ofReal Real.pi_nonneg, mul_comm]
  rw [← hvol, tdrArea_def]
  exact measureReal_mono (closedBall_subset_toaDetectableRegion hsep)
    (volume_toaDetectableRegion_lt_top r ω x_a T).ne

/-- Inscribed-disk lower bound `π (d / 2)² ≤ tdrArea r ω x_a T` when `0 ≤ d ≤ 2 * r` and every
distinct interferer in `T` lies at distance at least `d` from `x_a`. -/
theorem pi_mul_half_sq_le_tdrArea {r ω d : ℝ} {x_a : Plane} {T : Finset Plane}
    (hd : 0 ≤ d) (hdr : d ≤ 2 * r) (hsep : ∀ x_s ∈ T, x_s ≠ x_a → d ≤ dist x_a x_s) :
    Real.pi * (d / 2) ^ 2 ≤ tdrArea r ω x_a T := by
  have hr : 0 ≤ r := by linarith
  have hmin : min r (d / 2) = d / 2 := min_eq_right (by linarith)
  simpa only [hmin] using pi_mul_min_sq_le_tdrArea (r := r) (ω := ω) hr hd hsep

/-- Inscribed-disk lower bound `π (d / 2)² ≤ tdrArea r ω x_a T` under strict pairwise separation
`d < dist u v` across all targets in `insert x_a (T : Set Plane)`. -/
theorem pi_mul_half_sq_le_tdrArea_of_pairwise {r ω d : ℝ} {x_a : Plane} {T : Finset Plane}
    (hd : 0 ≤ d) (hdr : d ≤ 2 * r)
    (hsep : (insert x_a (T : Set Plane)).Pairwise fun u v ↦ d < dist u v) :
    Real.pi * (d / 2) ^ 2 ≤ tdrArea r ω x_a T := by
  apply pi_mul_half_sq_le_tdrArea hd hdr
  intro x_s hx_s hne
  have hmem : x_s ∈ insert x_a (T : Set Plane) := mem_insert_of_mem x_a hx_s
  exact (hsep (mem_insert x_a _) hmem hne.symm).le

/-- The inscribed-disk lower-bound area `d ↦ π (d / 2)²` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_pi_mul_half_sq :
    StrictMonoOn (fun d : ℝ ↦ Real.pi * (d / 2) ^ 2) (Ici 0) := by
  intro a ha b hb hab
  have ha2 : 0 ≤ a / 2 := div_nonneg ha zero_le_two
  have hab2 : a / 2 < b / 2 := div_lt_div_of_pos_right hab zero_lt_two
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab2 ha2 (by decide)) Real.pi_pos

/-- The inscribed-disk lower-bound area `d ↦ π (d / 2)²` is monotone non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_pi_mul_half_sq :
    MonotoneOn (fun d : ℝ ↦ Real.pi * (d / 2) ^ 2) (Ici 0) :=
  strictMonoOn_pi_mul_half_sq.monotoneOn

/-! ### Homogeneous Planar Poisson Point Process Tail & Three-Receiver Lower Bound -/

/-- For `0 ≤ μ`, the regularized lower incomplete gamma function `TauCeti.regularizedGamma 3 μ`
coincides with the three-or-more Poisson tail `poissonAtLeastThreeProb μ`. -/
theorem regularizedGamma_three_eq_poissonAtLeastThreeProb {μ : ℝ} (hμ : 0 ≤ μ) :
    TauCeti.regularizedGamma 3 μ = poissonAtLeastThreeProb μ := by
  have hcast : TauCeti.regularizedGamma (3 : ℕ) μ =
      1 - Real.exp (-μ) * ∑ j ∈ Finset.range 3, μ ^ j / (Nat.factorial j : ℝ) :=
    TauCeti.regularizedGamma_natCast (by decide) hμ
  norm_num [Finset.sum_range_succ, Nat.factorial] at hcast
  rw [poissonAtLeastThreeProb_def, hcast]

/-- The Poisson three-or-more tail `poissonAtLeastThreeProb` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_poissonAtLeastThreeProb :
    StrictMonoOn poissonAtLeastThreeProb (Ici 0) := by
  intro a ha b hb hab
  rw [← regularizedGamma_three_eq_poissonAtLeastThreeProb ha,
    ← regularizedGamma_three_eq_poissonAtLeastThreeProb hb]
  exact TauCeti.strictMonoOn_regularizedGamma (by positivity) ha hb hab

/-- The Poisson three-or-more tail `poissonAtLeastThreeProb` is monotone non-decreasing on
`[0, ∞)`. -/
theorem monotoneOn_poissonAtLeastThreeProb :
    MonotoneOn poissonAtLeastThreeProb (Ici 0) :=
  strictMonoOn_poissonAtLeastThreeProb.monotoneOn

/-- For `0 ≤ μ`, `poissonAtLeastThreeProb μ` is nonnegative. -/
theorem poissonAtLeastThreeProb_nonneg {μ : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ poissonAtLeastThreeProb μ := by
  rw [← regularizedGamma_three_eq_poissonAtLeastThreeProb hμ]
  exact TauCeti.regularizedGamma_nonneg 3 μ

/-- For `0 ≤ μ`, `poissonAtLeastThreeProb μ` is strictly less than `1`. -/
theorem poissonAtLeastThreeProb_lt_one {μ : ℝ} (hμ : 0 ≤ μ) :
    poissonAtLeastThreeProb μ < 1 := by
  rw [← regularizedGamma_three_eq_poissonAtLeastThreeProb hμ]
  exact TauCeti.regularizedGamma_lt_one 3 μ

/-- Exact three-or-more count probability for any Poisson random measure `N` with intensity `Λ` on
a measurable set `A` of finite intensity:
`P.real {ω₀ | 3 ≤ N ω₀ A} = poissonAtLeastThreeProb (Λ.real A)`. -/
theorem measureReal_three_le_of_isPoissonRandomMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A)
    (hfin : Λ A < ⊤) :
    P.real {ω₀ | 3 ≤ N ω₀ A} = poissonAtLeastThreeProb (Λ.real A) := by
  have hae : ({ω₀ : Ω | 3 ≤ N ω₀ A} : Set Ω) =ᵐ[P] {ω₀ : Ω | 2 < ⌊(N ω₀ A).toNNReal⌋₊} := by
    filter_upwards [hN.ae_natCast_natFloor_eq hA hfin] with ω₀ hfloor
    let k : ℕ := ⌊(N ω₀ A).toNNReal⌋₊
    have hk : (k : ℝ≥0∞) = N ω₀ A := hfloor
    have hiff : (3 : ℝ≥0∞) ≤ (k : ℝ≥0∞) ↔ 3 ≤ k := by norm_cast
    change (3 ≤ N ω₀ A) ↔ (2 < k)
    rw [← hk]
    exact hiff.trans ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [measureReal_congr hae,
    TauCeti.Probability.measureReal_lt_of_hasLaw_poissonMeasure (hN.hasLaw_natFloor hA hfin) 2]
  have hreal : ((Λ A).toNNReal : ℝ) = Λ.real A := by
    rw [Measure.real_def, ENNReal.coe_toNNReal_eq_toReal]
  norm_num [hreal, regularizedGamma_three_eq_poissonAtLeastThreeProb measureReal_nonneg]

/-- For any homogeneous planar Poisson point process of intensity `lam : ℝ≥0` per unit Lebesgue
area and any measurable bounded region `A ⊆ Plane`, the probability of observing at least three
receivers in `A` equals `poissonAtLeastThreeProb (lam * volume.real A)`. -/
theorem measureReal_three_le_homogeneous_planar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure Plane} {lam : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((lam : ℝ≥0∞) • (volume : Measure Plane)))
    {A : Set Plane} (hA : MeasurableSet A) (hfin : (volume : Measure Plane) A < ⊤) :
    P.real {ω₀ | 3 ≤ N ω₀ A} =
      poissonAtLeastThreeProb ((lam : ℝ) * (volume : Measure Plane).real A) := by
  have hΛfin : ((lam : ℝ≥0∞) • (volume : Measure Plane)) A < ⊤ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hfin
  rw [measureReal_three_le_of_isPoissonRandomMeasure hN hA hΛfin,
    measureReal_ennreal_smul_apply, ENNReal.coe_toReal]

/-- The repaired three-receiver lower-bound expression equals `poissonAtLeastThreeProb` evaluated
at the expected inscribed-disk count `lam * (π (d / 2)²)`. -/
theorem repairedThreeReceiverLowerBound_eq_poissonAtLeastThreeProb (lam d : ℝ) :
    repairedThreeReceiverLowerBound lam d =
      poissonAtLeastThreeProb (lam * (Real.pi * (d / 2) ^ 2)) := by
  rw [repairedThreeReceiverLowerBound_def, poissonAtLeastThreeProb_def]
  have hexp : -(lam * (Real.pi * (d / 2) ^ 2)) = -(lam * Real.pi * d ^ 2 / 4) := by ring
  rw [hexp]
  ring

/-- The unedited three-receiver lower-bound expression in `arXiv:1312.5138v1` equals
`poissonAtLeastThreeProb` evaluated at `lam * π * d² / 2` (twice the inscribed-disk mean). -/
theorem paperThreeReceiverLowerBound_eq_poissonAtLeastThreeProb (lam d : ℝ) :
    paperThreeReceiverLowerBound lam d =
      poissonAtLeastThreeProb (lam * Real.pi * d ^ 2 / 2) := by
  rw [paperThreeReceiverLowerBound_def, poissonAtLeastThreeProb_def]
  ring

/-- Repaired three-receiver coverage lower bound: for a homogeneous planar Poisson receiver
process of intensity `lam : ℝ≥0`, if `0 ≤ d ≤ 2 * r` and every concurrent interferer in `T`
distinct from `x_a` lies at distance at least `d` from `x_a`, then the probability that at least
three receivers fall in `toaDetectableRegion r ω x_a T` is at least
`repairedThreeReceiverLowerBound lam d`. -/
theorem repairedThreeReceiverLowerBound_le_prob_tdr {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure Plane} {lam : ℝ≥0} {r ω d : ℝ} {x_a : Plane}
    {T : Finset Plane}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((lam : ℝ≥0∞) • (volume : Measure Plane)))
    (hd : 0 ≤ d) (hdr : d ≤ 2 * r) (hsep : ∀ x_s ∈ T, x_s ≠ x_a → d ≤ dist x_a x_s) :
    repairedThreeReceiverLowerBound (lam : ℝ) d ≤
      P.real {ω₀ | 3 ≤ N ω₀ (toaDetectableRegion r ω x_a T)} := by
  rw [measureReal_three_le_homogeneous_planar hN (measurableSet_toaDetectableRegion r ω x_a T)
      (volume_toaDetectableRegion_lt_top r ω x_a T),
    ← tdrArea_def, repairedThreeReceiverLowerBound_eq_poissonAtLeastThreeProb]
  have harea : Real.pi * (d / 2) ^ 2 ≤ tdrArea r ω x_a T :=
    pi_mul_half_sq_le_tdrArea hd hdr hsep
  have h0 : 0 ≤ (lam : ℝ) * (Real.pi * (d / 2) ^ 2) := by positivity
  have hle : (lam : ℝ) * (Real.pi * (d / 2) ^ 2) ≤ (lam : ℝ) * tdrArea r ω x_a T :=
    mul_le_mul_of_nonneg_left harea (NNReal.coe_nonneg lam)
  exact monotoneOn_poissonAtLeastThreeProb h0 (h0.trans hle) hle

/-- Repaired three-receiver coverage lower bound stated under strict pairwise separation
`d < dist u v` across `insert x_a (T : Set Plane)`. -/
theorem repairedThreeReceiverLowerBound_le_prob_tdr_of_pairwise_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure Plane} {lam : ℝ≥0} {r ω d : ℝ} {x_a : Plane}
    {T : Finset Plane}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((lam : ℝ≥0∞) • (volume : Measure Plane)))
    (hd : 0 ≤ d) (hdr : d ≤ 2 * r)
    (hsep : (insert x_a (T : Set Plane)).Pairwise fun u v ↦ d < dist u v) :
    repairedThreeReceiverLowerBound (lam : ℝ) d ≤
      P.real {ω₀ | 3 ≤ N ω₀ (toaDetectableRegion r ω x_a T)} := by
  apply repairedThreeReceiverLowerBound_le_prob_tdr hN hd hdr
  intro x_s hx_s hne
  have hmem : x_s ∈ insert x_a (T : Set Plane) := mem_insert_of_mem x_a hx_s
  exact (hsep (mem_insert x_a _) hmem hne.symm).le

/-- Scaling planar Lebesgue measure by a finite nonnegative intensity `lam : ℝ≥0` yields a
sigma-finite measure on `Plane`. -/
scoped instance instSigmaFiniteCoeSMulVolume (lam : ℝ≥0) :
    SigmaFinite ((lam : ℝ≥0∞) • (volume : Measure Plane)) := by
  let : IsFiniteMeasureOnCompacts ((lam : ℝ≥0∞) • (volume : Measure Plane)) :=
    ⟨fun K hK ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hK.measure_lt_top⟩
  infer_instance

/-- Unit-intensity planar Lebesgue measure `(1 : ℝ≥0∞) • volume` is sigma-finite on `Plane`. -/
scoped instance instSigmaFiniteOneSMulVolume :
    SigmaFinite ((1 : ℝ≥0∞) • (volume : Measure Plane)) := by
  simpa only [ENNReal.coe_one] using instSigmaFiniteCoeSMulVolume 1

/-- Canonical specialization of the repaired three-receiver coverage lower bound to the Giry-space
Poisson law `((lam : ℝ≥0∞) • volume).poissonLaw` for any intensity `lam : ℝ≥0`, witnessing
unconditional inhabitation of `IsPoissonRandomMeasure` without external probability-space
hypotheses. -/
theorem repairedThreeReceiverLowerBound_le_poissonLaw_tdr (lam : ℝ≥0) {r ω d : ℝ} {x_a : Plane}
    {T : Finset Plane} (hd : 0 ≤ d) (hdr : d ≤ 2 * r)
    (hsep : ∀ x_s ∈ T, x_s ≠ x_a → d ≤ dist x_a x_s) :
    repairedThreeReceiverLowerBound (lam : ℝ) d ≤
      (((lam : ℝ≥0∞) • (volume : Measure Plane)).poissonLaw).real
        {ω₀ | 3 ≤ id ω₀ (toaDetectableRegion r ω x_a T)} :=
  repairedThreeReceiverLowerBound_le_prob_tdr
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _) hd hdr hsep

/-! ### Disproof of the Unedited Formula & Sharpness of `d ≤ 2 r` -/

private lemma pairwise_zero_singleton_planarPoint {x₀ d : ℝ} (hx₀ : 0 ≤ x₀) (hd : d < x₀) :
    ((insert (0 : Plane) ({planarPoint x₀ 0} : Set Plane)).Pairwise fun u v ↦ d < dist u v) := by
  have hzero : (0 : Plane) = planarPoint 0 0 := by
    simpa using (planarPoint_eta (0 : Plane)).symm
  have hdist : dist (0 : Plane) (planarPoint x₀ 0) = x₀ := by
    rw [hzero, dist_planarPoint]
    have hsq : ((0 : ℝ) - x₀) ^ 2 + ((0 : ℝ) - 0) ^ 2 = x₀ ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hx₀]
  intro u hu v hv huv
  simp only [mem_insert_iff, mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · rwa [hdist]
  · rwa [dist_comm, hdist]
  · exact absurd rfl huv

private lemma prob_tdr_lt_paperThreeReceiverLowerBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure Plane} {lam : ℝ≥0} (hlam : 0 < lam) {r ω d : ℝ}
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hrd : 2 * r ^ 2 < d ^ 2) (x_a : Plane) (T : Finset Plane)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((lam : ℝ≥0∞) • (volume : Measure Plane))) :
    P.real {ω₀ | 3 ≤ N ω₀ (toaDetectableRegion r ω x_a T)} <
      paperThreeReceiverLowerBound (lam : ℝ) d := by
  rw [measureReal_three_le_homogeneous_planar hN (measurableSet_toaDetectableRegion r ω x_a T)
      (volume_toaDetectableRegion_lt_top r ω x_a T),
    ← tdrArea_def, paperThreeReceiverLowerBound_eq_poissonAtLeastThreeProb]
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  have htdr_nonneg : 0 ≤ (lam : ℝ) * tdrArea r ω x_a T := by
    rw [tdrArea_def]
    exact mul_nonneg (NNReal.coe_nonneg lam) measureReal_nonneg
  have htdr_le : tdrArea r ω x_a T ≤ Real.pi * r ^ 2 := tdrArea_le_pi_mul_sq hr ω x_a T
  have hpi_lt : Real.pi * r ^ 2 < Real.pi * d ^ 2 / 2 := by
    have h1 : Real.pi * (2 * r ^ 2) < Real.pi * d ^ 2 :=
      mul_lt_mul_of_pos_left hrd Real.pi_pos
    linarith
  have hmean_lt : (lam : ℝ) * tdrArea r ω x_a T < (lam : ℝ) * Real.pi * d ^ 2 / 2 := by
    have hmul : (lam : ℝ) * tdrArea r ω x_a T < (lam : ℝ) * (Real.pi * d ^ 2 / 2) :=
      (mul_le_mul_of_nonneg_left htdr_le (NNReal.coe_nonneg lam)).trans_lt
        (mul_lt_mul_of_pos_left hpi_lt hlam_pos)
    linarith
  have hd_nonneg : 0 ≤ (lam : ℝ) * Real.pi * d ^ 2 / 2 := by
    have := hd
    positivity
  exact strictMonoOn_poissonAtLeastThreeProb htdr_nonneg hd_nonneg hmean_lt

/-- Concrete counterexample to the unedited `λ π d² / 2` lower-bound formula in `arXiv:1312.5138v1`
satisfying all physical and geometric hypotheses, including `0 < ω < r` and `0 < d < 2 * r`: for
intensity `lam = 1`, audible radius `r = 1`, confident separation `ω = 1 / 2`, separation threshold
`d = 3 / 2 < 2 * r`, and two targets `0` and `planarPoint (8 / 5) 0` at pairwise distance
`8 / 5 > 3 / 2`, the exact probability under `((1 : ℝ≥0∞) • volume).poissonLaw` of at least three
receivers in the TDR is strictly less than `paperThreeReceiverLowerBound 1 (3 / 2)`. -/
theorem paperThreeReceiverLowerBound_gt_prob_tdr_counterexample :
    let x_b : Plane := planarPoint (8 / 5) 0
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (0 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 * 1 ∧
      ((insert (0 : Plane) ({x_b} : Set Plane)).Pairwise fun u v ↦ (3 / 2 : ℝ) < dist u v) ∧
      (((1 : ℝ≥0∞) • (volume : Measure Plane)).poissonLaw).real
          {ω₀ | 3 ≤ id ω₀ (toaDetectableRegion 1 (1 / 2) 0 {x_b})} <
        paperThreeReceiverLowerBound 1 (3 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    pairwise_zero_singleton_planarPoint (by norm_num) (by norm_num), ?_⟩
  have hlaw : TauCeti.Probability.IsPoissonRandomMeasure
      (((1 : ℝ≥0∞) • (volume : Measure Plane)).poissonLaw) id
      (((1 : ℝ≥0) : ℝ≥0∞) • (volume : Measure Plane)) := by
    simpa only [ENNReal.coe_one] using
      TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
        ((1 : ℝ≥0∞) • (volume : Measure Plane))
  exact prob_tdr_lt_paperThreeReceiverLowerBound zero_lt_one
    (r := 1) (ω := 1 / 2) (d := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
    0 {planarPoint (8 / 5) 0} hlaw

private lemma prob_tdr_lt_repairedThreeReceiverLowerBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure Plane} {lam : ℝ≥0} (hlam : 0 < lam) {r ω d : ℝ}
    (hr : 0 ≤ r) (hdr : 2 * r < d) (x_a : Plane) (T : Finset Plane)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((lam : ℝ≥0∞) • (volume : Measure Plane))) :
    P.real {ω₀ | 3 ≤ N ω₀ (toaDetectableRegion r ω x_a T)} <
      repairedThreeReceiverLowerBound (lam : ℝ) d := by
  rw [measureReal_three_le_homogeneous_planar hN (measurableSet_toaDetectableRegion r ω x_a T)
      (volume_toaDetectableRegion_lt_top r ω x_a T),
    ← tdrArea_def, repairedThreeReceiverLowerBound_eq_poissonAtLeastThreeProb]
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  have htdr_nonneg : 0 ≤ (lam : ℝ) * tdrArea r ω x_a T := by
    rw [tdrArea_def]
    exact mul_nonneg (NNReal.coe_nonneg lam) measureReal_nonneg
  have htdr_le : tdrArea r ω x_a T ≤ Real.pi * r ^ 2 := tdrArea_le_pi_mul_sq hr ω x_a T
  have hsq_lt : r ^ 2 < (d / 2) ^ 2 :=
    pow_lt_pow_left₀ (by linarith : r < d / 2) hr (by decide)
  have hpi_lt : Real.pi * r ^ 2 < Real.pi * (d / 2) ^ 2 :=
    mul_lt_mul_of_pos_left hsq_lt Real.pi_pos
  have hmean_lt : (lam : ℝ) * tdrArea r ω x_a T < (lam : ℝ) * (Real.pi * (d / 2) ^ 2) :=
    (mul_le_mul_of_nonneg_left htdr_le (NNReal.coe_nonneg lam)).trans_lt
      (mul_lt_mul_of_pos_left hpi_lt hlam_pos)
  have hd_nonneg : 0 ≤ (lam : ℝ) * (Real.pi * (d / 2) ^ 2) := by positivity
  exact strictMonoOn_poissonAtLeastThreeProb htdr_nonneg hd_nonneg hmean_lt

/-- Sharpness of the radius cap `d ≤ 2 * r` for `repairedThreeReceiverLowerBound`: at intensity
`lam = 1`, audible radius `r = 1`, confident separation `ω = 1 / 2`, separation threshold
`d = 3 > 2 * r`, and targets `0` and `planarPoint 4 0` at pairwise distance `4 > 3`,
`repairedThreeReceiverLowerBound 1 3` strictly exceeds the actual probability under
`((1 : ℝ≥0∞) • volume).poissonLaw` of observing at least three receivers in the TDR because the
TDR is bounded inside the audible disk of area `π r² < π (d / 2)²`. -/
theorem repairedThreeReceiverLowerBound_gt_prob_tdr_of_two_mul_lt :
    let x_b : Plane := planarPoint 4 0
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (2 : ℝ) * 1 < 3 ∧
      ((insert (0 : Plane) ({x_b} : Set Plane)).Pairwise fun u v ↦ (3 : ℝ) < dist u v) ∧
      (((1 : ℝ≥0∞) • (volume : Measure Plane)).poissonLaw).real
          {ω₀ | 3 ≤ id ω₀ (toaDetectableRegion 1 (1 / 2) 0 {x_b})} <
        repairedThreeReceiverLowerBound 1 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    pairwise_zero_singleton_planarPoint (by norm_num) (by norm_num), ?_⟩
  have hlaw : TauCeti.Probability.IsPoissonRandomMeasure
      (((1 : ℝ≥0∞) • (volume : Measure Plane)).poissonLaw) id
      (((1 : ℝ≥0) : ℝ≥0∞) • (volume : Measure Plane)) := by
    simpa only [ENNReal.coe_one] using
      TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
        ((1 : ℝ≥0∞) • (volume : Measure Plane))
  exact prob_tdr_lt_repairedThreeReceiverLowerBound zero_lt_one
    (r := 1) (ω := 1 / 2) (d := 3) (by norm_num) (by norm_num)
    0 {planarPoint 4 0} hlaw

end Papers.arxiv_1312_5138
