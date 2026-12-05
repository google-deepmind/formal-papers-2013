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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Probability.ExtremeValue.PoissonOrderStat

/-!
# Core Definitions for Narrow-Band Ultrasound Chorus Ranging and Locating

This module formalizes the geometric, physical, algorithmic, and scheduling definitions from
Lei Song and Yongcai Wang, *Locating Multiple Ultrasound Targets in Chorus* (`arXiv:1312.5138v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1312.5138».Plane`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
- `Papers.«arxiv-1312.5138».confidentSeparationDist`: confident separation distance `ω = L_max v_u`.
- `Papers.«arxiv-1312.5138».audibleRegion`: closed disk `Metric.closedBall x_a r` of audible range.
- `Papers.«arxiv-1312.5138».comparatorDetectedSorted`: recursive comparator model for rising-edge
  detection of sorted wave-arrival times under aftershock duration `L` and audible cutoff `t_max`.
- `Papers.«arxiv-1312.5138».detectedTargets`: targets in `S` whose ultrasound wavefronts are
  detected by a receiver at `x_r` under sound speed `v_u`, maximum aftershock `L_max`, and audible
  range `r`.
- `Papers.«arxiv-1312.5138».CanDetectTwoTOAs`, `Papers.«arxiv-1312.5138».CanDetectAllTOAs`:
  geometric conditions for conflict-free two-target and multi-target TOA detection.
- `Papers.«arxiv-1312.5138».blindRegion`, `Papers.«arxiv-1312.5138».blindArea`: blind region of
  target `a` caused by concurrent target `b`, and its planar Lebesgue area `S^B_{a ← b}`.
- `Papers.«arxiv-1312.5138».blindRegionSet`, `Papers.«arxiv-1312.5138».toaDetectableRegion`,
  `Papers.«arxiv-1312.5138».tdrArea`: multi-target blind region `S^B_{a ← T}`, TOA detectable
  region (TDR) `S^D_{a ← T}`, and its Lebesgue area.
- `Papers.«arxiv-1312.5138».chordAngle`, `Papers.«arxiv-1312.5138».paperBlindArea`,
  `Papers.«arxiv-1312.5138».repairedBlindArea`: the verbatim Appendix integral formula and the
  repaired closed-form integral formula for `S^B_{a ← b}(d)`.
- `Papers.«arxiv-1312.5138».paperThreeReceiverLowerBound`,
  `Papers.«arxiv-1312.5138».repairedThreeReceiverLowerBound`: verbatim and repaired Poisson
  lower-bound expressions for observing at least three receivers in the TDR.
- `Papers.«arxiv-1312.5138».IsHistoricallyConsistent`,
  `Papers.«arxiv-1312.5138».selfConsistencyResidual`,
  `Papers.«arxiv-1312.5138».topConsistentPositions`: anonymous-distance labeling and
  self-consistency candidate selection.
- `Papers.«arxiv-1312.5138».ParticleTrack`, `Papers.«arxiv-1312.5138».particleLikelihood`,
  `Papers.«arxiv-1312.5138».updateTargetParticleFilter`,
  `Papers.«arxiv-1312.5138».mergeSortComparisons`,
  `Papers.«arxiv-1312.5138».particleFilterOperationCount`: probabilistic particle filter state
  transition and comparison-count complexity model.
- `Papers.«arxiv-1312.5138».IsSeparatedGroup`, `Papers.«arxiv-1312.5138».divideClosestTargets`,
  `Papers.«arxiv-1312.5138».lbtaSchedule`: `d_s`-separated group predicate, greedy
  `DivideClosestTargets` partitioning, and location-based time-slot assignment (LBTA).

## Source correspondence

- `chorus-2.tex` lines 406–408 (Definition 1, confident separation distance):
  `confidentSeparationDist`.
- `chorus-2.tex` lines 411–413 (Definition 2, audible range of ultrasound): `audibleRegion`.
- `chorus-2.tex` lines 396–432 (comparator aftershock detection and Theorem 1, Eq. (1)):
  `comparatorDetectedSorted`, `detectedTargets`, `CanDetectTwoTOAs`, `CanDetectAllTOAs`.
- `chorus-2.tex` lines 528–530, 610–620, 1196–1215 (Definition 3 blind region, Eq. (2), Appendix
  Eqs. (12)–(15)):
  `blindRegion`, `blindArea`, `chordAngle`, `paperBlindArea`, `repairedBlindArea`.
- `chorus-2.tex` lines 632–648, 709–721 (Eq. (3), Eq. (4) TDR area, Eq. (5), Theorem 2 Eq. (6)):
  `blindRegionSet`, `toaDetectableRegion`, `tdrArea`, `paperThreeReceiverLowerBound`,
  `repairedThreeReceiverLowerBound`.
- `chorus-2.tex` lines 824–847 (Eqs. (7)–(9): historical consistency and self-consistency residue):
  `IsHistoricallyConsistent`, `historicallyConsistentDistances`, `selfConsistencyResidual`,
  `topConsistentPositions`.
- `chorus-2.tex` lines 958–1013 (Eqs. (10)–(11), Algorithm 1, Lemma 1):
  `ParticleTrack`, `particleVelocity`, `particleAcceleration`,
  `particleLikelihood`, `updateTargetParticleFilter`, `particleFilterOperationCount`
  (`updateTargetParticleFilter` ranks in descending likelihood matching Sec. V-A2/V-C1 and Fig. 8
  `"top l particles with best likelihood"`, and abstracts the unspecified `UpdatePDF` update via
  `p_v, p_a`).
- `chorus-2.tex` lines 1030–1065 (Algorithm 2 and LBTA): `IsSeparatedGroup`,
  `IsSeparatedPartition`, `divideClosestTargets`, `lbtaSchedule`.

## Formalization Notes

Both verbatim source expressions (`paperBlindArea` with unit parameter `v_u` for Appendix
Eqs. (12)–(15), and `paperThreeReceiverLowerBound` for Theorem 2, Eq. (6)) are defined alongside
their exact geometric and probabilistic repairs (`repairedBlindArea` and
`repairedThreeReceiverLowerBound`) so that downstream modules establish both concrete
counterexamples to the unedited algebra and the sharp repaired theorems. See
`Papers/arxiv-1312.5138/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1312_5138

open MeasureTheory ProbabilityTheory Set

/-! ### Physical Ranging Parameters, Comparator Model & Blind Regions -/

/-- Canonical two-dimensional Euclidean ambient plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Confident separation distance `ω = L_max * v_u` between successively arriving ultrasound
waves for reliable TOA rising-edge detection, where `L_max` is the maximum sensor aftershock
duration and `v_u` is the ultrasound propagation speed. -/
noncomputable def confidentSeparationDist (L_max v_u : ℝ) : ℝ :=
  L_max * v_u

theorem confidentSeparationDist_def :
    confidentSeparationDist = fun L_max v_u ↦ L_max * v_u := by
  rfl

@[simp]
theorem confidentSeparationDist_apply (L_max v_u : ℝ) :
    confidentSeparationDist L_max v_u = L_max * v_u := by
  rfl

/-- Closed audible disk of radius `r` centered at a target position `x_a ∈ ℝ²`, representing the
region where ultrasound wave power remains at or above the receiver comparator threshold. -/
noncomputable def audibleRegion (r : ℝ) (x_a : Plane) : Set Plane :=
  Metric.closedBall x_a r

theorem audibleRegion_def (r : ℝ) (x_a : Plane) :
    audibleRegion r x_a = Metric.closedBall x_a r := by
  rfl

@[simp]
theorem mem_audibleRegion_iff {r : ℝ} {x_a x : Plane} :
    x ∈ audibleRegion r x_a ↔ dist x x_a ≤ r := by
  exact Metric.mem_closedBall

/-- Helper scanning a list of `(target, arrivalTime)` pairs sorted in non-decreasing arrival order
while tracking the end time `readyAt` of the comparator's current high-state aftershock window.
When an audible wave arrives strictly after the previous aftershock ends (`readyAt < t`) — or as
the very first audible wave (`none`) — the comparator triggers a rising-edge TOA event and enters
high state for aftershock duration `L`. If a second audible wave arrives at `t' ≤ readyAt` while
the comparator is high, its rising edge is masked while extending any high state until
`max readyAt (t' + L)`. -/
noncomputable def comparatorScanAux {ι : Type*} (L t_max : ℝ) :
    Option ℝ → List (ι × ℝ) → List ι
  | _, [] => []
  | none, (a, t) :: rest =>
      if t ≤ t_max then
        a :: comparatorScanAux L t_max (some (t + L)) rest
      else
        comparatorScanAux L t_max none rest
  | some readyAt, (a, t) :: rest =>
      if t ≤ t_max then
        if readyAt < t then
          a :: comparatorScanAux L t_max (some (t + L)) rest
        else
          comparatorScanAux L t_max (some (max readyAt (t + L))) rest
      else
        comparatorScanAux L t_max (some readyAt) rest

@[simp]
theorem comparatorScanAux_nil {ι : Type*} (L t_max : ℝ) (st : Option ℝ) :
    comparatorScanAux L t_max st ([] : List (ι × ℝ)) = [] := by
  rfl

theorem comparatorScanAux_none_cons {ι : Type*} (L t_max : ℝ) (a : ι) (t : ℝ)
    (rest : List (ι × ℝ)) :
    comparatorScanAux L t_max none ((a, t) :: rest) =
      if t ≤ t_max then
        a :: comparatorScanAux L t_max (some (t + L)) rest
      else
        comparatorScanAux L t_max none rest := by
  rfl

theorem comparatorScanAux_some_cons {ι : Type*} (L t_max readyAt : ℝ) (a : ι) (t : ℝ)
    (rest : List (ι × ℝ)) :
    comparatorScanAux L t_max (some readyAt) ((a, t) :: rest) =
      if t ≤ t_max then
        if readyAt < t then
          a :: comparatorScanAux L t_max (some (t + L)) rest
        else
          comparatorScanAux L t_max (some (max readyAt (t + L))) rest
      else
        comparatorScanAux L t_max (some readyAt) rest := by
  rfl

/-- Recursive comparator rising-edge detector on a sorted list of `(target, arrivalTime)` pairs
with aftershock duration `L` and maximum audible propagation time `t_max`. -/
noncomputable def comparatorDetectedSorted {ι : Type*} (L t_max : ℝ)
    (arrivals : List (ι × ℝ)) : List ι :=
  comparatorScanAux L t_max none arrivals

theorem comparatorDetectedSorted_def {ι : Type*} (L t_max : ℝ) (arrivals : List (ι × ℝ)) :
    comparatorDetectedSorted L t_max arrivals = comparatorScanAux L t_max none arrivals := by
  rfl

@[simp]
theorem comparatorDetectedSorted_nil {ι : Type*} (L t_max : ℝ) :
    comparatorDetectedSorted L t_max ([] : List (ι × ℝ)) = [] := by
  rfl

/-- Targets in a finite concurrent set `S` whose TOAs are detected at receiver `x_r` when all
targets in `S` transmit simultaneously at `t = 0` with ultrasound speed `v_u`, aftershock duration
`L_max`, and audible range `r`. Targets are ordered in ascending propagation distance via
`ProbabilityTheory.sortedByDist`. -/
noncomputable def detectedTargets {ι : Type*} (L_max v_u r : ℝ) (pos : ι → Plane)
    (S : Finset ι) (x_r : Plane) : List ι :=
  let ordered := sortedByDist S (fun i ↦ dist (pos i) x_r)
  comparatorDetectedSorted L_max (r / v_u) (ordered.map fun i ↦ (i, dist (pos i) x_r / v_u))

theorem detectedTargets_def {ι : Type*} (L_max v_u r : ℝ) (pos : ι → Plane)
    (S : Finset ι) (x_r : Plane) :
    detectedTargets L_max v_u r pos S x_r =
      comparatorDetectedSorted L_max (r / v_u)
        ((sortedByDist S (fun i ↦ dist (pos i) x_r)).map fun i ↦ (i, dist (pos i) x_r / v_u)) := by
  rfl

/-- Geometric condition under which a receiver at `x_r` lies within the audible range `r` of two
concurrent targets at `x_a` and `x_b` and their range difference exceeds the confident separation
distance `ω`. -/
def CanDetectTwoTOAs (r ω : ℝ) (x_a x_b x_r : Plane) : Prop :=
  ω < |dist x_a x_r - dist x_b x_r| ∧ dist x_a x_r ≤ r ∧ dist x_b x_r ≤ r

theorem canDetectTwoTOAs_def (r ω : ℝ) (x_a x_b x_r : Plane) :
    CanDetectTwoTOAs r ω x_a x_b x_r =
      (ω < |dist x_a x_r - dist x_b x_r| ∧ dist x_a x_r ≤ r ∧ dist x_b x_r ≤ r) := by
  rfl

@[simp]
theorem canDetectTwoTOAs_iff {r ω : ℝ} {x_a x_b x_r : Plane} :
    CanDetectTwoTOAs r ω x_a x_b x_r ↔
      ω < |dist x_a x_r - dist x_b x_r| ∧ dist x_a x_r ≤ r ∧ dist x_b x_r ≤ r := by
  rfl

/-- Multi-target geometric condition at receiver `x_r`: `x_r` lies in the audible region of every
target in `S` and every pair of distinct targets in `S` has range difference strictly greater than
`ω` (equivalently, adjacent sorted distances differ by strictly more than `ω`). -/
def CanDetectAllTOAs {ι : Type*} (r ω : ℝ) (pos : ι → Plane) (S : Finset ι) (x_r : Plane) :
    Prop :=
  (∀ i ∈ S, dist (pos i) x_r ≤ r) ∧
    (S : Set ι).Pairwise fun i j ↦ ω < |dist (pos i) x_r - dist (pos j) x_r|

theorem canDetectAllTOAs_def {ι : Type*} (r ω : ℝ) (pos : ι → Plane) (S : Finset ι)
    (x_r : Plane) :
    CanDetectAllTOAs r ω pos S x_r =
      ((∀ i ∈ S, dist (pos i) x_r ≤ r) ∧
        (S : Set ι).Pairwise fun i j ↦ ω < |dist (pos i) x_r - dist (pos j) x_r|) := by
  rfl

@[simp]
theorem canDetectAllTOAs_iff {ι : Type*} {r ω : ℝ} {pos : ι → Plane} {S : Finset ι}
    {x_r : Plane} :
    CanDetectAllTOAs r ω pos S x_r ↔
      (∀ i ∈ S, dist (pos i) x_r ≤ r) ∧
        (S : Set ι).Pairwise fun i j ↦ ω < |dist (pos i) x_r - dist (pos j) x_r| := by
  rfl

/-- Blind region of target `a` (at `x_a`) caused by concurrent target `b` (at `x_b`): the set of
receiver positions within the audible circle `dist x x_a ≤ r` where `b`'s wavefront arrives
strictly earlier than `a`'s wavefront (`0 < dist x x_a - dist x x_b`) and masks `a`'s rising edge
inside the confident separation window (`dist x x_a - dist x x_b ≤ ω`). -/
def blindRegion (r ω : ℝ) (x_a x_b : Plane) : Set Plane :=
  {x : Plane | dist x x_a ≤ r ∧ 0 < dist x x_a - dist x x_b ∧ dist x x_a - dist x x_b ≤ ω}

theorem blindRegion_def (r ω : ℝ) (x_a x_b : Plane) :
    blindRegion r ω x_a x_b =
      {x : Plane | dist x x_a ≤ r ∧ 0 < dist x x_a - dist x x_b ∧ dist x x_a - dist x x_b ≤ ω} := by
  rfl

@[simp]
theorem mem_blindRegion_iff {r ω : ℝ} {x_a x_b x : Plane} :
    x ∈ blindRegion r ω x_a x_b ↔
      dist x x_a ≤ r ∧ 0 < dist x x_a - dist x x_b ∧ dist x x_a - dist x x_b ≤ ω := by
  rfl

/-- Planar Lebesgue area `S^B_{a ← b}` of the blind region of `x_a` caused by `x_b`. -/
noncomputable def blindArea (r ω : ℝ) (x_a x_b : Plane) : ℝ :=
  (volume : Measure Plane).real (blindRegion r ω x_a x_b)

theorem blindArea_def (r ω : ℝ) (x_a x_b : Plane) :
    blindArea r ω x_a x_b = (volume : Measure Plane).real (blindRegion r ω x_a x_b) := by
  rfl

/-! ### Closed-Form Blind-Region Area Expressions -/

/-- Half-chord angle `θ = arccos (d / (2 r))` for the circular cap cut off from a disk of radius
`r` by the perpendicular bisector of two targets at distance `d`. -/
noncomputable def chordAngle (r d : ℝ) : ℝ :=
  Real.arccos (d / (2 * r))

theorem chordAngle_def (r d : ℝ) :
    chordAngle r d = Real.arccos (d / (2 * r)) := by
  rfl

/-- Area `r² (θ - sin θ cos θ)` of the circular segment of radius `r` at signed distance `d / 2`
from the center, where `θ = chordAngle r d`. -/
noncomputable def circularSegmentArea (r d : ℝ) : ℝ :=
  let θ := chordAngle r d
  r ^ 2 * (θ - Real.sin θ * Real.cos θ)

theorem circularSegmentArea_def (r d : ℝ) :
    circularSegmentArea r d =
      r ^ 2 * (chordAngle r d - Real.sin (chordAngle r d) * Real.cos (chordAngle r d)) := by
  rfl

/-- Verbatim Appendix expression for the excluded area `S_e` in `arXiv:1312.5138v1`, retaining the
propagation-speed parameter `v_u` (set `v_u = 1` to evaluate with `ω` already in distance units). -/
noncomputable def paperExcludedArea (r ω v_u d : ℝ) : ℝ :=
  let a_h := v_u * ω / 2
  let b_h := d / 2
  let c_h := Real.sqrt (a_h ^ 2 + b_h ^ 2)
  let y_β := (b_h / c_h) * Real.sqrt (r ^ 2 - b_h ^ 2 - 2 * a_h * r)
  ∫ y in (0 : ℝ)..y_β,
    (2 * Real.sqrt (r ^ 2 - y ^ 2) -
      ω * v_u * Real.sqrt (1 + y ^ 2 / (d ^ 2 - (1 / 4 : ℝ) * ω ^ 2 * v_u ^ 2)))

theorem paperExcludedArea_def (r ω v_u d : ℝ) :
    paperExcludedArea r ω v_u d =
      let a_h := v_u * ω / 2
      let b_h := d / 2
      let c_h := Real.sqrt (a_h ^ 2 + b_h ^ 2)
      let y_β := (b_h / c_h) * Real.sqrt (r ^ 2 - b_h ^ 2 - 2 * a_h * r)
      ∫ y in (0 : ℝ)..y_β,
        (2 * Real.sqrt (r ^ 2 - y ^ 2) -
          ω * v_u * Real.sqrt (1 + y ^ 2 / (d ^ 2 - (1 / 4 : ℝ) * ω ^ 2 * v_u ^ 2))) := by
  rfl

/-- Verbatim piecewise expression for the blind-region area from `arXiv:1312.5138v1` coupled with
the Appendix equations. -/
noncomputable def paperBlindArea (r ω v_u d : ℝ) : ℝ :=
  if 2 * r < d then 0
  else if 2 * r - ω ≤ d then circularSegmentArea r d
  else if ω < d then circularSegmentArea r d - paperExcludedArea r ω v_u d
  else if 0 < d then circularSegmentArea r d
  else 0

theorem paperBlindArea_def (r ω v_u d : ℝ) :
    paperBlindArea r ω v_u d =
      if 2 * r < d then 0
      else if 2 * r - ω ≤ d then circularSegmentArea r d
      else if ω < d then circularSegmentArea r d - paperExcludedArea r ω v_u d
      else if 0 < d then circularSegmentArea r d
      else 0 := by
  rfl

/-- Exact ordinate `y_β ≥ 0` at which the circle `(x + d / 2)² + y² = r²` meets the hyperbola
branch `dist x (-d/2, 0) - dist x (d/2, 0) = ω` for `ω < d < 2 r - ω`. At the intersection,
`x + d / 2 = (d² + 2 r ω - ω²) / (2 d)`. -/
noncomputable def hyperbolaCircleInterY (r ω d : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 - ((d ^ 2 + 2 * r * ω - ω ^ 2) / (2 * d)) ^ 2)

theorem hyperbolaCircleInterY_def (r ω d : ℝ) :
    hyperbolaCircleInterY r ω d =
      Real.sqrt (r ^ 2 - ((d ^ 2 + 2 * r * ω - ω ^ 2) / (2 * d)) ^ 2) := by
  rfl

/-- Repaired integral expression for the area `S_e` of the audible region beyond the hyperbola
branch `dist x x_a - dist x x_b = ω` when `ω < d < 2 r - ω`. -/
noncomputable def repairedExcludedArea (r ω d : ℝ) : ℝ :=
  let y_β := hyperbolaCircleInterY r ω d
  let b_sq := (d / 2) ^ 2 - (ω / 2) ^ 2
  ∫ y in (0 : ℝ)..y_β,
    (2 * Real.sqrt (r ^ 2 - y ^ 2) - d - ω * Real.sqrt (1 + y ^ 2 / b_sq))

theorem repairedExcludedArea_def (r ω d : ℝ) :
    repairedExcludedArea r ω d =
      ∫ y in (0 : ℝ)..hyperbolaCircleInterY r ω d,
        (2 * Real.sqrt (r ^ 2 - y ^ 2) - d -
          ω * Real.sqrt (1 + y ^ 2 / ((d / 2) ^ 2 - (ω / 2) ^ 2))) := by
  rfl

/-- Repaired closed-form function `S^B(d)` for the blind-region area of a target of audible radius
`r` caused by a concurrent target at positive distance `d > 0` under confident separation `ω`. -/
noncomputable def repairedBlindArea (r ω d : ℝ) : ℝ :=
  if 2 * r < d then 0
  else if 2 * r - ω ≤ d then circularSegmentArea r d
  else if ω < d then circularSegmentArea r d - repairedExcludedArea r ω d
  else if 0 < d then circularSegmentArea r d
  else 0

theorem repairedBlindArea_def (r ω d : ℝ) :
    repairedBlindArea r ω d =
      if 2 * r < d then 0
      else if 2 * r - ω ≤ d then circularSegmentArea r d
      else if ω < d then circularSegmentArea r d - repairedExcludedArea r ω d
      else if 0 < d then circularSegmentArea r d
      else 0 := by
  rfl

/-! ### Multi-Target Blind Regions, TDR & Poisson Coverage Bounds -/

/-- Multi-target blind region `S^B_{a ← T} = ⋃_{s ∈ T} S^B_{a ← s}` of a target at `x_a` caused by
a finite set `T` of concurrent interfering target locations. -/
def blindRegionSet (r ω : ℝ) (x_a : Plane) (T : Finset Plane) : Set Plane :=
  ⋃ x_s ∈ T, blindRegion r ω x_a x_s

theorem blindRegionSet_def (r ω : ℝ) (x_a : Plane) (T : Finset Plane) :
    blindRegionSet r ω x_a T = ⋃ x_s ∈ T, blindRegion r ω x_a x_s := by
  rfl

@[simp]
theorem mem_blindRegionSet_iff {r ω : ℝ} {x_a x : Plane} {T : Finset Plane} :
    x ∈ blindRegionSet r ω x_a T ↔ ∃ x_s ∈ T, x ∈ blindRegion r ω x_a x_s := by
  simp only [blindRegionSet, mem_iUnion, exists_prop]

/-- Planar Lebesgue area of the multi-target blind region `S^B_{a ← T}`. -/
noncomputable def blindAreaSet (r ω : ℝ) (x_a : Plane) (T : Finset Plane) : ℝ :=
  (volume : Measure Plane).real (blindRegionSet r ω x_a T)

theorem blindAreaSet_def (r ω : ℝ) (x_a : Plane) (T : Finset Plane) :
    blindAreaSet r ω x_a T = (volume : Measure Plane).real (blindRegionSet r ω x_a T) := by
  rfl

/-- TOA detectable region (TDR) of target `x_a` in the presence of concurrent interfering targets
`T`: its audible region minus its multi-target blind region. -/
noncomputable def toaDetectableRegion (r ω : ℝ) (x_a : Plane) (T : Finset Plane) : Set Plane :=
  audibleRegion r x_a \ blindRegionSet r ω x_a T

theorem toaDetectableRegion_def (r ω : ℝ) (x_a : Plane) (T : Finset Plane) :
    toaDetectableRegion r ω x_a T = audibleRegion r x_a \ blindRegionSet r ω x_a T := by
  rfl

@[simp]
theorem mem_toaDetectableRegion_iff {r ω : ℝ} {x_a x : Plane} {T : Finset Plane} :
    x ∈ toaDetectableRegion r ω x_a T ↔
      x ∈ audibleRegion r x_a ∧ x ∉ blindRegionSet r ω x_a T := by
  rfl

/-- Planar Lebesgue area `S^D_{a ← T}` of the TOA detectable region of `x_a` caused by `T`. -/
noncomputable def tdrArea (r ω : ℝ) (x_a : Plane) (T : Finset Plane) : ℝ :=
  (volume : Measure Plane).real (toaDetectableRegion r ω x_a T)

theorem tdrArea_def (r ω : ℝ) (x_a : Plane) (T : Finset Plane) :
    tdrArea r ω x_a T = (volume : Measure Plane).real (toaDetectableRegion r ω x_a T) := by
  rfl

/-- Tail probability `1 - e^{-μ} (1 + μ + μ² / 2)` that a Poisson random variable with mean `μ ≥ 0`
takes a value `≥ 3`. -/
noncomputable def poissonAtLeastThreeProb (μ : ℝ) : ℝ :=
  1 - Real.exp (-μ) * (1 + μ + μ ^ 2 / 2)

theorem poissonAtLeastThreeProb_def (μ : ℝ) :
    poissonAtLeastThreeProb μ = 1 - Real.exp (-μ) * (1 + μ + μ ^ 2 / 2) := by
  rfl

/-- Verbatim lower-bound expression printed in `arXiv:1312.5138v1`:
`1 - exp(-λ π d² / 2) (1 + λ π d² / 2 + λ² π² d⁴ / 8)`. -/
noncomputable def paperThreeReceiverLowerBound (lam d : ℝ) : ℝ :=
  1 - Real.exp (-(lam * Real.pi * d ^ 2 / 2)) *
    (1 + lam * Real.pi * d ^ 2 / 2 + lam ^ 2 * Real.pi ^ 2 * d ^ 4 / 8)

theorem paperThreeReceiverLowerBound_def (lam d : ℝ) :
    paperThreeReceiverLowerBound lam d =
      1 - Real.exp (-(lam * Real.pi * d ^ 2 / 2)) *
        (1 + lam * Real.pi * d ^ 2 / 2 + lam ^ 2 * Real.pi ^ 2 * d ^ 4 / 8) := by
  rfl

/-- Repaired lower-bound expression: substituting the inscribed disk area `π (d / 2)² = π d² / 4`
(under `d ≤ 2 r`) gives mean `μ = lam * π * d² / 4` and tail
`1 - exp(-λ π d² / 4) (1 + λ π d² / 4 + λ² π² d⁴ / 32)`. -/
noncomputable def repairedThreeReceiverLowerBound (lam d : ℝ) : ℝ :=
  1 - Real.exp (-(lam * Real.pi * d ^ 2 / 4)) *
    (1 + lam * Real.pi * d ^ 2 / 4 + lam ^ 2 * Real.pi ^ 2 * d ^ 4 / 32)

theorem repairedThreeReceiverLowerBound_def (lam d : ℝ) :
    repairedThreeReceiverLowerBound lam d =
      1 - Real.exp (-(lam * Real.pi * d ^ 2 / 4)) *
        (1 + lam * Real.pi * d ^ 2 / 4 + lam ^ 2 * Real.pi ^ 2 * d ^ 4 / 32) := by
  rfl

/-! ### Anonymous-Distance Consistent Position Generation & Particle Filter -/

/-- Historical consistency predicate: an anonymous distance `D_k` measured at receiver `x_r` is
labeled to a target with previous position `x_prev` and per-step displacement bound `v_e` when
`|D_k - dist x_r x_prev| ≤ v_e`. -/
def IsHistoricallyConsistent (v_e : ℝ) (x_r x_prev : Plane) (D_k : ℝ) : Prop :=
  |D_k - dist x_r x_prev| ≤ v_e

theorem isHistoricallyConsistent_def (v_e : ℝ) (x_r x_prev : Plane) (D_k : ℝ) :
    IsHistoricallyConsistent v_e x_r x_prev D_k = (|D_k - dist x_r x_prev| ≤ v_e) := by
  rfl

@[simp]
theorem isHistoricallyConsistent_iff {v_e : ℝ} {x_r x_prev : Plane} {D_k : ℝ} :
    IsHistoricallyConsistent v_e x_r x_prev D_k ↔ |D_k - dist x_r x_prev| ≤ v_e := by
  rfl

/-- Subset of anonymous distance measurements `Ds` at receiver `x_r` that are historically
consistent with previous target position `x_prev` under velocity bound `v_e`. -/
noncomputable def historicallyConsistentDistances (v_e : ℝ) (x_r x_prev : Plane)
    (Ds : List ℝ) : List ℝ :=
  Ds.filter fun D_k ↦
    @decide (IsHistoricallyConsistent v_e x_r x_prev D_k) (Classical.propDecidable _)

theorem historicallyConsistentDistances_def (v_e : ℝ) (x_r x_prev : Plane) (Ds : List ℝ) :
    historicallyConsistentDistances v_e x_r x_prev Ds =
      Ds.filter fun D_k ↦
        @decide (IsHistoricallyConsistent v_e x_r x_prev D_k) (Classical.propDecidable _) := by
  rfl

/-- Self-consistency mean-squared range residual
`S_x = (1 / m) ∑_{i=1}^m (D_i - dist x (x_r i))²` of a candidate target location `x` against `m`
paired `(receiverPosition, measuredDistance)` observations (`0` on an empty list). -/
noncomputable def selfConsistencyResidual (obs : List (Plane × ℝ)) (x : Plane) : ℝ :=
  if obs.isEmpty then 0
  else (obs.map fun p ↦ (p.2 - dist x p.1) ^ 2).sum / (obs.length : ℝ)

theorem selfConsistencyResidual_def (obs : List (Plane × ℝ)) (x : Plane) :
    selfConsistencyResidual obs x =
      if obs.isEmpty then 0
      else (obs.map fun p ↦ (p.2 - dist x p.1) ^ 2).sum / (obs.length : ℝ) := by
  rfl

@[simp]
theorem selfConsistencyResidual_nil (x : Plane) :
    selfConsistencyResidual [] x = 0 := by
  rfl

/-- Retains the top `N_c` candidate positions `(x, obs)` sorted in ascending order of their
self-consistency residual `S_x` (smaller residual means better self-consistency). -/
noncomputable def topConsistentPositions (N_c : ℕ)
    (candidates : List (Plane × List (Plane × ℝ))) : List Plane :=
  let sorted := candidates.mergeSort fun c₁ c₂ ↦
    @decide (selfConsistencyResidual c₁.2 c₁.1 ≤ selfConsistencyResidual c₂.2 c₂.1)
      (Classical.propDecidable _)
  (sorted.take N_c).map Prod.fst

theorem topConsistentPositions_def (N_c : ℕ)
    (candidates : List (Plane × List (Plane × ℝ))) :
    topConsistentPositions N_c candidates =
      ((candidates.mergeSort fun c₁ c₂ ↦
        @decide (selfConsistencyResidual c₁.2 c₁.1 ≤ selfConsistencyResidual c₂.2 c₂.1)
          (Classical.propDecidable _)).take N_c).map Prod.fst := by
  rfl

/-- A historical target trajectory (particle) up to step `t - 1`, recording its full sequence of
estimated locations `history`, its latest position `lastPos` at `t - 1`, and its scalar speed
`lastSpeed` (`v(t - 1)`) at `t - 1`. -/
@[ext]
structure ParticleTrack where
  /-- Full sequence of visited positions up to the latest time step. -/
  history : List Plane
  /-- Ending position `x_k(t - 1)` of the track at the previous time step. -/
  lastPos : Plane
  /-- Scalar speed `v_k(t - 1)` of the track at the previous time step. -/
  lastSpeed : ℝ

/-- Appends a candidate location `x_new` at time `t` to a historical track `trk`, updating the
history, ending position, and scalar speed `v_k(t) = ‖x_new - trk.lastPos‖`. -/
noncomputable def extendParticleTrack (trk : ParticleTrack) (x_new : Plane) : ParticleTrack where
  history := trk.history ++ [x_new]
  lastPos := x_new
  lastSpeed := dist x_new trk.lastPos

theorem extendParticleTrack_def (trk : ParticleTrack) (x_new : Plane) :
    extendParticleTrack trk x_new =
      ⟨trk.history ++ [x_new], x_new, dist x_new trk.lastPos⟩ := by
  rfl

@[simp]
theorem extendParticleTrack_history (trk : ParticleTrack) (x_new : Plane) :
    (extendParticleTrack trk x_new).history = trk.history ++ [x_new] := by
  rfl

@[simp]
theorem extendParticleTrack_lastPos (trk : ParticleTrack) (x_new : Plane) :
    (extendParticleTrack trk x_new).lastPos = x_new := by
  rfl

@[simp]
theorem extendParticleTrack_lastSpeed (trk : ParticleTrack) (x_new : Plane) :
    (extendParticleTrack trk x_new).lastSpeed = dist x_new trk.lastPos := by
  rfl

/-- Scalar speed `v_k(t) = ‖x_k(t) - x_k(t - 1)‖` of extending track `trk` to candidate position
`x_new`. -/
noncomputable def particleVelocity (trk : ParticleTrack) (x_new : Plane) : ℝ :=
  dist x_new trk.lastPos

theorem particleVelocity_def :
    particleVelocity = fun trk x_new ↦ dist x_new trk.lastPos := by
  rfl

@[simp]
theorem particleVelocity_apply (trk : ParticleTrack) (x_new : Plane) :
    particleVelocity trk x_new = dist x_new trk.lastPos := by
  rfl

/-- Scalar acceleration `a_k(t) = v_k(t) - v_k(t - 1)` of extending track `trk` to candidate
position `x_new`. -/
noncomputable def particleAcceleration (trk : ParticleTrack) (x_new : Plane) : ℝ :=
  particleVelocity trk x_new - trk.lastSpeed

theorem particleAcceleration_def :
    particleAcceleration = fun trk x_new ↦ particleVelocity trk x_new - trk.lastSpeed := by
  rfl

@[simp]
theorem particleAcceleration_apply (trk : ParticleTrack) (x_new : Plane) :
    particleAcceleration trk x_new = dist x_new trk.lastPos - trk.lastSpeed := by
  rfl

/-- Likelihood score `c_k = p_v(v_k(t)) * p_a(a_k(t))` of extending track `trk` to candidate
position `x_new` given velocity density `p_v` and acceleration density `p_a`. -/
noncomputable def particleLikelihood (p_v p_a : ℝ → ℝ) (trk : ParticleTrack) (x_new : Plane) :
    ℝ :=
  p_v (particleVelocity trk x_new) * p_a (particleAcceleration trk x_new)

theorem particleLikelihood_def (p_v p_a : ℝ → ℝ) (trk : ParticleTrack) (x_new : Plane) :
    particleLikelihood p_v p_a trk x_new =
      p_v (particleVelocity trk x_new) * p_a (particleAcceleration trk x_new) := by
  rfl

/-- Cartesian product generating the `l * N_c` candidate extended tracks with their likelihoods
`(extendedTrack, c_k)` in the Probabilistic Particle Filter. -/
noncomputable def generateScoredParticles (p_v p_a : ℝ → ℝ) (tracks : List ParticleTrack)
    (candidates : List Plane) : List (ParticleTrack × ℝ) :=
  tracks.flatMap fun trk ↦
    candidates.map fun x_new ↦
      (extendParticleTrack trk x_new, particleLikelihood p_v p_a trk x_new)

theorem generateScoredParticles_def (p_v p_a : ℝ → ℝ) (tracks : List ParticleTrack)
    (candidates : List Plane) :
    generateScoredParticles p_v p_a tracks candidates =
      tracks.flatMap fun trk ↦
        candidates.map fun x_new ↦
          (extendParticleTrack trk x_new, particleLikelihood p_v p_a trk x_new) := by
  rfl

/-- Single-target Probabilistic Particle Filter update: generates all `l * N_c` extended particles
from `tracks` and `candidates`, ranks them so the highest likelihoods come first, retains the top
`l` tracks, and outputs the updated track list together with the best estimated position `x_i(t)`
(if nonempty). -/
noncomputable def updateTargetParticleFilter (l : ℕ) (p_v p_a : ℝ → ℝ)
    (tracks : List ParticleTrack) (candidates : List Plane) :
    List ParticleTrack × Option Plane :=
  let scored := generateScoredParticles p_v p_a tracks candidates
  let ranked := scored.mergeSort fun q₁ q₂ ↦
    @decide (q₂.2 ≤ q₁.2) (Classical.propDecidable _)
  let retained := (ranked.take l).map Prod.fst
  (retained, retained.head?.map ParticleTrack.lastPos)

theorem updateTargetParticleFilter_def (l : ℕ) (p_v p_a : ℝ → ℝ)
    (tracks : List ParticleTrack) (candidates : List Plane) :
    updateTargetParticleFilter l p_v p_a tracks candidates =
      let scored := generateScoredParticles p_v p_a tracks candidates
      let ranked := scored.mergeSort fun q₁ q₂ ↦
        @decide (q₂.2 ≤ q₁.2) (Classical.propDecidable _)
      let retained := (ranked.take l).map Prod.fst
      (retained, retained.head?.map ParticleTrack.lastPos) := by
  rfl

/-- Number of key comparisons performed in the worst case when merging two sorted lists of lengths
`a` and `b` (`0` if either list is empty, otherwise `a + b - 1`, matching `List.merge`). -/
def mergeComparisons (a b : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 then 0 else a + b - 1

theorem mergeComparisons_def (a b : ℕ) :
    mergeComparisons a b = if a = 0 ∨ b = 0 then 0 else a + b - 1 := by
  rfl

/-- Worst-case comparison count of top-down `mergeSort` on a list of length `m`, splitting `m` into
`⌈m / 2⌉` and `⌊m / 2⌋` (`(m + 1) / 2` and `m / 2`) at each recursive level. -/
def mergeSortComparisons : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 =>
      let left := (m + 2 + 1) / 2
      let right := (m + 2) / 2
      mergeSortComparisons left + mergeSortComparisons right + mergeComparisons left right
termination_by m => m
decreasing_by
  all_goals omega

@[simp]
theorem mergeSortComparisons_zero : mergeSortComparisons 0 = 0 := by
  simp [mergeSortComparisons]

@[simp]
theorem mergeSortComparisons_one : mergeSortComparisons 1 = 0 := by
  simp [mergeSortComparisons]

theorem mergeSortComparisons_add_two (m : ℕ) :
    mergeSortComparisons (m + 2) =
      mergeSortComparisons ((m + 3) / 2) + mergeSortComparisons ((m + 2) / 2) +
        mergeComparisons ((m + 3) / 2) ((m + 2) / 2) := by
  rw [mergeSortComparisons]

/-- Total step-and-comparison operation count for running the Probabilistic Particle Filter across
`n` targets, each extending `l` tracks by `N_c` candidate positions (`l * N_c` particle evaluations
plus sorting `l * N_c` particles plus retaining `l` tracks per target). -/
def particleFilterOperationCount (n N_c l : ℕ) : ℕ :=
  n * (l * N_c + mergeSortComparisons (l * N_c) + l)

theorem particleFilterOperationCount_def (n N_c l : ℕ) :
    particleFilterOperationCount n N_c l =
      n * (l * N_c + mergeSortComparisons (l * N_c) + l) := by
  rfl

/-! ### Location-Based Time-Slot Scheduling (`DivideClosestTargets` & LBTA) -/

/-- A finite group `G` of target indices is strictly `d_s`-separated with respect to positions `x`
when every pair of distinct targets in `G` has Euclidean distance strictly greater than `d_s`. -/
def IsSeparatedGroup {ι : Type*} (d_s : ℝ) (x : ι → Plane) (G : Finset ι) : Prop :=
  (G : Set ι).Pairwise fun i j ↦ d_s < dist (x i) (x j)

theorem isSeparatedGroup_def {ι : Type*} (d_s : ℝ) (x : ι → Plane) (G : Finset ι) :
    IsSeparatedGroup d_s x G = ((G : Set ι).Pairwise fun i j ↦ d_s < dist (x i) (x j)) := by
  rfl

@[simp]
theorem isSeparatedGroup_iff {ι : Type*} {d_s : ℝ} {x : ι → Plane} {G : Finset ι} :
    IsSeparatedGroup d_s x G ↔ (G : Set ι).Pairwise fun i j ↦ d_s < dist (x i) (x j) := by
  rfl

/-- A list `groups` of finite subsets of `ι` is a `d_s`-separated partition of `U` when every group
is nonempty, pairwise disjoint, covers `U` completely (`biUnion`), and satisfies
`IsSeparatedGroup d_s x`. -/
def IsSeparatedPartition {ι : Type*} [DecidableEq ι] (d_s : ℝ) (x : ι → Plane) (U : Finset ι)
    (groups : List (Finset ι)) : Prop :=
  (∀ G ∈ groups, G.Nonempty) ∧
    groups.Pairwise Disjoint ∧
    groups.foldr (· ∪ ·) ∅ = U ∧
    ∀ G ∈ groups, IsSeparatedGroup d_s x G

theorem isSeparatedPartition_def {ι : Type*} [DecidableEq ι] (d_s : ℝ) (x : ι → Plane)
    (U : Finset ι) (groups : List (Finset ι)) :
    IsSeparatedPartition d_s x U groups =
      ((∀ G ∈ groups, G.Nonempty) ∧
        groups.Pairwise Disjoint ∧
        groups.foldr (· ∪ ·) ∅ = U ∧
        ∀ G ∈ groups, IsSeparatedGroup d_s x G) := by
  rfl

/-- Ordered distinct pairs `(i, j)` of elements in `S` with `i < j` under a linear order on `ι`. -/
def orderedDistinctPairs {ι : Type*} [LinearOrder ι] (S : Finset ι) : List (ι × ι) :=
  let elems := S.sort (· ≤ ·)
  elems.flatMap fun i ↦ (elems.filter (fun j ↦ i < j)).map fun j ↦ (i, j)

theorem orderedDistinctPairs_def {ι : Type*} [LinearOrder ι] (S : Finset ι) :
    orderedDistinctPairs S =
      let elems := S.sort (· ≤ ·)
      elems.flatMap fun i ↦ (elems.filter (fun j ↦ i < j)).map fun j ↦ (i, j) := by
  rfl

/-- Selects a closest pair `(i, j)` (`i < j`) in `S` if `S` contains at least one pair at distance
`≤ d_s`. -/
noncomputable def selectClosestViolatingPair {ι : Type*} [LinearOrder ι] (d_s : ℝ)
    (x : ι → Plane) (S : Finset ι) : Option (ι × ι) :=
  let violating := (orderedDistinctPairs S).filter fun p ↦
    @decide (dist (x p.1) (x p.2) ≤ d_s) (Classical.propDecidable _)
  (violating.mergeSort fun p q ↦
    @decide (dist (x p.1) (x p.2) ≤ dist (x q.1) (x q.2)) (Classical.propDecidable _)).head?

theorem selectClosestViolatingPair_def {ι : Type*} [LinearOrder ι] (d_s : ℝ)
    (x : ι → Plane) (S : Finset ι) :
    selectClosestViolatingPair d_s x S =
      let violating := (orderedDistinctPairs S).filter fun p ↦
        @decide (dist (x p.1) (x p.2) ≤ d_s) (Classical.propDecidable _)
      (violating.mergeSort fun p q ↦
        @decide (dist (x p.1) (x p.2) ≤ dist (x q.1) (x q.2))
          (Classical.propDecidable _)).head? := by
  rfl

/-- Inner `while` loop of `DivideClosestTargets`: repeatedly selects a closest pair `(i, j)` in
`tempG₁` whose pairwise distance is `≤ d_s` and moves `i` into `tempG₂` until all remaining pairs
in `tempG₁` have distance `> d_s`. -/
noncomputable def splitOneGroup {ι : Type*} [LinearOrder ι] (d_s : ℝ) (x : ι → Plane)
    (tempG₁ tempG₂ : Finset ι) : Finset ι × Finset ι :=
  if h : (selectClosestViolatingPair d_s x tempG₁).isSome then
    let p := (selectClosestViolatingPair d_s x tempG₁).get h
    if _hmem : p.1 ∈ tempG₁ then
      splitOneGroup d_s x (tempG₁.erase p.1) (insert p.1 tempG₂)
    else
      (tempG₁, tempG₂)
  else
    (tempG₁, tempG₂)
termination_by tempG₁.card
decreasing_by
  exact Finset.card_erase_lt_of_mem _hmem

theorem splitOneGroup_eq {ι : Type*} [LinearOrder ι] (d_s : ℝ) (x : ι → Plane)
    (tempG₁ tempG₂ : Finset ι) :
    splitOneGroup d_s x tempG₁ tempG₂ =
      if h : (selectClosestViolatingPair d_s x tempG₁).isSome then
        let p := (selectClosestViolatingPair d_s x tempG₁).get h
        if p.1 ∈ tempG₁ then
          splitOneGroup d_s x (tempG₁.erase p.1) (insert p.1 tempG₂)
        else
          (tempG₁, tempG₂)
      else
        (tempG₁, tempG₂) := by
  rw [splitOneGroup]
  simp only [dite_eq_ite]

/-- Greedy `DivideClosestTargets` algorithm: partitions a finite set `U` of targets with known
positions `x` into `d_s`-separated groups `G₁, …, G_{n_d}`. -/
noncomputable def divideClosestTargets {ι : Type*} [LinearOrder ι] (d_s : ℝ) (x : ι → Plane)
    (U : Finset ι) : List (Finset ι) :=
  if _hU : U.Nonempty then
    let step := splitOneGroup d_s x U ∅
    if _hlt : step.2.card < U.card then
      step.1 :: divideClosestTargets d_s x step.2
    else
      [U]
  else
    []
termination_by U.card

theorem divideClosestTargets_eq {ι : Type*} [LinearOrder ι] (d_s : ℝ) (x : ι → Plane)
    (U : Finset ι) :
    divideClosestTargets d_s x U =
      if U.Nonempty then
        let step := splitOneGroup d_s x U ∅
        if step.2.card < U.card then
          step.1 :: divideClosestTargets d_s x step.2
        else
          [U]
      else
        [] := by
  rw [divideClosestTargets]
  simp only [dite_eq_ite]

/-- Full Location-Based Time-Slot Assignment (LBTA): partitions targets with known positions
`known` via `divideClosestTargets d_s x known`, and assigns an exclusive singleton time slot `{u}`
to every target `u ∈ unknown \ known` whose position is not yet known. -/
noncomputable def lbtaSchedule {ι : Type*} [LinearOrder ι] (d_s : ℝ) (x : ι → Plane)
    (known unknown : Finset ι) : List (Finset ι) :=
  divideClosestTargets d_s x known ++
    ((unknown \ known).sort (· ≤ ·)).map fun u ↦ ({u} : Finset ι)

theorem lbtaSchedule_def {ι : Type*} [LinearOrder ι] (d_s : ℝ) (x : ι → Plane)
    (known unknown : Finset ι) :
    lbtaSchedule d_s x known unknown =
      divideClosestTargets d_s x known ++
        ((unknown \ known).sort (· ≤ ·)).map fun u ↦ ({u} : Finset ι) := by
  rfl

end Papers.arxiv_1312_5138
