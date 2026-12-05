module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dr. Mohammed Otair, "Approximate k-nearest
   neighbour based spatial clustering using k-d tree", arXiv:1303.1951,
   https://arxiv.org/abs/1303.1951. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Spatial Geometry, Bounding Boxes, and k-d Tree Structures

Core geometric carriers and data structures for the formalization of Dr. Mohammed Otair,
*"Approximate k-nearest neighbour based spatial clustering using k-d tree"* (`arXiv:1303.1951`,
Sections 2.1, 2.3, 3.2, and 3.3).

## Main definitions

- `Papers.arxiv_1303_1951.sqDist`: squared Euclidean distance on `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_1303_1951.intervalDist`: exact 1-D distance from a real coordinate to `[a, b]`.
- `Papers.arxiv_1303_1951.BoundingBox`: axis-aligned hyper-rectangle in `EuclideanSpace ℝ (Fin d)`
  with `SetLike` membership, coordinate clamping `clamp`, exact squared distance `sqDistTo`,
  Euclidean distance `distTo`, axis-aligned splits `splitLeft`/`splitRight`, and point-list
  enclosure `ofPoints`.
- `Papers.arxiv_1303_1951.KDNodeTree`: point-per-node k-d tree (Section 3.2).
- `Papers.arxiv_1303_1951.KDTree`: leaf-bucket hyperplane-splitting k-d tree (Sections 2.1, 2.3,
  and 3.3).

## Main results

- `sqDist_le_iff_dist_le` and `sqDist_lt_iff_dist_lt`: order equivalence between Euclidean distance
  and squared Euclidean distance (Section 3.2).
- `sqDist_ge_of_le_split` and `sqDist_ge_of_ge_split`: axis-aligned splitting hyperplane lower
  bounds for hypersphere pruning (Section 3.2).
- `BoundingBox.distTo_eq_infDist`: exactness of the box-to-query distance formula relative to
  `Metric.infDist` (Section 3.3).
- `BoundingBox.sqDistTo_splitLeft` and `BoundingBox.sqDistTo_splitRight` (plus their near/far
  corollaries): Arya–Mount $O(1)$ incremental box-distance update formulas (Section 3.3).
-/

public section

namespace Papers.arxiv_1303_1951

/-! ### Squared Euclidean distance and hyperplane pruning bounds -/

/-- Squared Euclidean distance between two points in `EuclideanSpace ℝ (Fin d)`, used to compare
distances without computing square roots (Section 3.2). -/
def sqDist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (x i - y i) ^ 2

/-- Squared Euclidean distance equals the square of Mathlib's `dist` on `EuclideanSpace ℝ (Fin d)`.
-/
theorem sqDist_eq_dist_sq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    sqDist x y = dist x y ^ 2 := by
  rw [sqDist, EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

/-- Squared Euclidean distance is always nonnegative. -/
theorem sqDist_nonneg {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ sqDist x y := by
  rw [sqDist_eq_dist_sq]
  exact sq_nonneg _

/-- The square root of `sqDist` recovers `dist`. -/
theorem sqrt_sqDist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (sqDist x y) = dist x y := by
  rw [sqDist_eq_dist_sq, Real.sqrt_sq dist_nonneg]

/-- Squared Euclidean distance from a point to itself is zero. -/
@[simp]
theorem sqDist_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : sqDist x x = 0 := by
  rw [sqDist_eq_dist_sq, dist_self, sq, mul_zero]

/-- Squared Euclidean distance is symmetric. -/
theorem sqDist_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : sqDist x y = sqDist y x := by
  rw [sqDist_eq_dist_sq, sqDist_eq_dist_sq, dist_comm]

/-- Squared distance is order-equivalent to Euclidean distance (`≤`), justifying comparison
without square roots (Section 3.2). -/
theorem sqDist_le_iff_dist_le {d : ℕ} (q x y : EuclideanSpace ℝ (Fin d)) :
    sqDist q x ≤ sqDist q y ↔ dist q x ≤ dist q y := by
  rw [sqDist_eq_dist_sq, sqDist_eq_dist_sq]
  constructor
  · intro h
    have hsqrt := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at hsqrt
  · intro h
    exact pow_le_pow_left₀ dist_nonneg h 2

/-- Squared distance is strictly order-equivalent to Euclidean distance (`<`) (Section 3.2). -/
theorem sqDist_lt_iff_dist_lt {d : ℕ} (q x y : EuclideanSpace ℝ (Fin d)) :
    sqDist q x < sqDist q y ↔ dist q x < dist q y := by
  rw [← not_le, ← not_le, sqDist_le_iff_dist_le]

/-- Any single coordinate squared difference lower-bounds the full squared Euclidean distance. -/
theorem coord_sq_le_sqDist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (x i - y i) ^ 2 ≤ sqDist x y := by
  rw [sqDist]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - y j)) (Finset.mem_univ i)

/-- Any single coordinate absolute difference lower-bounds Euclidean distance. -/
theorem abs_coord_sub_le_dist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i - y i| ≤ dist x y := by
  have h := coord_sq_le_sqDist x y i
  rw [sqDist_eq_dist_sq, ← sq_abs] at h
  have hsqrt := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq dist_nonneg] at hsqrt

/-- Hyperplane-pruning lower bound when `q` lies on the right (`s ≤ q i`) and `x` lies on the
left (`x i ≤ s`) of the axis-aligned hyperplane `{y | y i = s}` (Section 3.2). -/
theorem sqDist_ge_of_le_split {d : ℕ} {q x : EuclideanSpace ℝ (Fin d)} {i : Fin d} {s : ℝ}
    (hq : s ≤ q i) (hx : x i ≤ s) : (q i - s) ^ 2 ≤ sqDist q x := by
  have h1 : 0 ≤ q i - s := sub_nonneg.mpr hq
  have h2 : q i - s ≤ q i - x i := by linarith
  exact (pow_le_pow_left₀ h1 h2 2).trans (coord_sq_le_sqDist q x i)

/-- Hyperplane-pruning lower bound when `q` lies on the left (`q i ≤ s`) and `x` lies on the
right (`s ≤ x i`) of the axis-aligned hyperplane `{y | y i = s}` (Section 3.2). -/
theorem sqDist_ge_of_ge_split {d : ℕ} {q x : EuclideanSpace ℝ (Fin d)} {i : Fin d} {s : ℝ}
    (hq : q i ≤ s) (hx : s ≤ x i) : (s - q i) ^ 2 ≤ sqDist q x := by
  have h1 : 0 ≤ s - q i := sub_nonneg.mpr hq
  have h2 : s - q i ≤ x i - q i := by linarith
  have h3 : (s - q i) ^ 2 ≤ (x i - q i) ^ 2 := pow_le_pow_left₀ h1 h2 2
  have h4 : (x i - q i) ^ 2 = (q i - x i) ^ 2 := by ring
  rw [h4] at h3
  exact h3.trans (coord_sq_le_sqDist q x i)

/-- Distance version of the hyperplane-pruning lower bound (Section 3.2): whenever `q` and `x`
are separated by `{y | y i = s}`, `|q i - s| ≤ dist q x`. -/
theorem abs_sub_split_le_dist {d : ℕ} {q x : EuclideanSpace ℝ (Fin d)} {i : Fin d} {s : ℝ}
    (hsep : (s ≤ q i ∧ x i ≤ s) ∨ (q i ≤ s ∧ s ≤ x i)) : |q i - s| ≤ dist q x := by
  have hsq : (q i - s) ^ 2 ≤ sqDist q x := by
    rcases hsep with ⟨hq, hx⟩ | ⟨hq, hx⟩
    · exact sqDist_ge_of_le_split hq hx
    · have h := sqDist_ge_of_ge_split hq hx
      have heq : (q i - s) ^ 2 = (s - q i) ^ 2 := by ring
      rwa [heq]
  rw [sqDist_eq_dist_sq, ← sq_abs] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq dist_nonneg] at hsqrt

/-! ### 1-D interval distance -/

/-- Exact 1-D Euclidean distance from coordinate `q` to the closed interval `[a, b]` (for `a ≤ b`).
-/
def intervalDist (q a b : ℝ) : ℝ :=
  max 0 (max (a - q) (q - b))

/-- `intervalDist` is always nonnegative. -/
theorem intervalDist_nonneg (q a b : ℝ) : 0 ≤ intervalDist q a b :=
  le_max_left _ _

/-- When `q` lies inside `[a, b]`, its distance to `[a, b]` is zero. -/
theorem intervalDist_eq_zero_of_mem {q a b : ℝ} (ha : a ≤ q) (hb : q ≤ b) :
    intervalDist q a b = 0 := by
  rw [intervalDist, max_eq_left]
  exact max_le (by linarith) (by linarith)

/-- When `q ≤ a ≤ b`, `intervalDist q a b = a - q`. -/
theorem intervalDist_of_le_left {q a b : ℝ} (hqa : q ≤ a) (hab : a ≤ b) :
    intervalDist q a b = a - q := by
  rw [intervalDist]
  have h1 : q - b ≤ a - q := by linarith
  have h2 : 0 ≤ a - q := by linarith
  rw [max_eq_left h1, max_eq_right h2]

/-- When `a ≤ b ≤ q`, `intervalDist q a b = q - b`. -/
theorem intervalDist_of_right_le {q a b : ℝ} (hab : a ≤ b) (hbq : b ≤ q) :
    intervalDist q a b = q - b := by
  rw [intervalDist]
  have h1 : a - q ≤ q - b := by linarith
  have h2 : 0 ≤ q - b := by linarith
  rw [max_eq_right h1, max_eq_right h2]

/-- For any `x ∈ [a, b]`, `intervalDist q a b ≤ |q - x|`. -/
theorem intervalDist_le_abs_sub {q a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    intervalDist q a b ≤ |q - x| := by
  rw [intervalDist]
  refine max_le (abs_nonneg _) (max_le ?_ ?_)
  · have h1 : a - q ≤ x - q := by linarith
    have h2 : x - q ≤ |q - x| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact h1.trans h2
  · have h1 : q - b ≤ q - x := by linarith
    exact h1.trans (le_abs_self _)

/-- Clamping `q` to `[a, b]` achieves `intervalDist q a b` exactly. -/
theorem abs_sub_clamp_eq_intervalDist {q a b : ℝ} (hab : a ≤ b) :
    |q - min (max q a) b| = intervalDist q a b := by
  by_cases hqa : q ≤ a
  · rw [max_eq_right hqa, min_eq_left hab, intervalDist_of_le_left hqa hab]
    rw [abs_of_nonpos (by linarith)]
    ring
  · push Not at hqa
    rw [max_eq_left hqa.le]
    by_cases hqb : q ≤ b
    · rw [min_eq_left hqb, sub_self, abs_zero, intervalDist_eq_zero_of_mem hqa.le hqb]
    · push Not at hqb
      rw [min_eq_right hqb.le, intervalDist_of_right_le hab hqb.le]
      exact abs_of_nonneg (by linarith)

/-- Splitting `[a, b]` at `s ∈ [a, b]` does not change the interval distance to `[a, s]` when
`q ≤ s`. -/
theorem intervalDist_splitLeft_of_le {q a b s : ℝ} (has : a ≤ s) (hsb : s ≤ b) (hqs : q ≤ s) :
    intervalDist q a s = intervalDist q a b := by
  by_cases hqa : q ≤ a
  · rw [intervalDist_of_le_left hqa has, intervalDist_of_le_left hqa (has.trans hsb)]
  · push Not at hqa
    rw [intervalDist_eq_zero_of_mem hqa.le hqs,
      intervalDist_eq_zero_of_mem hqa.le (hqs.trans hsb)]

/-- Splitting `[a, b]` at `s ∈ [a, b]` does not change the interval distance to `[s, b]` when
`s ≤ q`. -/
theorem intervalDist_splitRight_of_ge {q a b s : ℝ} (has : a ≤ s) (hsb : s ≤ b) (hsq : s ≤ q) :
    intervalDist q s b = intervalDist q a b := by
  by_cases hqb : q ≤ b
  · rw [intervalDist_eq_zero_of_mem hsq hqb,
      intervalDist_eq_zero_of_mem (has.trans hsq) hqb]
  · push Not at hqb
    rw [intervalDist_of_right_le hsb hqb.le,
      intervalDist_of_right_le (has.trans hsb) hqb.le]

/-! ### Axis-aligned bounding boxes (hyper-rectangles) -/

/-- An axis-aligned hyper-rectangle `∏ i, [lo i, hi i]` in `EuclideanSpace ℝ (Fin d)`
(Sections 2.3 and 3.3). -/
@[ext]
structure BoundingBox (d : ℕ) where
  /-- Coordinate-wise lower bounds of the bounding box. -/
  lo : Fin d → ℝ
  /-- Coordinate-wise upper bounds of the bounding box. -/
  hi : Fin d → ℝ
  /-- Consistency condition ensuring the box is nonempty. -/
  le_bounds : ∀ i : Fin d, lo i ≤ hi i

namespace BoundingBox

/-- The carrier set of a `BoundingBox` in `EuclideanSpace ℝ (Fin d)`. -/
def toSet {d : ℕ} (B : BoundingBox d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, B.lo i ≤ x i ∧ x i ≤ B.hi i}

/-- Two bounding boxes with the same carrier set are equal. -/
theorem toSet_injective {d : ℕ} : Function.Injective (toSet (d := d)) := by
  intro B₁ B₂ h
  have hlo : B₁.lo = B₂.lo := by
    funext i
    have hmem₁ : WithLp.toLp 2 B₁.lo ∈ B₁.toSet := fun j ↦ ⟨le_rfl, B₁.le_bounds j⟩
    have hmem₂ : WithLp.toLp 2 B₂.lo ∈ B₂.toSet := fun j ↦ ⟨le_rfl, B₂.le_bounds j⟩
    rw [h] at hmem₁
    rw [← h] at hmem₂
    exact le_antisymm (hmem₂ i).1 (hmem₁ i).1
  have hhi : B₁.hi = B₂.hi := by
    funext i
    have hmem₁ : WithLp.toLp 2 B₁.hi ∈ B₁.toSet := fun j ↦ ⟨B₁.le_bounds j, le_rfl⟩
    have hmem₂ : WithLp.toLp 2 B₂.hi ∈ B₂.toSet := fun j ↦ ⟨B₂.le_bounds j, le_rfl⟩
    rw [h] at hmem₁
    rw [← h] at hmem₂
    exact le_antisymm (hmem₁ i).2 (hmem₂ i).2
  exact BoundingBox.ext hlo hhi

instance instSetLike {d : ℕ} : SetLike (BoundingBox d) (EuclideanSpace ℝ (Fin d)) where
  coe := toSet
  coe_injective := toSet_injective

/-- Characterization of point membership in a `BoundingBox`. -/
theorem mem_iff {d : ℕ} {B : BoundingBox d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ B ↔ ∀ i : Fin d, B.lo i ≤ x i ∧ x i ≤ B.hi i :=
  Iff.rfl

/-- Lower bound on every coordinate of a point inside a `BoundingBox`. -/
theorem lo_le_of_mem {d : ℕ} {B : BoundingBox d} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ B)
    (i : Fin d) : B.lo i ≤ x i :=
  (hx i).1

/-- Upper bound on every coordinate of a point inside a `BoundingBox`. -/
theorem le_hi_of_mem {d : ℕ} {B : BoundingBox d} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ B)
    (i : Fin d) : x i ≤ B.hi i :=
  (hx i).2

/-- Every `BoundingBox` is nonempty as a subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem nonempty {d : ℕ} (B : BoundingBox d) : (B : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  ⟨WithLp.toLp 2 B.lo, fun i ↦ ⟨le_rfl, B.le_bounds i⟩⟩

/-- Coordinate-wise orthogonal projection (clamping) of a query point `q` onto `B`. -/
def clamp {d : ℕ} (B : BoundingBox d) (q : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ min (max (q i) (B.lo i)) (B.hi i))

/-- Coordinate projection formula for `clamp`. -/
theorem clamp_apply {d : ℕ} (B : BoundingBox d) (q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    B.clamp q i = min (max (q i) (B.lo i)) (B.hi i) := by
  rw [clamp]

/-- The clamped point `B.clamp q` always belongs to `B`. -/
theorem clamp_mem {d : ℕ} (B : BoundingBox d) (q : EuclideanSpace ℝ (Fin d)) :
    B.clamp q ∈ B := by
  intro i
  rw [clamp_apply]
  exact ⟨le_min (le_max_right _ _) (B.le_bounds i), min_le_right _ _⟩

/-- Exact squared Euclidean distance from a query point `q` to the box `B` (Section 3.3). -/
def sqDistTo {d : ℕ} (B : BoundingBox d) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, intervalDist (q i) (B.lo i) (B.hi i) ^ 2

/-- Exact Euclidean distance from a query point `q` to the box `B` (Section 3.3). -/
noncomputable def distTo {d : ℕ} (B : BoundingBox d) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (B.sqDistTo q)

/-- `sqDistTo` is always nonnegative. -/
theorem sqDistTo_nonneg {d : ℕ} (B : BoundingBox d) (q : EuclideanSpace ℝ (Fin d)) :
    0 ≤ B.sqDistTo q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `distTo` is always nonnegative. -/
theorem distTo_nonneg {d : ℕ} (B : BoundingBox d) (q : EuclideanSpace ℝ (Fin d)) :
    0 ≤ B.distTo q :=
  Real.sqrt_nonneg _

/-- Square of `distTo` equals `sqDistTo`. -/
theorem distTo_sq {d : ℕ} (B : BoundingBox d) (q : EuclideanSpace ℝ (Fin d)) :
    B.distTo q ^ 2 = B.sqDistTo q :=
  Real.sq_sqrt (B.sqDistTo_nonneg q)

/-- `B.sqDistTo q` equals the squared Euclidean distance from `q` to `B.clamp q`. -/
theorem sqDistTo_eq_sqDist_clamp {d : ℕ} (B : BoundingBox d) (q : EuclideanSpace ℝ (Fin d)) :
    B.sqDistTo q = sqDist q (B.clamp q) := by
  rw [sqDistTo, sqDist]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [clamp_apply, ← abs_sub_clamp_eq_intervalDist (B.le_bounds i), sq_abs]

/-- `B.distTo q` equals the Euclidean distance from `q` to `B.clamp q`. -/
theorem distTo_eq_dist_clamp {d : ℕ} (B : BoundingBox d) (q : EuclideanSpace ℝ (Fin d)) :
    B.distTo q = dist q (B.clamp q) := by
  rw [distTo, sqDistTo_eq_sqDist_clamp, sqrt_sqDist]

/-- Squared box distance lower-bounds the squared distance to every point inside the box
(Section 3.3). -/
theorem sqDistTo_le_sqDist_of_mem {d : ℕ} {B : BoundingBox d} {q x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ B) : B.sqDistTo q ≤ sqDist q x := by
  rw [sqDistTo, sqDist]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := intervalDist_le_abs_sub (q := q i) (hx i).1 (hx i).2
  have hsq := pow_le_pow_left₀ (intervalDist_nonneg _ _ _) h 2
  rwa [sq_abs] at hsq

/-- Box distance lower-bounds the Euclidean distance to every point inside the box (Section 3.3).
-/
theorem distTo_le_dist_of_mem {d : ℕ} {B : BoundingBox d} {q x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ B) : B.distTo q ≤ dist q x := by
  rw [distTo, ← sqrt_sqDist]
  exact Real.sqrt_le_sqrt (sqDistTo_le_sqDist_of_mem hx)

/-- Exactness of box distance (Section 3.3): `B.distTo q` equals Mathlib's `Metric.infDist`
from `q` to the hyper-rectangle `B`. -/
theorem distTo_eq_infDist {d : ℕ} (B : BoundingBox d) (q : EuclideanSpace ℝ (Fin d)) :
    B.distTo q = Metric.infDist q (B : Set (EuclideanSpace ℝ (Fin d))) := by
  apply le_antisymm
  · exact (Metric.le_infDist B.nonempty).2 fun x hx ↦ distTo_le_dist_of_mem hx
  · rw [distTo_eq_dist_clamp]
    exact Metric.infDist_le_dist_of_mem (B.clamp_mem q)

/-- Left child box produced by splitting `B` along coordinate `axis` at
`cut ∈ [B.lo axis, B.hi axis]` (Sections 2.3 and 3.3). -/
def splitLeft {d : ℕ} (B : BoundingBox d) (axis : Fin d) (cut : ℝ)
    (hlo : B.lo axis ≤ cut) (_hhi : cut ≤ B.hi axis) : BoundingBox d where
  lo := B.lo
  hi := Function.update B.hi axis cut
  le_bounds := by
    intro j
    by_cases hj : j = axis
    · subst hj
      simp [hlo]
    · simp [hj, B.le_bounds j]

/-- Right child box produced by splitting `B` along coordinate `axis` at
`cut ∈ [B.lo axis, B.hi axis]` (Sections 2.3 and 3.3). -/
def splitRight {d : ℕ} (B : BoundingBox d) (axis : Fin d) (cut : ℝ)
    (_hlo : B.lo axis ≤ cut) (hhi : cut ≤ B.hi axis) : BoundingBox d where
  lo := Function.update B.lo axis cut
  hi := B.hi
  le_bounds := by
    intro j
    by_cases hj : j = axis
    · subst hj
      simp [hhi]
    · simp [hj, B.le_bounds j]

/-- Lower-bound coordinates of `splitLeft` agree with `B`. -/
@[simp]
theorem splitLeft_lo {d : ℕ} (B : BoundingBox d) (axis : Fin d) (cut : ℝ)
    (hlo : B.lo axis ≤ cut) (hhi : cut ≤ B.hi axis) :
    (B.splitLeft axis cut hlo hhi).lo = B.lo := by
  rw [splitLeft]

/-- Upper-bound coordinates of `splitLeft` update coordinate `axis` to `cut`. -/
@[simp]
theorem splitLeft_hi {d : ℕ} (B : BoundingBox d) (axis : Fin d) (cut : ℝ)
    (hlo : B.lo axis ≤ cut) (hhi : cut ≤ B.hi axis) :
    (B.splitLeft axis cut hlo hhi).hi = Function.update B.hi axis cut := by
  rw [splitLeft]

/-- Lower-bound coordinates of `splitRight` update coordinate `axis` to `cut`. -/
@[simp]
theorem splitRight_lo {d : ℕ} (B : BoundingBox d) (axis : Fin d) (cut : ℝ)
    (hlo : B.lo axis ≤ cut) (hhi : cut ≤ B.hi axis) :
    (B.splitRight axis cut hlo hhi).lo = Function.update B.lo axis cut := by
  rw [splitRight]

/-- Upper-bound coordinates of `splitRight` agree with `B`. -/
@[simp]
theorem splitRight_hi {d : ℕ} (B : BoundingBox d) (axis : Fin d) (cut : ℝ)
    (hlo : B.lo axis ≤ cut) (hhi : cut ≤ B.hi axis) :
    (B.splitRight axis cut hlo hhi).hi = B.hi := by
  rw [splitRight]

/-- Every point of `B` with `x axis ≤ cut` lies in `B.splitLeft`. -/
theorem mem_splitLeft_of_mem {d : ℕ} {B : BoundingBox d} {axis : Fin d} {cut : ℝ}
    {hlo : B.lo axis ≤ cut} {hhi : cut ≤ B.hi axis} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ B) (hcut : x axis ≤ cut) : x ∈ B.splitLeft axis cut hlo hhi := by
  intro j
  refine ⟨(hx j).1, ?_⟩
  by_cases hj : j = axis
  · subst hj
    simpa using hcut
  · simp [hj, (hx j).2]

/-- Every point of `B` with `cut ≤ x axis` lies in `B.splitRight`. -/
theorem mem_splitRight_of_mem {d : ℕ} {B : BoundingBox d} {axis : Fin d} {cut : ℝ}
    {hlo : B.lo axis ≤ cut} {hhi : cut ≤ B.hi axis} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ B) (hcut : cut ≤ x axis) : x ∈ B.splitRight axis cut hlo hhi := by
  intro j
  refine ⟨?_, (hx j).2⟩
  by_cases hj : j = axis
  · subst hj
    simpa using hcut
  · simp [hj, (hx j).1]

/-- `splitLeft` is contained in `B`. -/
theorem mem_of_mem_splitLeft {d : ℕ} {B : BoundingBox d} {axis : Fin d} {cut : ℝ}
    {hlo : B.lo axis ≤ cut} {hhi : cut ≤ B.hi axis} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ B.splitLeft axis cut hlo hhi) : x ∈ B := by
  intro j
  refine ⟨(hx j).1, ?_⟩
  by_cases hj : j = axis
  · subst hj
    have h1 := (hx j).2
    simp only [splitLeft_hi, Function.update_self] at h1
    exact h1.trans hhi
  · have h1 := (hx j).2
    simpa [hj] using h1

/-- `splitRight` is contained in `B`. -/
theorem mem_of_mem_splitRight {d : ℕ} {B : BoundingBox d} {axis : Fin d} {cut : ℝ}
    {hlo : B.lo axis ≤ cut} {hhi : cut ≤ B.hi axis} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ B.splitRight axis cut hlo hhi) : x ∈ B := by
  intro j
  refine ⟨?_, (hx j).2⟩
  by_cases hj : j = axis
  · subst hj
    have h1 := (hx j).1
    simp only [splitRight_lo, Function.update_self] at h1
    exact hlo.trans h1
  · have h1 := (hx j).1
    simpa [hj] using h1

/-- Arya–Mount incremental squared box-distance update for `splitLeft` (Section 3.3): only the
split coordinate changes between the parent rectangle and the left child rectangle. -/
theorem sqDistTo_splitLeft {d : ℕ} (B : BoundingBox d) (axis : Fin d) (cut : ℝ)
    (hlo : B.lo axis ≤ cut) (hhi : cut ≤ B.hi axis) (q : EuclideanSpace ℝ (Fin d)) :
    (B.splitLeft axis cut hlo hhi).sqDistTo q =
      B.sqDistTo q - intervalDist (q axis) (B.lo axis) (B.hi axis) ^ 2 +
        intervalDist (q axis) (B.lo axis) cut ^ 2 := by
  rw [sqDistTo, sqDistTo]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun j : Fin d ↦ intervalDist (q j) (B.lo j) (Function.update B.hi axis cut j) ^ 2)
    (Finset.mem_univ axis)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun j : Fin d ↦ intervalDist (q j) (B.lo j) (B.hi j) ^ 2)
    (Finset.mem_univ axis)
  have hrest :
      ∑ j ∈ Finset.univ.erase axis,
          intervalDist (q j) (B.lo j) (Function.update B.hi axis cut j) ^ 2 =
        ∑ j ∈ Finset.univ.erase axis, intervalDist (q j) (B.lo j) (B.hi j) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [splitLeft_lo, splitLeft_hi]
  rw [← h1, ← h2, Function.update_self, hrest]
  ring

/-- Arya–Mount incremental squared box-distance update for `splitRight` (Section 3.3): only the
split coordinate changes between the parent rectangle and the right child rectangle. -/
theorem sqDistTo_splitRight {d : ℕ} (B : BoundingBox d) (axis : Fin d) (cut : ℝ)
    (hlo : B.lo axis ≤ cut) (hhi : cut ≤ B.hi axis) (q : EuclideanSpace ℝ (Fin d)) :
    (B.splitRight axis cut hlo hhi).sqDistTo q =
      B.sqDistTo q - intervalDist (q axis) (B.lo axis) (B.hi axis) ^ 2 +
        intervalDist (q axis) cut (B.hi axis) ^ 2 := by
  rw [sqDistTo, sqDistTo]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun j : Fin d ↦ intervalDist (q j) (Function.update B.lo axis cut j) (B.hi j) ^ 2)
    (Finset.mem_univ axis)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun j : Fin d ↦ intervalDist (q j) (B.lo j) (B.hi j) ^ 2)
    (Finset.mem_univ axis)
  have hrest :
      ∑ j ∈ Finset.univ.erase axis,
          intervalDist (q j) (Function.update B.lo axis cut j) (B.hi j) ^ 2 =
        ∑ j ∈ Finset.univ.erase axis, intervalDist (q j) (B.lo j) (B.hi j) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [splitRight_lo, splitRight_hi]
  rw [← h1, ← h2, Function.update_self, hrest]
  ring

/-- Closer-child incremental update (`q axis ≤ cut`): the left child keeps the parent's exact
squared box distance (Section 3.3). -/
theorem sqDistTo_splitLeft_of_le {d : ℕ} (B : BoundingBox d) (axis : Fin d) (cut : ℝ)
    (hlo : B.lo axis ≤ cut) (hhi : cut ≤ B.hi axis) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q axis ≤ cut) :
    (B.splitLeft axis cut hlo hhi).sqDistTo q = B.sqDistTo q := by
  rw [sqDistTo_splitLeft, intervalDist_splitLeft_of_le hlo hhi hq]
  ring

/-- Closer-child incremental update (`cut ≤ q axis`): the right child keeps the parent's exact
squared box distance (Section 3.3). -/
theorem sqDistTo_splitRight_of_ge {d : ℕ} (B : BoundingBox d) (axis : Fin d) (cut : ℝ)
    (hlo : B.lo axis ≤ cut) (hhi : cut ≤ B.hi axis) {q : EuclideanSpace ℝ (Fin d)}
    (hq : cut ≤ q axis) :
    (B.splitRight axis cut hlo hhi).sqDistTo q = B.sqDistTo q := by
  rw [sqDistTo_splitRight, intervalDist_splitRight_of_ge hlo hhi hq]
  ring

/-- Farther-child incremental update (`q axis ≤ cut`): the right child's squared box distance
replaces only the split coordinate term with `(cut - q axis) ^ 2` (Section 3.3). -/
theorem sqDistTo_splitRight_of_le {d : ℕ} (B : BoundingBox d) (axis : Fin d) (cut : ℝ)
    (hlo : B.lo axis ≤ cut) (hhi : cut ≤ B.hi axis) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q axis ≤ cut) :
    (B.splitRight axis cut hlo hhi).sqDistTo q =
      B.sqDistTo q - intervalDist (q axis) (B.lo axis) (B.hi axis) ^ 2 +
        (cut - q axis) ^ 2 := by
  rw [sqDistTo_splitRight, intervalDist_of_le_left hq hhi]

/-- Farther-child incremental update (`cut ≤ q axis`): the left child's squared box distance
replaces only the split coordinate term with `(q axis - cut) ^ 2` (Section 3.3). -/
theorem sqDistTo_splitLeft_of_ge {d : ℕ} (B : BoundingBox d) (axis : Fin d) (cut : ℝ)
    (hlo : B.lo axis ≤ cut) (hhi : cut ≤ B.hi axis) {q : EuclideanSpace ℝ (Fin d)}
    (hq : cut ≤ q axis) :
    (B.splitLeft axis cut hlo hhi).sqDistTo q =
      B.sqDistTo q - intervalDist (q axis) (B.lo axis) (B.hi axis) ^ 2 +
        (q axis - cut) ^ 2 := by
  rw [sqDistTo_splitLeft, intervalDist_of_right_le hlo hq]

/-- Recursive coordinate minimum over a nonempty list of points. -/
private def minCoord {d : ℕ} (i : Fin d) :
    (ps : List (EuclideanSpace ℝ (Fin d))) → ps ≠ [] → ℝ
  | [p], _ => p i
  | p :: q :: rest, _ => min (p i) (minCoord i (q :: rest) (List.cons_ne_nil _ _))

/-- Recursive coordinate maximum over a nonempty list of points. -/
private def maxCoord {d : ℕ} (i : Fin d) :
    (ps : List (EuclideanSpace ℝ (Fin d))) → ps ≠ [] → ℝ
  | [p], _ => p i
  | p :: q :: rest, _ => max (p i) (maxCoord i (q :: rest) (List.cons_ne_nil _ _))

private theorem minCoord_le_mem {d : ℕ} (i : Fin d) :
    ∀ (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) {p : EuclideanSpace ℝ (Fin d)},
      p ∈ ps → minCoord i ps hne ≤ p i
  | [x], _, p, hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact le_rfl
  | x :: y :: rest, _, p, hp => by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (minCoord_le_mem i (y :: rest) (List.cons_ne_nil _ _) hp')

private theorem mem_le_maxCoord {d : ℕ} (i : Fin d) :
    ∀ (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) {p : EuclideanSpace ℝ (Fin d)},
      p ∈ ps → p i ≤ maxCoord i ps hne
  | [x], _, p, hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact le_rfl
  | x :: y :: rest, _, p, hp => by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact le_max_left _ _
      · exact (mem_le_maxCoord i (y :: rest) (List.cons_ne_nil _ _) hp').trans (le_max_right _ _)

/-- Minimal axis-aligned bounding box enclosing a nonempty list of points in
`EuclideanSpace ℝ (Fin d)`. -/
def ofPoints {d : ℕ} (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) : BoundingBox d where
  lo i := minCoord i ps hne
  hi i := maxCoord i ps hne
  le_bounds i := by
    cases ps with
    | nil => exact (hne rfl).elim
    | cons p rest =>
      exact (minCoord_le_mem i (p :: rest) hne List.mem_cons_self).trans
        (mem_le_maxCoord i (p :: rest) hne List.mem_cons_self)

/-- Every point in a nonempty list `ps` lies in `BoundingBox.ofPoints ps hne`. -/
theorem mem_ofPoints {d : ℕ} {ps : List (EuclideanSpace ℝ (Fin d))} (hne : ps ≠ [])
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ ps) : p ∈ ofPoints ps hne :=
  fun i ↦ ⟨minCoord_le_mem i ps hne hp, mem_le_maxCoord i ps hne hp⟩

end BoundingBox

/-! ### Point-per-node k-d tree (Section 3.2) -/

/-- A point-per-node k-d tree in `EuclideanSpace ℝ (Fin d)` where every internal node stores a
point and an axis-aligned splitting dimension (Section 3.2). -/
inductive KDNodeTree (d : ℕ) where
  /-- The empty k-d tree. -/
  | empty
  /-- A node storing a spatial point `pt`, a splitting dimension `axis`, and left/right subtrees.
  -/
  | node (pt : EuclideanSpace ℝ (Fin d)) (axis : Fin d) (left right : KDNodeTree d)

namespace KDNodeTree

/-- All points stored in a `KDNodeTree` in in-order traversal. -/
def points {d : ℕ} : KDNodeTree d → List (EuclideanSpace ℝ (Fin d))
  | .empty => []
  | .node pt _ l r => pt :: (l.points ++ r.points)

/-- `points` of the empty tree is empty. -/
@[simp]
theorem points_empty {d : ℕ} : (KDNodeTree.empty (d := d)).points = [] := by
  rw [points]

/-- `points` of a node tree prepends the node point to the subtrees' points. -/
@[simp]
theorem points_node {d : ℕ} (pt : EuclideanSpace ℝ (Fin d)) (axis : Fin d)
    (l r : KDNodeTree d) :
    (KDNodeTree.node pt axis l r).points = pt :: (l.points ++ r.points) := by
  rw [points]

/-- Total number of nodes in a `KDNodeTree`. -/
def size {d : ℕ} : KDNodeTree d → ℕ
  | .empty => 0
  | .node _ _ l r => 1 + l.size + r.size

/-- `size` of the empty tree is zero. -/
@[simp]
theorem size_empty {d : ℕ} : (KDNodeTree.empty (d := d)).size = 0 := by
  rw [size]

/-- `size` of a node tree. -/
@[simp]
theorem size_node {d : ℕ} (pt : EuclideanSpace ℝ (Fin d)) (axis : Fin d)
    (l r : KDNodeTree d) :
    (KDNodeTree.node pt axis l r).size = 1 + l.size + r.size := by
  rw [size]

/-- Number of nodes equals the number of stored points (exact linear space, Section 1). -/
theorem size_eq_points_length {d : ℕ} : ∀ t : KDNodeTree d, t.size = t.points.length
  | .empty => by rw [size_empty, points_empty]; rfl
  | .node _ _ l r => by
      simp only [size_node, points_node, List.length_cons, List.length_append,
        size_eq_points_length l, size_eq_points_length r]
      omega

/-- Height (number of levels) of a `KDNodeTree`. -/
def height {d : ℕ} : KDNodeTree d → ℕ
  | .empty => 0
  | .node _ _ l r => 1 + max l.height r.height

/-- `height` of the empty tree is zero. -/
@[simp]
theorem height_empty {d : ℕ} : (KDNodeTree.empty (d := d)).height = 0 := by
  rw [height]

/-- `height` of a node tree. -/
@[simp]
theorem height_node {d : ℕ} (pt : EuclideanSpace ℝ (Fin d)) (axis : Fin d)
    (l r : KDNodeTree d) :
    (KDNodeTree.node pt axis l r).height = 1 + max l.height r.height := by
  rw [height]

/-- Axis-aligned splitting invariant for `KDNodeTree` (Section 3.2): at every node
`(pt, axis, l, r)`, all points in `l` satisfy `x axis ≤ pt axis` and all points in `r` satisfy
`pt axis ≤ x axis`. -/
def IsValid {d : ℕ} : KDNodeTree d → Prop
  | .empty => True
  | .node pt axis l r =>
      (∀ x ∈ l.points, x axis ≤ pt axis) ∧
      (∀ x ∈ r.points, pt axis ≤ x axis) ∧
      l.IsValid ∧ r.IsValid

/-- The empty `KDNodeTree` is valid. -/
@[simp]
theorem isValid_empty {d : ℕ} : (KDNodeTree.empty (d := d)).IsValid :=
  trivial

/-- Structural characterization of `KDNodeTree.IsValid` at a node. -/
theorem isValid_node_iff {d : ℕ} {pt : EuclideanSpace ℝ (Fin d)} {axis : Fin d}
    {l r : KDNodeTree d} :
    (KDNodeTree.node pt axis l r).IsValid ↔
      (∀ x ∈ l.points, x axis ≤ pt axis) ∧
      (∀ x ∈ r.points, pt axis ≤ x axis) ∧
      l.IsValid ∧ r.IsValid :=
  Iff.rfl

end KDNodeTree

/-! ### Leaf-bucket hyperplane-splitting k-d tree (Sections 2.1, 2.3, and 3.3) -/

/-- A leaf-bucket k-d tree in `EuclideanSpace ℝ (Fin d)` where internal nodes specify an
axis-aligned splitting hyperplane `{x | x axis = cut}` and leaves store point buckets
(Sections 2.1, 2.3, and 3.3). -/
inductive KDTree (d : ℕ) where
  /-- A leaf cell storing a bucket of points. -/
  | leaf (bucket : List (EuclideanSpace ℝ (Fin d)))
  /-- An internal splitting node dividing along coordinate `axis` at threshold `cut`. -/
  | split (axis : Fin d) (cut : ℝ) (left right : KDTree d)

namespace KDTree

/-- All points stored across the leaf buckets of a `KDTree`. -/
def points {d : ℕ} : KDTree d → List (EuclideanSpace ℝ (Fin d))
  | .leaf bucket => bucket
  | .split _ _ l r => l.points ++ r.points

/-- `points` of a leaf equals its bucket. -/
@[simp]
theorem points_leaf {d : ℕ} (bucket : List (EuclideanSpace ℝ (Fin d))) :
    (KDTree.leaf bucket).points = bucket := by
  rw [points]

/-- `points` of a split node concatenates the left and right subtree points. -/
@[simp]
theorem points_split {d : ℕ} (axis : Fin d) (cut : ℝ) (l r : KDTree d) :
    (KDTree.split axis cut l r).points = l.points ++ r.points := by
  rw [points]

/-- Total number of nodes (internal splits plus leaves) in a `KDTree`. -/
def nodeCount {d : ℕ} : KDTree d → ℕ
  | .leaf _ => 1
  | .split _ _ l r => 1 + l.nodeCount + r.nodeCount

/-- `nodeCount` of a leaf is 1. -/
@[simp]
theorem nodeCount_leaf {d : ℕ} (bucket : List (EuclideanSpace ℝ (Fin d))) :
    (KDTree.leaf bucket).nodeCount = 1 := by
  rw [nodeCount]

/-- `nodeCount` of a split node. -/
@[simp]
theorem nodeCount_split {d : ℕ} (axis : Fin d) (cut : ℝ) (l r : KDTree d) :
    (KDTree.split axis cut l r).nodeCount = 1 + l.nodeCount + r.nodeCount := by
  rw [nodeCount]

/-- Number of leaves in a `KDTree`. -/
def leafCount {d : ℕ} : KDTree d → ℕ
  | .leaf _ => 1
  | .split _ _ l r => l.leafCount + r.leafCount

/-- `leafCount` of a leaf is 1. -/
@[simp]
theorem leafCount_leaf {d : ℕ} (bucket : List (EuclideanSpace ℝ (Fin d))) :
    (KDTree.leaf bucket).leafCount = 1 := by
  rw [leafCount]

/-- `leafCount` of a split node. -/
@[simp]
theorem leafCount_split {d : ℕ} (axis : Fin d) (cut : ℝ) (l r : KDTree d) :
    (KDTree.split axis cut l r).leafCount = l.leafCount + r.leafCount := by
  rw [leafCount]

/-- Every `KDTree` has at least one leaf. -/
theorem leafCount_pos {d : ℕ} : ∀ t : KDTree d, 1 ≤ t.leafCount
  | .leaf _ => by rw [leafCount_leaf]
  | .split _ _ l _ => by
      rw [leafCount_split]
      have hl := leafCount_pos l
      omega

/-- Every full binary `KDTree` has `nodeCount = 2 * leafCount - 1` (linear space in leaf count). -/
theorem nodeCount_eq_two_mul_leafCount_sub_one {d : ℕ} :
    ∀ t : KDTree d, t.nodeCount = 2 * t.leafCount - 1
  | .leaf _ => by rw [nodeCount_leaf, leafCount_leaf]
  | .split _ _ l r => by
      have hl := nodeCount_eq_two_mul_leafCount_sub_one l
      have hr := nodeCount_eq_two_mul_leafCount_sub_one r
      have hlp := leafCount_pos l
      have hrp := leafCount_pos r
      simp only [nodeCount_split, leafCount_split]
      omega

/-- Height (maximum number of splitting levels from root to leaf) of a `KDTree`. -/
def height {d : ℕ} : KDTree d → ℕ
  | .leaf _ => 0
  | .split _ _ l r => 1 + max l.height r.height

/-- `height` of a leaf is zero. -/
@[simp]
theorem height_leaf {d : ℕ} (bucket : List (EuclideanSpace ℝ (Fin d))) :
    (KDTree.leaf bucket).height = 0 := by
  rw [height]

/-- `height` of a split node. -/
@[simp]
theorem height_split {d : ℕ} (axis : Fin d) (cut : ℝ) (l r : KDTree d) :
    (KDTree.split axis cut l r).height = 1 + max l.height r.height := by
  rw [height]

/-- Maximum bucket size across all leaves of a `KDTree`. -/
def maxBucketSize {d : ℕ} : KDTree d → ℕ
  | .leaf bucket => bucket.length
  | .split _ _ l r => max l.maxBucketSize r.maxBucketSize

/-- `maxBucketSize` of a leaf is the length of its bucket. -/
@[simp]
theorem maxBucketSize_leaf {d : ℕ} (bucket : List (EuclideanSpace ℝ (Fin d))) :
    (KDTree.leaf bucket).maxBucketSize = bucket.length := by
  rw [maxBucketSize]

/-- `maxBucketSize` of a split node. -/
@[simp]
theorem maxBucketSize_split {d : ℕ} (axis : Fin d) (cut : ℝ) (l r : KDTree d) :
    (KDTree.split axis cut l r).maxBucketSize = max l.maxBucketSize r.maxBucketSize := by
  rw [maxBucketSize]

/-- Axis-aligned hyperplane-partitioning invariant for `KDTree` (Sections 2.1 and 2.3). -/
def IsValid {d : ℕ} : KDTree d → Prop
  | .leaf _ => True
  | .split axis cut l r =>
      (∀ x ∈ l.points, x axis ≤ cut) ∧
      (∀ x ∈ r.points, cut ≤ x axis) ∧
      l.IsValid ∧ r.IsValid

/-- Every leaf `KDTree` is valid. -/
@[simp]
theorem isValid_leaf {d : ℕ} (bucket : List (EuclideanSpace ℝ (Fin d))) :
    (KDTree.leaf bucket).IsValid :=
  trivial

/-- Structural characterization of `KDTree.IsValid` at a split node. -/
theorem isValid_split_iff {d : ℕ} {axis : Fin d} {cut : ℝ} {l r : KDTree d} :
    (KDTree.split axis cut l r).IsValid ↔
      (∀ x ∈ l.points, x axis ≤ cut) ∧
      (∀ x ∈ r.points, cut ≤ x axis) ∧
      l.IsValid ∧ r.IsValid :=
  Iff.rfl

/-- Recursive bounding-box consistency invariant `t.BoundedBy B` (Section 3.3): every leaf bucket
lies inside its enclosing cell box, and every split cut lies within `[B.lo axis, B.hi axis]` with
subtrees bounded by `B.splitLeft` and `B.splitRight`. -/
def BoundedBy {d : ℕ} : BoundingBox d → KDTree d → Prop
  | B, .leaf bucket => ∀ x ∈ bucket, x ∈ B
  | B, .split axis cut l r =>
      ∃ (hlo : B.lo axis ≤ cut) (hhi : cut ≤ B.hi axis),
        BoundedBy (B.splitLeft axis cut hlo hhi) l ∧
        BoundedBy (B.splitRight axis cut hlo hhi) r

/-- Characterization of `BoundedBy` at a leaf. -/
theorem boundedBy_leaf_iff {d : ℕ} {B : BoundingBox d}
    {bucket : List (EuclideanSpace ℝ (Fin d))} :
    BoundedBy B (.leaf bucket) ↔ ∀ x ∈ bucket, x ∈ B :=
  Iff.rfl

/-- Characterization of `BoundedBy` at a split node. -/
theorem boundedBy_split_iff {d : ℕ} {B : BoundingBox d} {axis : Fin d} {cut : ℝ}
    {l r : KDTree d} :
    BoundedBy B (.split axis cut l r) ↔
      ∃ (hlo : B.lo axis ≤ cut) (hhi : cut ≤ B.hi axis),
        BoundedBy (B.splitLeft axis cut hlo hhi) l ∧
        BoundedBy (B.splitRight axis cut hlo hhi) r :=
  Iff.rfl

/-- Every point stored in a tree satisfying `BoundedBy B` lies in `B`. -/
theorem mem_box_of_boundedBy {d : ℕ} :
    ∀ {B : BoundingBox d} {t : KDTree d}, BoundedBy B t →
      ∀ x ∈ t.points, x ∈ B
  | _, .leaf _, hB, x, hx => hB x hx
  | _, .split _ _ _ _, ⟨_, _, hL, hR⟩, x, hx => by
      simp only [points_split, List.mem_append] at hx
      rcases hx with hxL | hxR
      · exact BoundingBox.mem_of_mem_splitLeft (mem_box_of_boundedBy hL x hxL)
      · exact BoundingBox.mem_of_mem_splitRight (mem_box_of_boundedBy hR x hxR)

/-- Every box-bounded `KDTree` satisfies `IsValid`. -/
theorem isValid_of_boundedBy {d : ℕ} :
    ∀ {B : BoundingBox d} {t : KDTree d}, BoundedBy B t → t.IsValid
  | _, .leaf _, _ => trivial
  | _, .split axis cut _ _, ⟨_, _, hL, hR⟩ => by
      refine ⟨?_, ?_, isValid_of_boundedBy hL, isValid_of_boundedBy hR⟩
      · intro x hx
        have hmem := (mem_box_of_boundedBy hL x hx axis).2
        simpa using hmem
      · intro x hx
        have hmem := (mem_box_of_boundedBy hR x hx axis).1
        simpa using hmem

end KDTree

end Papers.arxiv_1303_1951
