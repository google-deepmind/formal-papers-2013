module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R H Vishwanath, T V Samartha, K C
   Srikantaiah, K R Venugopal, L M Patnaik, "DRSP : Dimension Reduction For Similarity Matching
   And Pruning Of Time Series Data Streams", arXiv:1312.2669, https://arxiv.org/abs/1312.2669,
   DOI: https://doi.org/10.5121/ijdkp.2013.3607. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for DRSP (`arXiv:1312.2669`)

Core mathematical definitions and semantic API lemmas for *DRSP : Dimension Reduction For
Similarity Matching And Pruning Of Time Series Data Streams* by R H Vishwanath, T V Samartha,
K C Srikantaiah, K R Venugopal, and L M Patnaik (`arXiv:1312.2669`,
`paper.md`).

## Main definitions

- `drf`: Dimension Reduction Factor $\mathrm{DRF} = 1 / \mathrm{seg\_size}^l$
  (`paper.md:10, 166, 289, 310`).
- `msmStep`, `msmLevel`, `msmLift`: Single-level ($\mathrm{MSM}_1$) and recursive $l$-level
  Multi-level Segment Mean ($\mathrm{MSM}_l$, Eqs. (2)–(8), `paper.md:122-162`) and its
  piecewise-constant reconstruction.
- `slidingWindow`, `reducedWindowSize`: Sliding window $\mathrm{Win}(T)$ of the most recent
  `wsize` stream elements (`paper.md:88, 299, 348`).
- `IsSimilarPair`, `HasSimilarRealization`: Euclidean/metric similarity matching predicates
  $\mathrm{dist}(x, y) \le \delta$ (`paper.md:91`).
- `Hypersphere`, `BoundedObject`, `shouldPrune`: Bounding hypersphere carrier backed by
  `Metric.closedBall`, canonical centroid-and-radius construction for finite point sets, and the
  Pruning Lemma criterion $\mathrm{dist}(c_1, c_2) - r_1 - r_2 > \delta$ (`paper.md:195-197`).
-/

public section

namespace Papers.arxiv_1312_2669

/-! ### Dimension Reduction Factor (DRF) -/

/-- Dimension Reduction Factor $\mathrm{DRF} = 1 / \mathrm{seg\_size}^l$
(`paper.md:10, 166, 289, 310, 329`). -/
noncomputable def drf (segSize levels : ℕ) : ℝ :=
  1 / (segSize : ℝ) ^ levels

/-- At zero MSM levels, the Dimension Reduction Factor is `1`. -/
@[simp]
theorem drf_zero_levels (segSize : ℕ) : drf segSize 0 = 1 := by
  simp [drf]

/-- One additional MSM level multiplies the Dimension Reduction Factor by `segSize⁻¹`. -/
theorem drf_succ_levels (segSize levels : ℕ) :
    drf segSize (levels + 1) = drf segSize levels / (segSize : ℝ) := by
  simp only [drf, pow_succ, div_div]

/-- The Dimension Reduction Factor is strictly positive whenever `0 < segSize`. -/
theorem drf_pos {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) : 0 < drf segSize levels := by
  unfold drf
  positivity

/-- The Dimension Reduction Factor is always nonnegative. -/
theorem drf_nonneg (segSize levels : ℕ) : 0 ≤ drf segSize levels := by
  unfold drf
  positivity

/-- The Dimension Reduction Factor is at most `1` whenever `0 < segSize`. -/
theorem drf_le_one {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) :
    drf segSize levels ≤ 1 := by
  unfold drf
  have h1 : (1 : ℝ) ≤ (segSize : ℝ) := by exact_mod_cast hs
  have hpow : (1 : ℝ) ≤ (segSize : ℝ) ^ levels := one_le_pow₀ h1
  exact div_le_one_of_le₀ hpow (by positivity)

/-- Increasing the number of MSM levels monotonically decreases the Dimension Reduction Factor
when `0 < segSize`. -/
theorem drf_antitone_levels {segSize l₁ l₂ : ℕ} (hs : 0 < segSize) (hl : l₁ ≤ l₂) :
    drf segSize l₂ ≤ drf segSize l₁ := by
  unfold drf
  have h1 : (1 : ℝ) ≤ (segSize : ℝ) := by exact_mod_cast hs
  have hpow : (segSize : ℝ) ^ l₁ ≤ (segSize : ℝ) ^ l₂ := pow_le_pow_right₀ h1 hl
  exact one_div_le_one_div_of_le (by positivity) hpow

/-- Increasing the segment size monotonically decreases the Dimension Reduction Factor. -/
theorem drf_antitone_segSize {s₁ s₂ levels : ℕ} (hs : 0 < s₁) (hle : s₁ ≤ s₂) :
    drf s₂ levels ≤ drf s₁ levels := by
  unfold drf
  have hle' : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hle
  have hpow : (s₁ : ℝ) ^ levels ≤ (s₂ : ℝ) ^ levels := pow_le_pow_left₀ (by positivity) hle' levels
  exact one_div_le_one_div_of_le (by positivity) hpow

/-- Multiplication of `drf` by `(segSize : ℝ) ^ levels` equals `1` when `0 < segSize`. -/
theorem drf_mul_pow {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) :
    drf segSize levels * (segSize : ℝ) ^ levels = 1 := by
  unfold drf
  have hne : ((segSize : ℝ) ^ levels) ≠ 0 := by positivity
  exact one_div_mul_cancel hne

/-- Closed form of `drf` as an inverse of the cast natural power `(segSize ^ levels : ℕ)`. -/
theorem drf_eq_inv_natCast_pow (segSize levels : ℕ) :
    drf segSize levels = ((segSize ^ levels : ℕ) : ℝ)⁻¹ := by
  simp [drf]

/-! ### Multi-level Segment Mean (MSM) -/

/-- Single-level Multi-level Segment Mean ($\mathrm{MSM}_1$, Section 6.A Eqs. (2)–(3),
`paper.md:122-136`). Partitions `stream` into disjoint contiguous segments of size `segSize`
and replaces each complete segment with its arithmetic mean. Returns `[]` if `segSize = 0`. -/
noncomputable def msmStep {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (segSize : ℕ) (stream : List E) : List E :=
  if _h : segSize = 0 then []
  else
    List.ofFn fun k : Fin (stream.length / segSize) ↦
      (segSize : ℝ)⁻¹ •
        ∑ j : Fin segSize,
          stream[k.val * segSize + j.val]'(by
            have hk : k.val + 1 ≤ stream.length / segSize := k.isLt
            calc
              k.val * segSize + j.val < k.val * segSize + segSize :=
                Nat.add_lt_add_left j.isLt _
              _ = (k.val + 1) * segSize := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ (stream.length / segSize) * segSize :=
                Nat.mul_le_mul_right segSize hk
              _ ≤ stream.length := Nat.div_mul_le_self stream.length segSize)

/-- `msmStep` with segment size `0` yields the empty list. -/
@[simp]
theorem msmStep_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (stream : List E) :
    msmStep 0 stream = [] := by
  simp [msmStep]

/-- `msmStep` on an empty stream yields the empty list. -/
@[simp]
theorem msmStep_nil {E : Type*} [AddCommMonoid E] [Module ℝ E] (segSize : ℕ) :
    msmStep segSize ([] : List E) = [] := by
  unfold msmStep
  split_ifs
  · rfl
  · simp

/-- Length of `msmStep segSize stream` for positive `segSize` (`paper.md:122`). -/
theorem msmStep_length {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) (stream : List E) :
    (msmStep segSize stream).length = stream.length / segSize := by
  simp [msmStep, Nat.ne_of_gt hs]

/-- Elementwise formula for `msmStep` at 0-based segment index `k` (`paper.md:134`). -/
theorem msmStep_getElem {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) (stream : List E) (k : ℕ)
    (hk : k < (msmStep segSize stream).length) :
    (msmStep segSize stream)[k] =
      (segSize : ℝ)⁻¹ •
        ∑ j : Fin segSize,
          stream[k * segSize + j.val]'(by
            have hk' : k + 1 ≤ stream.length / segSize := by
              rwa [msmStep_length hs] at hk
            calc
              k * segSize + j.val < k * segSize + segSize :=
                Nat.add_lt_add_left j.isLt _
              _ = (k + 1) * segSize := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ (stream.length / segSize) * segSize :=
                Nat.mul_le_mul_right segSize hk'
              _ ≤ stream.length := Nat.div_mul_le_self stream.length segSize) := by
  have hne : segSize ≠ 0 := Nat.ne_of_gt hs
  simp [msmStep, hne]

/-- Recursive $l$-level Multi-level Segment Mean ($\mathrm{MSM}_l$, Section 6.A Eqs. (4)–(6),
`paper.md:137-156`): $\mathrm{MSM}_0(T) = T$ and
$\mathrm{MSM}_{l+1}(T) = \mathrm{MSM}_1(\mathrm{MSM}_l(T))$. -/
noncomputable def msmLevel {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (segSize : ℕ) : ℕ → List E → List E
  | 0, stream => stream
  | l + 1, stream => msmStep segSize (msmLevel segSize l stream)

/-- Level `0` of MSM is the original stream (`MSM_0 = T`, `paper.md:156`). -/
@[simp]
theorem msmLevel_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (segSize : ℕ) (stream : List E) :
    msmLevel segSize 0 stream = stream := by
  rfl

/-- Recursive step of MSM from level `l` to level `l + 1` (Eq. (6), `paper.md:153`). -/
@[simp]
theorem msmLevel_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (segSize l : ℕ) (stream : List E) :
    msmLevel segSize (l + 1) stream = msmStep segSize (msmLevel segSize l stream) := by
  rfl

/-- `msmLevel` on an empty stream is empty at every level. -/
@[simp]
theorem msmLevel_nil {E : Type*} [AddCommMonoid E] [Module ℝ E] (segSize levels : ℕ) :
    msmLevel segSize levels ([] : List E) = [] := by
  induction levels with
  | zero => rfl
  | succ l ih => simp [ih]

/-- Piecewise-constant reconstruction lifting the level-`levels` MSM summary back to length
`(msmLevel segSize levels stream).length * segSize ^ levels` by repeating each segment mean
`segSize ^ levels` times. -/
noncomputable def msmLift {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (segSize levels : ℕ) (stream : List E) : List E :=
  if _h : segSize = 0 then
    if levels = 0 then stream else []
  else
    let reduced := msmLevel segSize levels stream
    let blockSize := segSize ^ levels
    List.ofFn fun i : Fin (reduced.length * blockSize) ↦
      reduced[i.val / blockSize]'(Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using i.isLt))

/-- Length of `msmLift` for positive `segSize`. -/
theorem msmLift_length {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) (stream : List E) :
    (msmLift segSize levels stream).length =
      (msmLevel segSize levels stream).length * segSize ^ levels := by
  simp [msmLift, Nat.ne_of_gt hs]

/-- Elementwise value of `msmLift` for positive `segSize`. -/
theorem msmLift_getElem {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) (stream : List E) (i : ℕ)
    (hi : i < (msmLift segSize levels stream).length) :
    (msmLift segSize levels stream)[i] =
      (msmLevel segSize levels stream)[i / segSize ^ levels]'(by
        have hi' : i < (msmLevel segSize levels stream).length * segSize ^ levels := by
          rwa [msmLift_length hs] at hi
        exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hi')) := by
  have hne : segSize ≠ 0 := Nat.ne_of_gt hs
  simp [msmLift, hne]

/-! ### Sliding Window & Similarity Matching -/

/-- Sliding Window $\mathrm{Win}(T)$ containing the latest `wsize` elements of `stream`
(Section 4, `paper.md:88`). -/
def slidingWindow {α : Type*} (wsize : ℕ) (stream : List α) : List α :=
  stream.drop (stream.length - wsize)

/-- Reduced sliding window size `win_size(reduced) = ⌊wsize / segSize ^ levels⌋`
(`paper.md:299, 348`). -/
def reducedWindowSize (segSize levels wsize : ℕ) : ℕ :=
  wsize / segSize ^ levels

/-- Closed form of `reducedWindowSize` as natural floor division by `segSize ^ levels`. -/
theorem reducedWindowSize_eq_div (segSize levels wsize : ℕ) :
    reducedWindowSize segSize levels wsize = wsize / segSize ^ levels := by
  rfl

/-- Length of `slidingWindow wsize stream` equals `min wsize stream.length`. -/
theorem slidingWindow_length {α : Type*} (wsize : ℕ) (stream : List α) :
    (slidingWindow wsize stream).length = min wsize stream.length := by
  unfold slidingWindow
  rw [List.length_drop]
  omega

/-- When `wsize ≤ stream.length`, `slidingWindow wsize stream` has exact length `wsize`. -/
theorem slidingWindow_length_of_le {α : Type*} {wsize : ℕ} {stream : List α}
    (h : wsize ≤ stream.length) :
    (slidingWindow wsize stream).length = wsize := by
  rw [slidingWindow_length, Nat.min_eq_left h]

/-- Length of `slidingWindow wsize stream` is always at most `wsize`. -/
theorem slidingWindow_length_le {α : Type*} (wsize : ℕ) (stream : List α) :
    (slidingWindow wsize stream).length ≤ wsize := by
  rw [slidingWindow_length]
  exact Nat.min_le_left wsize stream.length

/-- When `stream.length ≤ wsize`, `slidingWindow wsize stream` equals the entire `stream`. -/
theorem slidingWindow_eq_self_of_le {α : Type*} {wsize : ℕ} {stream : List α}
    (h : stream.length ≤ wsize) :
    slidingWindow wsize stream = stream := by
  unfold slidingWindow
  rw [Nat.sub_eq_zero_of_le h, List.drop_zero]

/-- Every element of `slidingWindow wsize stream` belongs to `stream`. -/
theorem mem_of_mem_slidingWindow {α : Type*} {wsize : ℕ} {stream : List α} {x : α}
    (hx : x ∈ slidingWindow wsize stream) : x ∈ stream :=
  List.mem_of_mem_drop hx

/-- Elementwise indexing of `slidingWindow wsize stream` when `wsize ≤ stream.length`:
entry `k` is `stream[stream.length - wsize + k]` (`paper.md:88`). -/
theorem slidingWindow_getElem {α : Type*} {wsize : ℕ} {stream : List α}
    (hle : wsize ≤ stream.length) (k : ℕ) (hk : k < (slidingWindow wsize stream).length) :
    (slidingWindow wsize stream)[k] =
      stream[stream.length - wsize + k]'(by
        have hk' : k < wsize := by rwa [slidingWindow_length_of_le hle] at hk
        omega) := by
  simp [slidingWindow]

/-- Appending a new matched element `x` to a stream of length at least `wsize` (`0 < wsize`)
slides the window forward by one position: it drops the oldest element and appends `x`
(`paper.md:88`). -/
theorem slidingWindow_append_singleton {α : Type*} {wsize : ℕ} {stream : List α}
    (hw : 0 < wsize) (hle : wsize ≤ stream.length) (x : α) :
    slidingWindow wsize (stream ++ [x]) = (slidingWindow wsize stream).tail ++ [x] := by
  unfold slidingWindow
  have hlen : (stream ++ [x]).length = stream.length + 1 := by simp
  rw [hlen]
  have hsub : stream.length + 1 - wsize = (stream.length - wsize) + 1 := by omega
  rw [hsub, List.drop_append_of_le_length (by omega), List.tail_drop]

/-- The reduced sliding window size is bounded by `DRF * wsize` (`paper.md:299, 348`). -/
theorem reducedWindowSize_le_drf_mul {segSize : ℕ} (hs : 0 < segSize) (levels wsize : ℕ) :
    (reducedWindowSize segSize levels wsize : ℝ) ≤ drf segSize levels * (wsize : ℝ) := by
  unfold reducedWindowSize
  rw [drf_eq_inv_natCast_pow]
  have hpow : (0 : ℝ) < ((segSize ^ levels : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos hs
  have hmul :
      ((wsize / segSize ^ levels : ℕ) : ℝ) * ((segSize ^ levels : ℕ) : ℝ) ≤ (wsize : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self wsize (segSize ^ levels)
  calc
    ((wsize / segSize ^ levels : ℕ) : ℝ) =
        ((wsize / segSize ^ levels : ℕ) : ℝ) * ((segSize ^ levels : ℕ) : ℝ) *
          ((segSize ^ levels : ℕ) : ℝ)⁻¹ := by
      rw [mul_inv_cancel_right₀ (ne_of_gt hpow)]
    _ ≤ (wsize : ℝ) * ((segSize ^ levels : ℕ) : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (le_of_lt hpow))
    _ = ((segSize ^ levels : ℕ) : ℝ)⁻¹ * (wsize : ℝ) := mul_comm _ _

/-- When `segSize ^ levels ∣ wsize`, the reduced sliding window size equals `DRF * wsize`
exactly (`paper.md:299, 348`). -/
theorem reducedWindowSize_eq_drf_mul {segSize levels wsize : ℕ} (hs : 0 < segSize)
    (hdvd : segSize ^ levels ∣ wsize) :
    (reducedWindowSize segSize levels wsize : ℝ) = drf segSize levels * (wsize : ℝ) := by
  unfold reducedWindowSize
  rw [drf_eq_inv_natCast_pow]
  have hpow : (0 : ℝ) < ((segSize ^ levels : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos hs
  have hmul :
      ((wsize / segSize ^ levels : ℕ) : ℝ) * ((segSize ^ levels : ℕ) : ℝ) = (wsize : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  calc
    ((wsize / segSize ^ levels : ℕ) : ℝ) =
        ((wsize / segSize ^ levels : ℕ) : ℝ) * ((segSize ^ levels : ℕ) : ℝ) *
          ((segSize ^ levels : ℕ) : ℝ)⁻¹ := by
      rw [mul_inv_cancel_right₀ (ne_of_gt hpow)]
    _ = (wsize : ℝ) * ((segSize ^ levels : ℕ) : ℝ)⁻¹ := by rw [hmul]
    _ = ((segSize ^ levels : ℕ) : ℝ)⁻¹ * (wsize : ℝ) := mul_comm _ _

/-- Pointwise similarity matching predicate $\mathrm{dist}(x, y) \le \delta$
(Section 4, `paper.md:91`). -/
def IsSimilarPair {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (x y : E) : Prop :=
  dist x y ≤ δ

/-- Characterization of `IsSimilarPair`. -/
theorem isSimilarPair_iff {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {x y : E} :
    IsSimilarPair δ x y ↔ dist x y ≤ δ := by
  rfl

/-- Similarity matching is symmetric. -/
theorem isSimilarPair_symm {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {x y : E} :
    IsSimilarPair δ x y ↔ IsSimilarPair δ y x := by
  simp only [IsSimilarPair, dist_comm]

/-- Every point is similar to itself for any nonnegative threshold `δ`. -/
theorem isSimilarPair_self {E : Type*} [PseudoMetricSpace E] {δ : ℝ} (hδ : 0 ≤ δ) (x : E) :
    IsSimilarPair δ x x := by
  simpa [IsSimilarPair] using hδ

/-- Monotonicity of similarity matching in the distance threshold `δ`. -/
theorem IsSimilarPair.mono {E : Type*} [PseudoMetricSpace E] {δ₁ δ₂ : ℝ} {x y : E}
    (h : IsSimilarPair δ₁ x y) (hle : δ₁ ≤ δ₂) : IsSimilarPair δ₂ x y :=
  le_trans h hle

/-- Two data objects (sets of possible realizations) admit a `δ`-similar pair if there exist
`p ∈ S₁` and `q ∈ S₂` with `dist p q ≤ δ` (`paper.md:91, 195`). -/
def HasSimilarRealization {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (S₁ S₂ : Set E) : Prop :=
  ∃ p ∈ S₁, ∃ q ∈ S₂, IsSimilarPair δ p q

/-- Characterization of `HasSimilarRealization`. -/
theorem hasSimilarRealization_iff {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {S₁ S₂ : Set E} :
    HasSimilarRealization δ S₁ S₂ ↔ ∃ p ∈ S₁, ∃ q ∈ S₂, dist p q ≤ δ := by
  rfl

/-- `HasSimilarRealization` is symmetric in the two objects. -/
theorem hasSimilarRealization_symm {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {S₁ S₂ : Set E} :
    HasSimilarRealization δ S₁ S₂ ↔ HasSimilarRealization δ S₂ S₁ := by
  constructor <;> rintro ⟨p, hp, q, hq, hdist⟩ <;> exact ⟨q, hq, p, hp, isSimilarPair_symm.mp hdist⟩

/-! ### Hyperspheres, Bounded Objects & Pruning Predicate -/

/-- A bounding hypersphere with center `center` ($\mathrm{Cen}$) and nonnegative radius `radius`
($\mathrm{Rad}$), representing the closed ball `Metric.closedBall center radius`
(Section 6.B, `paper.md:195-197`). -/
@[ext]
structure Hypersphere (E : Type*) where
  /-- Center ($\mathrm{Cen}$) of the bounding hypersphere. -/
  center : E
  /-- Nonnegative radius ($\mathrm{Rad}$) of the bounding hypersphere. -/
  radius : ℝ
  /-- Proof that the radius is nonnegative. -/
  radius_nonneg : 0 ≤ radius

namespace Hypersphere

/-- The closed ball enclosed by a `Hypersphere`, using Mathlib's `Metric.closedBall`. -/
def ball {E : Type*} [PseudoMetricSpace E] (H : Hypersphere E) : Set E :=
  Metric.closedBall H.center H.radius

/-- Membership characterization for `Hypersphere.ball`. -/
theorem mem_ball_iff {E : Type*} [PseudoMetricSpace E] {H : Hypersphere E} {x : E} :
    x ∈ H.ball ↔ dist x H.center ≤ H.radius := by
  exact Metric.mem_closedBall

/-- The center of a hypersphere always belongs to its closed ball. -/
theorem center_mem_ball {E : Type*} [PseudoMetricSpace E] (H : Hypersphere E) :
    H.center ∈ H.ball :=
  Metric.mem_closedBall_self H.radius_nonneg

/-- A degenerate hypersphere of radius `0` centered at a point `x`. -/
def point {E : Type*} (x : E) : Hypersphere E :=
  ⟨x, 0, le_rfl⟩

/-- The center of `Hypersphere.point x` is `x`. -/
@[simp]
theorem point_center {E : Type*} (x : E) : (Hypersphere.point x).center = x := by
  rfl

/-- The radius of `Hypersphere.point x` is `0`. -/
@[simp]
theorem point_radius {E : Type*} (x : E) : (Hypersphere.point x).radius = 0 := by
  rfl

/-- Arithmetic centroid of a finite point set `S` in a real vector space (`0` if `S = ∅`). -/
noncomputable def centroid {E : Type*} [AddCommMonoid E] [Module ℝ E] (S : Finset E) : E :=
  (S.card : ℝ)⁻¹ • ∑ x ∈ S, x

/-- Centroid of a singleton `{x}` is `x`. -/
@[simp]
theorem centroid_singleton {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : E) :
    centroid ({x} : Finset E) = x := by
  simp [centroid]

/-- Scaling the centroid of a nonempty finite set `S` by `S.card` recovers `∑ x ∈ S, x`. -/
theorem card_smul_centroid {E : Type*} [AddCommMonoid E] [Module ℝ E] {S : Finset E}
    (hS : S.Nonempty) :
    (S.card : ℝ) • centroid S = ∑ x ∈ S, x := by
  unfold centroid
  have hne : (S.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hS
  rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Centroid of a two-element set `{x, y}` (`x ≠ y`) is the midpoint `(2 : ℝ)⁻¹ • (x + y)`. -/
theorem centroid_pair {E : Type*} [AddCommMonoid E] [Module ℝ E] [DecidableEq E]
    {x y : E} (hne : x ≠ y) :
    centroid ({x, y} : Finset E) = (2 : ℝ)⁻¹ • (x + y) := by
  unfold centroid
  rw [Finset.card_pair hne, Finset.sum_pair hne]
  rfl

/-- Minimum radius of a closed ball centered at `c` enclosing every point of a finite set `S`
(`0` if `S = ∅`). -/
noncomputable def enclosingRadius {E : Type*} [PseudoMetricSpace E] (c : E) (S : Finset E) : ℝ :=
  if h : S.Nonempty then S.sup' h (fun x ↦ dist x c) else 0

/-- `enclosingRadius` is always nonnegative. -/
theorem enclosingRadius_nonneg {E : Type*} [PseudoMetricSpace E] (c : E) (S : Finset E) :
    0 ≤ enclosingRadius c S := by
  unfold enclosingRadius
  split_ifs with h
  · obtain ⟨x, hx⟩ := h
    exact le_trans dist_nonneg (Finset.le_sup' (fun y ↦ dist y c) hx)
  · exact le_rfl

/-- Every point `x ∈ S` lies within distance `enclosingRadius c S` of `c`. -/
theorem dist_le_enclosingRadius {E : Type*} [PseudoMetricSpace E] {c : E} {S : Finset E} {x : E}
    (hx : x ∈ S) : dist x c ≤ enclosingRadius c S := by
  unfold enclosingRadius
  split_ifs with h
  · exact Finset.le_sup' (fun y ↦ dist y c) hx
  · exact absurd ⟨x, hx⟩ h

/-- `enclosingRadius c S` is minimal among nonnegative radii enclosing `S` around `c`. -/
theorem enclosingRadius_le {E : Type*} [PseudoMetricSpace E] {c : E} {S : Finset E} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : ∀ x ∈ S, dist x c ≤ r) : enclosingRadius c S ≤ r := by
  unfold enclosingRadius
  split_ifs with h
  · exact Finset.sup'_le h _ hr
  · exact hr0

/-- Canonical enclosing hypersphere of a finite point set `S` centered at `centroid S`. -/
noncomputable def enclosing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset E) : Hypersphere E :=
  ⟨centroid S, enclosingRadius (centroid S) S, enclosingRadius_nonneg _ _⟩

/-- The center of `Hypersphere.enclosing S` is `centroid S`. -/
@[simp]
theorem enclosing_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Finset E) :
    (enclosing S).center = centroid S := by
  rfl

/-- The radius of `Hypersphere.enclosing S` is `enclosingRadius (centroid S) S`. -/
@[simp]
theorem enclosing_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Finset E) :
    (enclosing S).radius = enclosingRadius (centroid S) S := by
  rfl

/-- Every point of `S` belongs to `(Hypersphere.enclosing S).ball`. -/
theorem mem_enclosing_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Finset E} {x : E} (hx : x ∈ S) : x ∈ (enclosing S).ball :=
  dist_le_enclosingRadius hx

end Hypersphere

/-- The Pruning Lemma predicate (Section 6.B, `paper.md:195`): a pair of bounding hyperspheres
`(H₁, H₂)` is pruned for threshold `δ` iff
`dist H₁.center H₂.center - H₁.radius - H₂.radius > δ`. -/
def shouldPrune {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (H₁ H₂ : Hypersphere E) : Prop :=
  dist H₁.center H₂.center - H₁.radius - H₂.radius > δ

/-- Characterization of `shouldPrune`. -/
theorem shouldPrune_iff {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {H₁ H₂ : Hypersphere E} :
    shouldPrune δ H₁ H₂ ↔ dist H₁.center H₂.center - H₁.radius - H₂.radius > δ := by
  rfl

/-- A bounded time-series data object pairing its set of point realizations with a provably
enclosing bounding hypersphere (Section 6.B, `paper.md:195-197`). -/
@[ext]
structure BoundedObject (E : Type*) [PseudoMetricSpace E] where
  /-- Set of point realizations represented by the data object. -/
  realizations : Set E
  /-- Bounding hypersphere enclosing all realizations of the object. -/
  envelope : Hypersphere E
  /-- Containment guarantee: every realization lies inside `envelope.ball`. -/
  subset_ball : realizations ⊆ envelope.ball

namespace BoundedObject

/-- Deterministic point data object `{x}` enclosed by the zero-radius hypersphere at `x`. -/
def singleton {E : Type*} [PseudoMetricSpace E] (x : E) : BoundedObject E where
  realizations := {x}
  envelope := Hypersphere.point x
  subset_ball := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact (Hypersphere.point x).center_mem_ball

/-- Realizations of `BoundedObject.singleton x` equal `{x}`. -/
@[simp]
theorem singleton_realizations {E : Type*} [PseudoMetricSpace E] (x : E) :
    (singleton x).realizations = {x} := by
  rfl

/-- Envelope of `BoundedObject.singleton x` is `Hypersphere.point x`. -/
@[simp]
theorem singleton_envelope {E : Type*} [PseudoMetricSpace E] (x : E) :
    (singleton x).envelope = Hypersphere.point x := by
  rfl

/-- Finite-sample data object enclosed by its canonical centroid hypersphere. -/
noncomputable def ofFinset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset E) : BoundedObject E where
  realizations := (S : Set E)
  envelope := Hypersphere.enclosing S
  subset_ball := fun _ hx ↦ Hypersphere.mem_enclosing_ball hx

/-- Realizations of `BoundedObject.ofFinset S` equal `(S : Set E)`. -/
@[simp]
theorem ofFinset_realizations {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset E) : (ofFinset S).realizations = (S : Set E) := by
  rfl

/-- Envelope of `BoundedObject.ofFinset S` is `Hypersphere.enclosing S`. -/
@[simp]
theorem ofFinset_envelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset E) : (ofFinset S).envelope = Hypersphere.enclosing S := by
  rfl

/-- Full-ball data object whose realizations equal the entire closed hypersphere `H.ball`. -/
def ofHypersphere {E : Type*} [PseudoMetricSpace E] (H : Hypersphere E) : BoundedObject E where
  realizations := H.ball
  envelope := H
  subset_ball := Set.Subset.rfl

/-- Realizations of `BoundedObject.ofHypersphere H` equal `H.ball`. -/
@[simp]
theorem ofHypersphere_realizations {E : Type*} [PseudoMetricSpace E] (H : Hypersphere E) :
    (ofHypersphere H).realizations = H.ball := by
  rfl

/-- Envelope of `BoundedObject.ofHypersphere H` is `H`. -/
@[simp]
theorem ofHypersphere_envelope {E : Type*} [PseudoMetricSpace E] (H : Hypersphere E) :
    (ofHypersphere H).envelope = H := by
  rfl

end BoundedObject

/-- Input bundle for streaming pruning complexity analysis (`wsize`, initial stream prefixes,
and incoming arrival pairs). -/
@[ext]
structure PruningInput (E : Type*) [PseudoMetricSpace E] where
  /-- Sliding window size `w`. -/
  wsize : ℕ
  /-- Initial prefix of reduced stream `T₁`. -/
  init₁ : List (BoundedObject E)
  /-- Initial prefix of reduced stream `T₂`. -/
  init₂ : List (BoundedObject E)
  /-- Sequence of incoming object pairs `(xNew, yNew)`. -/
  arrivals : List (BoundedObject E × BoundedObject E)

end Papers.arxiv_1312_2669
