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

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1312_2669.MSM
public import Papers.arxiv_1312_2669.Pruning
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DRSP Algorithm Cost Analysis, Asymptotics & Concrete Witnesses (`arXiv:1312.2669`)

Timed formalization of the DRSP framework (Table 1, `paper.md:203-241`) using
`Cslib.Algorithms.Lean.TimeM` and asymptotic complexity proofs using `Cslib.CostIsBigO`,
covering:

- **Phase 1 (MSM Reduction)**:
  - Exact segment-operation count $\sum_{j=1}^l \lfloor |T| / s^j \rfloor \le l \cdot n_1$
    giving $O(l \cdot n_1)$ (`paper.md:10, 164, 379`).
  - Geometric-series sharpening for $s \ge 2$: segment count $\le |T| / (s - 1) \le |T|$ and
    element-level arithmetic cost $\le 3 |T|$, hence $O(|T|)$ independent of $l$.
  - Space complexity bound $O(\mathrm{DRF} \cdot |T|)$ (`paper.md:166, 310, 379`).
- **Phase 2 (Sliding-Window Similarity Matching & Pruning)**:
  - Exact candidate-comparison count $\le 2 \cdot w \cdot d$ giving $O(w \cdot d)$ on original
    streams (`paper.md:297, 348`).
  - Reduced pruning complexity $O(\mathrm{DRF} \cdot w \cdot d)$ with reduced sliding window
    $w_{\mathrm{red}} = \lfloor w / s^l \rfloor$ (`paper.md:10, 299, 348, 380`), and
    $O(\mathrm{DRF}^2 \cdot w \cdot d)$ when both window and stream length are reduced.
- **Concrete Non-Degenerate Witnesses & Source Notes**:
  - Concrete 2D Euclidean witness (`EuclideanSpace ℝ (Fin 2)`) simultaneously inhabiting MSM
    reduction, positive reconstruction variance, sound hypersphere pruning, genuine similarity
    matching, and boundary tightness.
  - Exact arithmetic verification of Tables 2, 3, and 5 plus a compiling witness for the
    Figure 5 ratio note (`paper.md:175`).
-/

public section

namespace Papers.arxiv_1312_2669

open Cslib.Algorithms.Lean

/-! ### Phase 1 Timed Algorithm: Multi-level Segment Mean (`TimeM ℕ`) -/

/-- Timed single-level MSM step charging `1` unit per segment mean produced
(segment-unit cost model, `paper.md:10, 164, 379`). -/
noncomputable def msmStepTimeM {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (segSize : ℕ) (stream : List E) : TimeM ℕ (List E) :=
  let out := msmStep segSize stream
  ⟨out, out.length⟩

/-- Timed recursive $l$-level MSM computation charging `1` unit per segment mean at each stage
(`paper.md:10, 164, 211-223, 379`). -/
noncomputable def msmLevelTimeM {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (segSize : ℕ) : ℕ → List E → TimeM ℕ (List E)
  | 0, stream => pure stream
  | l + 1, stream => do
    let prev ← msmLevelTimeM segSize l stream
    msmStepTimeM segSize prev

/-- Functional correctness of `msmLevelTimeM`: its return value equals `msmLevel`. -/
@[simp]
theorem msmLevelTimeM_ret {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (segSize levels : ℕ) (stream : List E) :
    (msmLevelTimeM segSize levels stream).ret = msmLevel segSize levels stream := by
  induction levels with
  | zero =>
    rw [msmLevel_zero]
    exact TimeM.ret_pure stream
  | succ l ih =>
    rw [msmLevel_succ]
    change (msmLevelTimeM segSize l stream >>= msmStepTimeM segSize).ret = _
    rw [TimeM.ret_bind, ih]
    rfl

/-- Exact segment-unit cost of `msmLevelTimeM`: equals
$\sum_{j=1}^l \lfloor |T| / s^j \rfloor$ (`paper.md:164`). -/
theorem msmLevelTimeM_time_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) (stream : List E) :
    (msmLevelTimeM segSize levels stream).time =
      ∑ j ∈ Finset.Icc 1 levels, stream.length / segSize ^ j := by
  induction levels with
  | zero =>
    change (pure stream : TimeM ℕ (List E)).time = _
    simp [TimeM.time_pure]
  | succ l ih =>
    change (msmLevelTimeM segSize l stream >>= msmStepTimeM segSize).time = _
    rw [TimeM.time_bind, ih, msmLevelTimeM_ret]
    have hstep_time :
        (msmStepTimeM segSize (msmLevel segSize l stream)).time =
          stream.length / segSize ^ (l + 1) := by
      change (msmStep segSize (msmLevel segSize l stream)).length = _
      rw [msmStep_length hs, msmLevel_length hs, Nat.div_div_eq_div_mul, pow_succ]
    rw [hstep_time]
    have hIcc : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : l + 1 ∉ Finset.Icc 1 l := by simp
    rw [hIcc, Finset.sum_insert hnotmem, Nat.add_comm]

/-- Stage-wise upper bound (`paper.md:10, 164, 379`): since the number of segments $n_j$ at
every stage $j \ge 1$ is at most the first-stage segment count $n_1 = |T| / s$, the total
segment count across `levels` stages is at most `levels * (stream.length / segSize)`. -/
theorem msmLevelTimeM_time_le_mul_firstStage {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) (stream : List E) :
    (msmLevelTimeM segSize levels stream).time ≤ levels * (stream.length / segSize) := by
  rw [msmLevelTimeM_time_eq hs]
  calc
    ∑ j ∈ Finset.Icc 1 levels, stream.length / segSize ^ j
        ≤ ∑ _j ∈ Finset.Icc 1 levels, stream.length / segSize := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      exact Nat.div_le_div_left (by simpa using Nat.pow_le_pow_right hs hj1) hs
    _ = levels * (stream.length / segSize) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]

/-- Exact geometric-series invariant for natural-number floor divisions across MSM levels:
for `2 ≤ segSize`, `(segSize - 1) * ∑_{j=1}^l ⌊N / s^j⌋ + ⌊N / s^l⌋ ≤ N`. -/
private lemma geom_div_sum_bound {s : ℕ} (hs : 2 ≤ s) (l N : ℕ) :
    (s - 1) * (∑ j ∈ Finset.Icc 1 l, N / s ^ j) + N / s ^ l ≤ N := by
  induction l with
  | zero =>
    simp
  | succ l ih =>
    have hIcc : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : l + 1 ∉ Finset.Icc 1 l := by simp
    rw [hIcc, Finset.sum_insert hnotmem, Nat.mul_add]
    have hstep : (s - 1) * (N / s ^ (l + 1)) + N / s ^ (l + 1) ≤ N / s ^ l := by
      have h1 : (s - 1) * (N / s ^ (l + 1)) + N / s ^ (l + 1) = s * (N / s ^ (l + 1)) := by
        have : s - 1 + 1 = s := by omega
        calc
          (s - 1) * (N / s ^ (l + 1)) + N / s ^ (l + 1)
              = (s - 1 + 1) * (N / s ^ (l + 1)) := by ring
          _ = s * (N / s ^ (l + 1)) := by rw [this]
      rw [h1, pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_comm]
      exact Nat.div_mul_le_self (N / s ^ l) s
    omega

/-- Geometric-series sharpening of MSM segment cost for `2 ≤ segSize`:
`(segSize - 1) * time ≤ stream.length`, independent of `levels`. -/
theorem msmLevelTimeM_mul_sub_one_le {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 2 ≤ segSize) (levels : ℕ) (stream : List E) :
    (segSize - 1) * (msmLevelTimeM segSize levels stream).time ≤ stream.length := by
  rw [msmLevelTimeM_time_eq (by omega)]
  exact le_trans (Nat.le_add_right _ _) (geom_div_sum_bound hs levels stream.length)

/-- Linear segment-count bound for `2 ≤ segSize`: `(msmLevelTimeM segSize levels stream).time
≤ stream.length` uniformly in `levels`. -/
theorem msmLevelTimeM_time_le_length {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 2 ≤ segSize) (levels : ℕ) (stream : List E) :
    (msmLevelTimeM segSize levels stream).time ≤ stream.length := by
  have h := msmLevelTimeM_mul_sub_one_le hs levels stream
  have h1 : 1 ≤ segSize - 1 := by omega
  exact le_trans (Nat.le_mul_of_pos_left _ h1) h

/-- Timed single-level MSM step charging `segSize + 1` elementary arithmetic operations per
segment (`segSize` additions plus `1` scaling/division). -/
noncomputable def msmStepElemTimeM {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (segSize : ℕ) (stream : List E) : TimeM ℕ (List E) :=
  let out := msmStep segSize stream
  ⟨out, (segSize + 1) * out.length⟩

/-- Timed recursive $l$-level MSM computation in the element-level arithmetic cost model. -/
noncomputable def msmLevelElemTimeM {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (segSize : ℕ) : ℕ → List E → TimeM ℕ (List E)
  | 0, stream => pure stream
  | l + 1, stream => do
    let prev ← msmLevelElemTimeM segSize l stream
    msmStepElemTimeM segSize prev

/-- Functional correctness of `msmLevelElemTimeM`. -/
@[simp]
theorem msmLevelElemTimeM_ret {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (segSize levels : ℕ) (stream : List E) :
    (msmLevelElemTimeM segSize levels stream).ret = msmLevel segSize levels stream := by
  induction levels with
  | zero =>
    rw [msmLevel_zero]
    exact TimeM.ret_pure stream
  | succ l ih =>
    rw [msmLevel_succ]
    change (msmLevelElemTimeM segSize l stream >>= msmStepElemTimeM segSize).ret = _
    rw [TimeM.ret_bind, ih]
    rfl

/-- Element-level arithmetic cost equals `(segSize + 1)` times segment-unit cost. -/
theorem msmLevelElemTimeM_time_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (segSize levels : ℕ) (stream : List E) :
    (msmLevelElemTimeM segSize levels stream).time =
      (segSize + 1) * (msmLevelTimeM segSize levels stream).time := by
  induction levels with
  | zero =>
    change (pure stream : TimeM ℕ (List E)).time =
      (segSize + 1) * (pure stream : TimeM ℕ (List E)).time
    simp [TimeM.time_pure]
  | succ l ih =>
    change (msmLevelElemTimeM segSize l stream >>= msmStepElemTimeM segSize).time =
      (segSize + 1) * (msmLevelTimeM segSize l stream >>= msmStepTimeM segSize).time
    rw [TimeM.time_bind, TimeM.time_bind, ih, msmLevelElemTimeM_ret, msmLevelTimeM_ret]
    change (segSize + 1) * (msmLevelTimeM segSize l stream).time +
        (segSize + 1) * (msmStep segSize (msmLevel segSize l stream)).length =
      (segSize + 1) * ((msmLevelTimeM segSize l stream).time +
        (msmStep segSize (msmLevel segSize l stream)).length)
    ring

/-- Linear element-level arithmetic cost bound for `2 ≤ segSize`:
`(msmLevelElemTimeM segSize levels stream).time ≤ 3 * stream.length`, uniformly in `levels`. -/
theorem msmLevelElemTimeM_time_le_three_mul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 2 ≤ segSize) (levels : ℕ) (stream : List E) :
    (msmLevelElemTimeM segSize levels stream).time ≤ 3 * stream.length := by
  rw [msmLevelElemTimeM_time_eq]
  have hgeom := msmLevelTimeM_mul_sub_one_le hs levels stream
  have hcoef : segSize + 1 ≤ 3 * (segSize - 1) := by omega
  calc
    (segSize + 1) * (msmLevelTimeM segSize levels stream).time
        ≤ 3 * (segSize - 1) * (msmLevelTimeM segSize levels stream).time :=
      Nat.mul_le_mul_right _ hcoef
    _ = 3 * ((segSize - 1) * (msmLevelTimeM segSize levels stream).time) := by ring
    _ ≤ 3 * stream.length := Nat.mul_le_mul_left 3 hgeom

/-- Asymptotic MSM time complexity $O(l \cdot n_1)$ via `Cslib.CostIsBigO`
(`paper.md:10, 164, 379`). -/
theorem msmLevel_costIsBigO_levels_mul_segments {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun p : ℕ × List E ↦ p.1 * (p.2.length / segSize))
      (fun p ↦ (msmLevelTimeM segSize p.1 p.2).time) := by
  refine Cslib.CostIsBigO.of_le_add_mul 0 1 fun p ↦ ?_
  simpa using msmLevelTimeM_time_le_mul_firstStage hs p.1 p.2

/-- Asymptotic linear element-level MSM time complexity $O(|T|)$ for `2 ≤ segSize` via
`Cslib.CostIsBigO` (uniform in the number of levels). -/
theorem msmLevelElem_costIsBigO_linear {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 2 ≤ segSize) :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun p : ℕ × List E ↦ p.2.length)
      (fun p ↦ (msmLevelElemTimeM segSize p.1 p.2).time) := by
  refine Cslib.CostIsBigO.of_le_add_mul 0 3 fun p ↦ ?_
  simpa using msmLevelElemTimeM_time_le_three_mul hs p.1 p.2

/-- Asymptotic MSM space complexity $O(\mathrm{DRF} \cdot |T|)$ via `Cslib.CostIsBigO`
(`paper.md:166, 310, 379`). -/
theorem msmLevel_space_costIsBigO {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ drf segSize levels * (n : ℝ))
      (fun stream : List E ↦ stream.length)
      (fun stream ↦ (msmLevel segSize levels stream).length) := by
  refine ⟨fun n ↦ drf segSize levels * (n : ℝ), ?_, ?_, Asymptotics.isBigO_refl _ _, ?_⟩
  · intro m n hmn
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) (drf_nonneg segSize levels)
  · intro n
    exact mul_nonneg (drf_nonneg segSize levels) (Nat.cast_nonneg n)
  · intro stream
    exact msmLevel_length_le_drf_mul hs levels stream

/-! ### Phase 2 Timed Algorithm: Sliding-Window Pruning (`TimeM ℕ`) -/

/-- Timed single-arrival DRSP Phase 2 pruning step: generates all sliding-window candidate
pairs for `(xNew, yNew)`, ticks `1` unit per Pruning Lemma check, and returns the surviving
unpruned candidates (`paper.md:190-199, 226-241`). -/
noncomputable def pruneArrivalTimeM {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (wsize : ℕ)
    (T₁ T₂ : List (BoundedObject E)) (xNew yNew : BoundedObject E) :
    TimeM ℕ (List (BoundedObject E × BoundedObject E)) :=
  let cands := arrivalCandidates wsize T₁ T₂ xNew yNew
  ⟨pruneCandidates δ cands, cands.length⟩

/-- Functional correctness of `pruneArrivalTimeM`. -/
@[simp]
theorem pruneArrivalTimeM_ret {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (wsize : ℕ)
    (T₁ T₂ : List (BoundedObject E)) (xNew yNew : BoundedObject E) :
    (pruneArrivalTimeM δ wsize T₁ T₂ xNew yNew).ret =
      pruneCandidates δ (arrivalCandidates wsize T₁ T₂ xNew yNew) := by
  rfl

/-- Single-arrival pruning cost is at most `2 * wsize` hypersphere comparisons. -/
theorem pruneArrivalTimeM_time_le {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (wsize : ℕ)
    (T₁ T₂ : List (BoundedObject E)) (xNew yNew : BoundedObject E) :
    (pruneArrivalTimeM δ wsize T₁ T₂ xNew yNew).time ≤ 2 * wsize :=
  arrivalCandidates_length_le wsize T₁ T₂ xNew yNew

/-- Timed streaming DRSP Phase 2 pruning over a sequence of incoming object pairs `arrivals`,
updating both sliding windows at each step and accumulating all surviving unpruned pairs
(`paper.md:88, 190-199, 297, 348`). -/
noncomputable def pruneStreamTimeM {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (wsize : ℕ) :
    List (BoundedObject E) → List (BoundedObject E) →
      List (BoundedObject E × BoundedObject E) →
      TimeM ℕ (List (BoundedObject E × BoundedObject E))
  | _, _, [] => pure []
  | T₁, T₂, (xNew, yNew) :: rest => do
    let step ← pruneArrivalTimeM δ wsize T₁ T₂ xNew yNew
    let tail ← pruneStreamTimeM δ wsize (arrivalWindow wsize T₁ xNew)
      (arrivalWindow wsize T₂ yNew) rest
    pure (step ++ tail)

/-- Exact comparison-count upper bound for streaming pruning (`paper.md:297, 348`):
over `d = arrivals.length` arrivals with sliding window size `w = wsize`, the total number of
Pruning Lemma evaluations is at most `2 * wsize * arrivals.length`. -/
theorem pruneStreamTimeM_time_le {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (wsize : ℕ)
    (T₁ T₂ : List (BoundedObject E)) (arrivals : List (BoundedObject E × BoundedObject E)) :
    (pruneStreamTimeM δ wsize T₁ T₂ arrivals).time ≤ 2 * wsize * arrivals.length := by
  induction arrivals generalizing T₁ T₂ with
  | nil =>
    change (pure [] : TimeM ℕ (List (BoundedObject E × BoundedObject E))).time ≤ 0
    simp [TimeM.time_pure]
  | cons hd tl ih =>
    rcases hd with ⟨xNew, yNew⟩
    unfold pruneStreamTimeM
    simp only [TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons]
    have hstep := pruneArrivalTimeM_time_le δ wsize T₁ T₂ xNew yNew
    have htail := ih (arrivalWindow wsize T₁ xNew) (arrivalWindow wsize T₂ yNew)
    calc
      (pruneArrivalTimeM δ wsize T₁ T₂ xNew yNew).time +
          (pruneStreamTimeM δ wsize (arrivalWindow wsize T₁ xNew)
            (arrivalWindow wsize T₂ yNew) tl).time
          ≤ 2 * wsize + 2 * wsize * tl.length := Nat.add_le_add hstep htail
      _ = 2 * wsize * (tl.length + 1) := by ring

/-- Reduced pruning comparison bound with DRSP reduced sliding window
`w_red = reducedWindowSize segSize levels wsize` over `d = arrivals.length` arrivals
(`paper.md:10, 299, 348, 380`): cost is at most `2 * DRF * wsize * arrivals.length`. -/
theorem drspReducedPruning_time_le_drf_mul {E : Type*} [PseudoMetricSpace E]
    (δ : ℝ) {segSize : ℕ} (hs : 0 < segSize) (levels wsize : ℕ)
    (T₁ T₂ : List (BoundedObject E)) (arrivals : List (BoundedObject E × BoundedObject E)) :
    ((pruneStreamTimeM δ (reducedWindowSize segSize levels wsize) T₁ T₂ arrivals).time : ℝ) ≤
      2 * (drf segSize levels * (wsize : ℝ) * (arrivals.length : ℝ)) := by
  have hnat :
      ((pruneStreamTimeM δ (reducedWindowSize segSize levels wsize) T₁ T₂ arrivals).time : ℝ) ≤
        2 * (reducedWindowSize segSize levels wsize : ℝ) * (arrivals.length : ℝ) := by
    exact_mod_cast pruneStreamTimeM_time_le δ (reducedWindowSize segSize levels wsize) T₁ T₂
      arrivals
  have hw := reducedWindowSize_le_drf_mul hs levels wsize
  have hlen : (0 : ℝ) ≤ (arrivals.length : ℝ) := Nat.cast_nonneg _
  calc
    ((pruneStreamTimeM δ (reducedWindowSize segSize levels wsize) T₁ T₂ arrivals).time : ℝ)
        ≤ 2 * (reducedWindowSize segSize levels wsize : ℝ) * (arrivals.length : ℝ) := hnat
    _ ≤ 2 * (drf segSize levels * (wsize : ℝ)) * (arrivals.length : ℝ) := by
      have h1 : 2 * (reducedWindowSize segSize levels wsize : ℝ) ≤
          2 * (drf segSize levels * (wsize : ℝ)) := by linarith
      exact mul_le_mul_of_nonneg_right h1 hlen
    _ = 2 * (drf segSize levels * (wsize : ℝ) * (arrivals.length : ℝ)) := by ring

/-- Sharper quadratic reduction when both sliding window (`w_red = w / s^l`) and reduced
stream arrivals (`arrivals.length ≤ d / s^l`) are scaled by `DRF` (`paper.md:166, 299, 380`):
cost is at most `2 * DRF^2 * w * d ≤ 2 * DRF * w * d`. -/
theorem drspReducedPruning_fullStream_time_le {E : Type*} [PseudoMetricSpace E]
    (δ : ℝ) {segSize : ℕ} (hs : 0 < segSize) (levels wsize origLen : ℕ)
    (T₁ T₂ : List (BoundedObject E)) (arrivals : List (BoundedObject E × BoundedObject E))
    (hlen : arrivals.length ≤ origLen / segSize ^ levels) :
    ((pruneStreamTimeM δ (reducedWindowSize segSize levels wsize) T₁ T₂ arrivals).time : ℝ) ≤
      2 * (drf segSize levels ^ 2 * (wsize : ℝ) * (origLen : ℝ)) ∧
    2 * (drf segSize levels ^ 2 * (wsize : ℝ) * (origLen : ℝ)) ≤
      2 * (drf segSize levels * (wsize : ℝ) * (origLen : ℝ)) := by
  have hdrf0 : 0 ≤ drf segSize levels := drf_nonneg segSize levels
  have hdrf1 : drf segSize levels ≤ 1 := drf_le_one hs levels
  have hstep := drspReducedPruning_time_le_drf_mul δ hs levels wsize T₁ T₂ arrivals
  have harr : (arrivals.length : ℝ) ≤ drf segSize levels * (origLen : ℝ) := by
    have h1 : (arrivals.length : ℝ) ≤ ((origLen / segSize ^ levels : ℕ) : ℝ) := by
      exact_mod_cast hlen
    have h2 : ((origLen / segSize ^ levels : ℕ) : ℝ) ≤ drf segSize levels * (origLen : ℝ) := by
      rw [← reducedWindowSize_eq_div]
      exact reducedWindowSize_le_drf_mul hs levels origLen
    exact le_trans h1 h2
  constructor
  · calc
      ((pruneStreamTimeM δ (reducedWindowSize segSize levels wsize) T₁ T₂ arrivals).time : ℝ)
          ≤ 2 * (drf segSize levels * (wsize : ℝ) * (arrivals.length : ℝ)) := hstep
      _ ≤ 2 * (drf segSize levels * (wsize : ℝ) * (drf segSize levels * (origLen : ℝ))) := by
        have hcoef : 0 ≤ 2 * (drf segSize levels * (wsize : ℝ)) := by positivity
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left harr hcoef
      _ = 2 * (drf segSize levels ^ 2 * (wsize : ℝ) * (origLen : ℝ)) := by ring
  · have hsq : drf segSize levels ^ 2 ≤ drf segSize levels := by nlinarith
    have hcoef : 0 ≤ (wsize : ℝ) * (origLen : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsq hcoef]

/-- Asymptotic pruning complexity $O(w \cdot d)$ on original streams via `Cslib.CostIsBigO`
(`paper.md:297, 348`). -/
theorem pruneStream_costIsBigO_original {E : Type*} [PseudoMetricSpace E] (δ : ℝ) :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun inp : PruningInput E ↦ inp.wsize * inp.arrivals.length)
      (fun inp ↦ (pruneStreamTimeM δ inp.wsize inp.init₁ inp.init₂ inp.arrivals).time) := by
  refine Cslib.CostIsBigO.of_le_add_mul 0 2 fun inp ↦ ?_
  simpa [mul_assoc] using pruneStreamTimeM_time_le δ inp.wsize inp.init₁ inp.init₂ inp.arrivals

/-- Asymptotic DRSP reduced pruning complexity $O(\mathrm{DRF} \cdot w \cdot d)$ via
`Cslib.CostIsBigO` (`paper.md:10, 380`). -/
theorem drspReducedPruning_costIsBigO {E : Type*} [PseudoMetricSpace E]
    (δ : ℝ) {segSize : ℕ} (hs : 0 < segSize) (levels : ℕ) :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ drf segSize levels * (n : ℝ))
      (fun inp : PruningInput E ↦ inp.wsize * inp.arrivals.length)
      (fun inp ↦
        (pruneStreamTimeM δ (reducedWindowSize segSize levels inp.wsize)
          inp.init₁ inp.init₂ inp.arrivals).time) := by
  refine ⟨fun n ↦ 2 * (drf segSize levels * (n : ℝ)), ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    have hle : drf segSize levels * (m : ℝ) ≤ drf segSize levels * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) (drf_nonneg segSize levels)
    linarith
  · intro n
    change (0 : ℝ) ≤ 2 * (drf segSize levels * (n : ℝ))
    have h0 : 0 ≤ drf segSize levels * (n : ℝ) :=
      mul_nonneg (drf_nonneg segSize levels) (Nat.cast_nonneg n)
    linarith
  · exact (Asymptotics.isBigO_refl (fun n : ℕ ↦ drf segSize levels * (n : ℝ))
      Filter.atTop).const_mul_left 2
  · intro inp
    have h := drspReducedPruning_time_le_drf_mul δ hs levels inp.wsize inp.init₁ inp.init₂
      inp.arrivals
    simpa [Nat.cast_mul, mul_assoc] using h

/-! ### End-to-End DRSP Framework Theorem -/

/-- End-to-end mathematical guarantee for the DRSP framework (Table 1, Sections 4 & 6):
combining Phase 1 (MSM reduction on `EuclideanSpace ℝ (Fin d)`) and Phase 2 (sliding-window
hypersphere pruning on `BoundedObject (EuclideanSpace ℝ (Fin d))`). -/
theorem drsp_end_to_end {d segSize levels wsize : ℕ} (hs : 0 < segSize)
    (T₁ T₂ : List (EuclideanSpace ℝ (Fin d))) (hlen : T₁.length = T₂.length)
    (δ : ℝ) (win₁ win₂ : List (BoundedObject (EuclideanSpace ℝ (Fin d))))
    (xNew yNew : BoundedObject (EuclideanSpace ℝ (Fin d))) :
    (msmLevelTimeM segSize levels T₁).ret.length = T₁.length / segSize ^ levels ∧
    (msmLevelTimeM segSize levels T₁).time ≤ levels * (T₁.length / segSize) ∧
    Real.sqrt ((segSize ^ levels : ℕ) : ℝ) *
        streamL2Dist (msmLevel segSize levels T₁) (msmLevel segSize levels T₂) ≤
      streamL2Dist T₁ T₂ ∧
    refineSimilar δ
        (pruneArrivalTimeM δ (reducedWindowSize segSize levels wsize) win₁ win₂ xNew yNew).ret =
      refineSimilar δ
        (arrivalCandidates (reducedWindowSize segSize levels wsize) win₁ win₂ xNew yNew) ∧
    ((pruneArrivalTimeM δ (reducedWindowSize segSize levels wsize) win₁ win₂ xNew yNew).time : ℝ) ≤
      2 * (drf segSize levels * (wsize : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [msmLevelTimeM_ret, msmLevel_length hs]
  · exact msmLevelTimeM_time_le_mul_firstStage hs levels T₁
  · exact msmLevel_euclidean_l2_lower_bound hs levels hlen
  · rw [pruneArrivalTimeM_ret]
    exact drspPhase2_exact_join δ _
  · have h1 :
        ((pruneArrivalTimeM δ (reducedWindowSize segSize levels wsize) win₁ win₂ xNew yNew).time :
            ℝ) ≤
          2 * (reducedWindowSize segSize levels wsize : ℝ) := by
      exact_mod_cast pruneArrivalTimeM_time_le δ (reducedWindowSize segSize levels wsize) win₁ win₂
        xNew yNew
    have h2 := reducedWindowSize_le_drf_mul hs levels wsize
    linarith

/-! ### Unconditional Non-Degenerate Intended-Domain Witnesses & Source Notes -/

/-- Helper constructing a 2D point in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma dist_pt2_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [pt2, Fin.sum_univ_two, Real.dist_eq]

private lemma dist_pt2_eq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_pt2_sq]

/-- Unconditional non-degenerate intended-domain witness in `EuclideanSpace ℝ (Fin 2)`:
exhibits a non-constant 8-point 2D stream with `segSize = 2`, `levels = 2` (exact reduction
`8 → 2`, mean preservation, strictly positive reconstruction error), together with
non-singleton finite data objects of strictly positive radius witnessing (1) sound hypersphere
pruning, (2) genuine unpruned similarity matching, and (3) exact boundary sharpness at `δ = 1`. -/
theorem drsp_nonvacuity_witness :
    ∃ (stream : List (EuclideanSpace ℝ (Fin 2)))
      (S₁ S₂ S₃ : Finset (EuclideanSpace ℝ (Fin 2)))
      (H₁ H₂ : Hypersphere (EuclideanSpace ℝ (Fin 2))),
      stream.length = 8 ∧
      (msmLevel 2 2 stream).length = 2 ∧
      streamMean (msmLevel 2 2 stream) = streamMean stream ∧
      0 < msmReconErrorSq 2 2 stream ∧
      0 < (Hypersphere.enclosing S₁).radius ∧
      0 < (Hypersphere.enclosing S₂).radius ∧
      shouldPrune 1 (Hypersphere.enclosing S₁) (Hypersphere.enclosing S₂) ∧
      ¬ HasSimilarRealization 1 (S₁ : Set (EuclideanSpace ℝ (Fin 2)))
          (S₂ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ shouldPrune 1 (Hypersphere.enclosing S₁) (Hypersphere.enclosing S₃) ∧
      HasSimilarRealization 1 (S₁ : Set (EuclideanSpace ℝ (Fin 2)))
          (S₃ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist H₁.center H₂.center - H₁.radius - H₂.radius = 1 ∧
      ∃ p ∈ H₁.ball, ∃ q ∈ H₂.ball, dist p q = 1 := by
  let stream : List (EuclideanSpace ℝ (Fin 2)) :=
    [pt2 0 0, pt2 2 0, pt2 0 0, pt2 2 0, pt2 4 0, pt2 6 0, pt2 4 0, pt2 6 0]
  let S₁ : Finset (EuclideanSpace ℝ (Fin 2)) := {pt2 0 0, pt2 2 0}
  let S₂ : Finset (EuclideanSpace ℝ (Fin 2)) := {pt2 10 0, pt2 12 0}
  let S₃ : Finset (EuclideanSpace ℝ (Fin 2)) := {pt2 2 0, pt2 4 0}
  let H₁ : Hypersphere (EuclideanSpace ℝ (Fin 2)) := ⟨pt2 0 0, 1, by norm_num⟩
  let H₂ : Hypersphere (EuclideanSpace ℝ (Fin 2)) := ⟨pt2 3 0, 1, by norm_num⟩
  have hne1 : pt2 0 0 ≠ pt2 2 0 := by
    intro h
    have h0 : (pt2 0 0) 0 = (pt2 2 0) 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [pt2] at h0
  have hne2 : pt2 10 0 ≠ pt2 12 0 := by
    intro h
    have h0 : (pt2 10 0) 0 = (pt2 12 0) 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [pt2] at h0
  have hc₁ : Hypersphere.centroid S₁ = pt2 1 0 := by
    rw [show S₁ = {pt2 0 0, pt2 2 0} from rfl, Hypersphere.centroid_pair hne1]
    ext i
    fin_cases i <;> simp [pt2]
  have hc₂ : Hypersphere.centroid S₂ = pt2 11 0 := by
    rw [show S₂ = {pt2 10 0, pt2 12 0} from rfl, Hypersphere.centroid_pair hne2]
    ext i
    fin_cases i
    · simp only [pt2, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      norm_num
    · simp [pt2]
  have hr₁_ge : 1 ≤ (Hypersphere.enclosing S₁).radius := by
    have hmem : pt2 0 0 ∈ S₁ := by simp [S₁]
    have hle := Hypersphere.dist_le_enclosingRadius (c := Hypersphere.centroid S₁) hmem
    rw [Hypersphere.enclosing_radius, hc₁]
    rw [hc₁, dist_pt2_eq] at hle
    norm_num at hle
    exact hle
  have hr₁_le : (Hypersphere.enclosing S₁).radius ≤ 1 := by
    rw [Hypersphere.enclosing_radius, hc₁]
    refine Hypersphere.enclosingRadius_le (by norm_num) fun x hx ↦ ?_
    simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rw [dist_pt2_eq] <;> norm_num
  have hr₁ : (Hypersphere.enclosing S₁).radius = 1 := le_antisymm hr₁_le hr₁_ge
  have hr₂_ge : 1 ≤ (Hypersphere.enclosing S₂).radius := by
    have hmem : pt2 10 0 ∈ S₂ := by simp [S₂]
    have hle := Hypersphere.dist_le_enclosingRadius (c := Hypersphere.centroid S₂) hmem
    rw [Hypersphere.enclosing_radius, hc₂]
    rw [hc₂, dist_pt2_eq] at hle
    norm_num at hle
    exact hle
  have hr₂_le : (Hypersphere.enclosing S₂).radius ≤ 1 := by
    rw [Hypersphere.enclosing_radius, hc₂]
    refine Hypersphere.enclosingRadius_le (by norm_num) fun x hx ↦ ?_
    simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rw [dist_pt2_eq] <;> norm_num
  have hr₂ : (Hypersphere.enclosing S₂).radius = 1 := le_antisymm hr₂_le hr₂_ge
  have hprune12 : shouldPrune 1 (Hypersphere.enclosing S₁) (Hypersphere.enclosing S₂) := by
    rw [shouldPrune_iff, Hypersphere.enclosing_center, Hypersphere.enclosing_center,
      hc₁, hc₂, hr₁, hr₂, dist_pt2_eq]
    have hsqrt : Real.sqrt ((1 - 11 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2) = 10 := by
      rw [show ((1 - 11 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2) = 10 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  have hsim13 :
      HasSimilarRealization 1 (S₁ : Set (EuclideanSpace ℝ (Fin 2)))
        (S₃ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hasSimilarRealization_iff]
    refine ⟨pt2 2 0, by simp [S₁], pt2 2 0, by simp [S₃], ?_⟩
    simp
  have hnotprune13 : ¬ shouldPrune 1 (Hypersphere.enclosing S₁) (Hypersphere.enclosing S₃) := by
    intro hp
    exact pruning_lemma_objects (fun _ hx ↦ Hypersphere.mem_enclosing_ball hx)
      (fun _ hx ↦ Hypersphere.mem_enclosing_ball hx) hp hsim13
  have hbd : dist H₁.center H₂.center - H₁.radius - H₂.radius = 1 := by
    change dist (pt2 0 0) (pt2 3 0) - 1 - 1 = 1
    rw [dist_pt2_eq]
    have hsqrt : Real.sqrt ((0 - 3 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2) = 3 := by
      rw [show ((0 - 3 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  have hrecon_pos : 0 < msmReconErrorSq 2 2 stream := by
    have hnonneg : 0 ≤ msmReconErrorSq 2 2 stream := msmReconErrorSq_nonneg 2 2 stream
    refine lt_of_le_of_ne hnonneg ?_
    intro heq
    have hzero := (msmLevel_reconErrorSq_zero_iff (segSize := 2) (levels := 2) (by norm_num)
      (stream := stream) (by decide)).mp heq.symm
    have h0 := hzero 0 (by decide)
    have h1 := hzero 1 (by decide)
    have hidx : 0 / 2 ^ 2 = 1 / 2 ^ 2 := by decide
    have hstream_eq : stream[0]'(by decide) = stream[1]'(by decide) := by
      rw [h0, h1]
      simp only [hidx]
    exact hne1 hstream_eq
  refine ⟨stream, S₁, S₂, S₃, H₁, H₂, rfl, ?_, ?_, hrecon_pos, ?_, ?_, hprune12, ?_,
    hnotprune13, hsim13, hbd, pruning_boundary_sharp (by norm_num) hbd⟩
  · rw [msmLevel_length (by norm_num)]
    norm_num [stream]
  · exact msmLevel_mean_eq (by norm_num) (by decide)
  · linarith
  · linarith
  · exact pruning_lemma_objects (fun _ hx ↦ Hypersphere.mem_enclosing_ball hx)
      (fun _ hx ↦ Hypersphere.mem_enclosing_ball hx) hprune12

/-- Exact verification of the Dimension Reduction Factors and reduced dataset/window sizes
reported in Tables 2, 3, and 5 and Section 7 (`paper.md:259-262, 280-284, 299, 310, 335-342`). -/
theorem paper_tables_reduction_sizes :
    drf 2 3 = 1 / 8 ∧
    drf 3 3 = 1 / 27 ∧
    4400 / 2 ^ 3 = 550 ∧
    4400 / 3 ^ 3 = 162 ∧
    reducedWindowSize 2 3 800 = 100 ∧
    4000 / 2 ^ 3 = 500 ∧
    4000 / 3 ^ 3 = 148 ∧
    9000 / 2 ^ 3 = 1125 ∧
    9000 / 3 ^ 3 = 333 ∧
    6000 / 2 ^ 3 = 750 ∧
    6000 / 3 ^ 3 = 222 := by
  refine ⟨?_, ?_, by decide, by decide, ?_, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
  · rw [drf_eq_inv_natCast_pow]; norm_num
  · rw [drf_eq_inv_natCast_pow]; norm_num
  · rw [reducedWindowSize_eq_div]; decide

/-- Formalization-note witness for the Figure 5 prose example (`paper.md:175`):
the printed parameters `seg_size = 4` and `levels = 2` yield `DRF = 1/16` (`1440 / 4^2 = 90`),
not `1/4` (`360` points), whereas `seg_size = 2, levels = 2` (or `seg_size = 4, levels = 1`)
yields `DRF = 1/4` and `1440 / 4 = 360`. -/
theorem fig5_reduction_ratio_discrepancy :
    drf 4 2 = 1 / 16 ∧
    drf 4 2 ≠ 1 / 4 ∧
    1440 / 4 ^ 2 = 90 ∧
    1440 / 4 ^ 2 ≠ 360 ∧
    drf 2 2 = 1 / 4 ∧
    1440 / 2 ^ 2 = 360 ∧
    drf 4 1 = 1 / 4 ∧
    1440 / 4 ^ 1 = 360 := by
  refine ⟨?_, ?_, by decide, by decide, ?_, by decide, ?_, by decide⟩
  · rw [drf_eq_inv_natCast_pow]; norm_num
  · rw [drf_eq_inv_natCast_pow]; norm_num
  · rw [drf_eq_inv_natCast_pow]; norm_num
  · rw [drf_eq_inv_natCast_pow]; norm_num

end Papers.arxiv_1312_2669
