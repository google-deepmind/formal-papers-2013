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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1312_2669.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pruning Lemma and DRSP Phase 2 Soundness (`arXiv:1312.2669`, Sections 4 & 6.B)

Formalization of the Pruning Lemma (`paper.md:193-197`), its sharpness in real normed and
Euclidean spaces, and the exactness (zero false dismissals and zero false positives) of DRSP
Phase 2 sliding-window similarity matching and hypersphere pruning (`paper.md:88-91, 190-198,
226-241`).

## Main definitions

- `arrivalWindow`: Updated sliding window of size `wsize` upon arrival of a new data object at
  timestamp `t + 1` (`paper.md:88, 190, 197`).
- `arrivalCandidates`: Symmetric sliding-window candidate pairs `(x_{t+1}, y_k)` and
  `(x_k, y_{t+1})` for `t - wsize + 2 ≤ k ≤ t + 1` (`paper.md:190-198`).
- `pruneCandidates`: Hypersphere filter eliminating pairs that satisfy `shouldPrune`.
- `refineSimilar`: Exact similarity-join filter retaining pairs satisfying
  `HasSimilarRealization`.

## Main results

- `pruning_dist_lower_bound`: Triangle-inequality lower bound
  `dist c₁ c₂ - r₁ - r₂ ≤ dist p q` for `p ∈ H₁.ball`, `q ∈ H₂.ball`.
- `pruning_lemma`, `pruning_lemma_objects`, `pruning_lemma_boundedObject`,
  `pruning_lemma_euclidean_finset`: Soundness (zero false dismissals) of the Pruning Lemma
  (`paper.md:195`).
- `shouldPrune_iff_forall_ball_gt`, `pruning_boundary_sharp`: Exactness and strict-inequality
  sharpness of the Pruning Lemma in every real normed space (including `EuclideanSpace ℝ (Fin d)`).
- `drspPhase2_no_false_dismissals`, `drspPhase2_exact_join`: Exact filter-and-refine soundness
  of DRSP Phase 2 sliding-window pruning.
-/

public section

namespace Papers.arxiv_1312_2669

/-! ### Basic Properties of the Pruning Condition -/

/-- The Pruning Lemma criterion is symmetric in the two hyperspheres. -/
theorem shouldPrune_symm {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {H₁ H₂ : Hypersphere E} :
    shouldPrune δ H₁ H₂ ↔ shouldPrune δ H₂ H₁ := by
  simp only [shouldPrune_iff, dist_comm H₁.center H₂.center]
  constructor <;> intro h <;> linarith

/-- Decreasing the similarity threshold `δ` can only prune more pairs. -/
theorem shouldPrune_antitone_delta {E : Type*} [PseudoMetricSpace E] {δ₁ δ₂ : ℝ}
    {H₁ H₂ : Hypersphere E} (hδ : δ₁ ≤ δ₂) (h : shouldPrune δ₂ H₁ H₂) :
    shouldPrune δ₁ H₁ H₂ := by
  rw [shouldPrune_iff] at h ⊢
  linarith

/-- Tightening bounding radii while keeping centers fixed preserves pruning. -/
theorem shouldPrune_antitone_radius {E : Type*} [PseudoMetricSpace E] {δ : ℝ}
    {H₁ H₁' H₂ H₂' : Hypersphere E}
    (hc₁ : H₁.center = H₁'.center) (hc₂ : H₂.center = H₂'.center)
    (hr₁ : H₁'.radius ≤ H₁.radius) (hr₂ : H₂'.radius ≤ H₂.radius)
    (h : shouldPrune δ H₁ H₂) :
    shouldPrune δ H₁' H₂' := by
  rw [shouldPrune_iff] at h ⊢
  rw [← hc₁, ← hc₂]
  linarith

/-! ### The Pruning Lemma (Section 6.B, `paper.md:193-197`) -/

/-- Fundamental triangle-inequality distance lower bound for two bounding hyperspheres:
every pair of points `p ∈ H₁.ball` and `q ∈ H₂.ball` satisfies
`dist H₁.center H₂.center - H₁.radius - H₂.radius ≤ dist p q`. -/
theorem pruning_dist_lower_bound {E : Type*} [PseudoMetricSpace E]
    {H₁ H₂ : Hypersphere E} {p q : E} (hp : p ∈ H₁.ball) (hq : q ∈ H₂.ball) :
    dist H₁.center H₂.center - H₁.radius - H₂.radius ≤ dist p q := by
  have hp' : dist p H₁.center ≤ H₁.radius := Hypersphere.mem_ball_iff.mp hp
  have hq' : dist q H₂.center ≤ H₂.radius := Hypersphere.mem_ball_iff.mp hq
  have htri1 : dist H₁.center H₂.center ≤ dist H₁.center p + dist p H₂.center :=
    dist_triangle H₁.center p H₂.center
  have htri2 : dist p H₂.center ≤ dist p q + dist q H₂.center :=
    dist_triangle p q H₂.center
  rw [dist_comm H₁.center p] at htri1
  linarith

/-- **Pruning Lemma** (Section 6.B, `paper.md:195`): if
`dist H₁.center H₂.center - H₁.radius - H₂.radius > δ`, then every pair of points
`p ∈ H₁.ball`, `q ∈ H₂.ball` satisfies `dist p q > δ`. -/
theorem pruning_lemma {E : Type*} [PseudoMetricSpace E]
    {δ : ℝ} {H₁ H₂ : Hypersphere E} (hprune : shouldPrune δ H₁ H₂) :
    ∀ p ∈ H₁.ball, ∀ q ∈ H₂.ball, dist p q > δ := by
  intro p hp q hq
  rw [shouldPrune_iff] at hprune
  have hlb := pruning_dist_lower_bound hp hq
  linarith

/-- Contrapositive of the Pruning Lemma: pruned hypersphere pairs contain no `δ`-similar pair. -/
theorem pruning_lemma_not_similar {E : Type*} [PseudoMetricSpace E]
    {δ : ℝ} {H₁ H₂ : Hypersphere E} (hprune : shouldPrune δ H₁ H₂)
    {p q : E} (hp : p ∈ H₁.ball) (hq : q ∈ H₂.ball) :
    ¬ IsSimilarPair δ p q := by
  rw [isSimilarPair_iff]
  exact not_le.mpr (pruning_lemma hprune p hp q hq)

/-- Object-level Pruning Lemma (`paper.md:195`): if two data objects `S₁, S₂` are enclosed in
hyperspheres `H₁, H₂` satisfying `shouldPrune δ H₁ H₂`, then `(S₁, S₂)` admits no `δ`-similar
realization (zero false dismissals). -/
theorem pruning_lemma_objects {E : Type*} [PseudoMetricSpace E]
    {δ : ℝ} {H₁ H₂ : Hypersphere E} {S₁ S₂ : Set E}
    (hS₁ : S₁ ⊆ H₁.ball) (hS₂ : S₂ ⊆ H₂.ball) (hprune : shouldPrune δ H₁ H₂) :
    ¬ HasSimilarRealization δ S₁ S₂ := by
  rw [hasSimilarRealization_iff]
  rintro ⟨p, hp, q, hq, hdist⟩
  exact (not_le.mpr (pruning_lemma hprune p (hS₁ hp) q (hS₂ hq))) hdist

/-- Pruning Lemma for `BoundedObject` carriers (`paper.md:195-197`). -/
theorem pruning_lemma_boundedObject {E : Type*} [PseudoMetricSpace E]
    {δ : ℝ} {A B : BoundedObject E} (hprune : shouldPrune δ A.envelope B.envelope) :
    ¬ HasSimilarRealization δ A.realizations B.realizations :=
  pruning_lemma_objects A.subset_ball B.subset_ball hprune

/-- Euclidean-space specialization of the Pruning Lemma for finite uncertain/aggregate data
objects enclosed by their canonical centroid hyperspheres (`paper.md:188, 195`). -/
theorem pruning_lemma_euclidean_finset {d : ℕ} {δ : ℝ}
    {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (hprune : shouldPrune δ (Hypersphere.enclosing S₁) (Hypersphere.enclosing S₂)) :
    ∀ p ∈ S₁, ∀ q ∈ S₂, dist p q > δ := by
  intro p hp q hq
  exact pruning_lemma hprune p (Hypersphere.mem_enclosing_ball hp)
    q (Hypersphere.mem_enclosing_ball hq)

/-! ### Sharpness and Boundary Optimality in Real Normed / Euclidean Spaces -/

/-- Exactness / converse of the Pruning Lemma in any real normed space (including
`EuclideanSpace ℝ (Fin d)`): whenever `0 ≤ δ` and `¬ shouldPrune δ H₁ H₂`, there exist points
`p ∈ H₁.ball` and `q ∈ H₂.ball` with `dist p q ≤ δ`. -/
theorem exists_mem_ball_dist_le_of_not_shouldPrune {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {δ : ℝ} (hδ : 0 ≤ δ) {H₁ H₂ : Hypersphere E}
    (hnot : ¬ shouldPrune δ H₁ H₂) :
    ∃ p ∈ H₁.ball, ∃ q ∈ H₂.ball, dist p q ≤ δ := by
  rw [shouldPrune_iff, not_lt] at hnot
  set c₁ := H₁.center
  set c₂ := H₂.center
  set r₁ := H₁.radius
  set r₂ := H₂.radius
  have hr₁ : 0 ≤ r₁ := H₁.radius_nonneg
  have hr₂ : 0 ≤ r₂ := H₂.radius_nonneg
  set D := dist c₁ c₂
  by_cases hD0 : D = 0
  · refine ⟨c₁, H₁.center_mem_ball, c₂, H₂.center_mem_ball, ?_⟩
    rw [show dist c₁ c₂ = D from rfl, hD0]
    exact hδ
  · have hDpos : 0 < D := lt_of_le_of_ne dist_nonneg (Ne.symm hD0)
    have hnorm : ‖c₂ - c₁‖ = D := by
      rw [← dist_eq_norm, dist_comm]
    set u : E := D⁻¹ • (c₂ - c₁)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hDpos)), hnorm,
        inv_mul_cancel₀ (ne_of_gt hDpos)]
    by_cases hoverlap : D ≤ r₁ + r₂
    · set t := min r₁ D
      have ht0 : 0 ≤ t := le_min hr₁ (le_of_lt hDpos)
      have htr₁ : t ≤ r₁ := min_le_left _ _
      have htD : t ≤ D := min_le_right _ _
      have hDt : D - t ≤ r₂ := by
        rcases le_total r₁ D with hle | hle
        · have ht : t = r₁ := min_eq_left hle
          linarith
        · have ht : t = D := min_eq_right hle
          linarith
      set x : E := c₁ + t • u
      have hx₁ : x ∈ H₁.ball := by
        rw [Hypersphere.mem_ball_iff, dist_eq_norm]
        have hsub : x - c₁ = t • u := by simp [x]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, hu_norm, mul_one]
        exact htr₁
      have hx₂ : x ∈ H₂.ball := by
        rw [Hypersphere.mem_ball_iff, dist_eq_norm]
        have hsub : x - c₂ = -(D - t) • u := by
          have hDu : D • u = c₂ - c₁ := by
            simp only [u, smul_smul, mul_inv_cancel₀ (ne_of_gt hDpos), one_smul]
          calc
            x - c₂ = c₁ + t • u - c₂ := rfl
            _ = t • u - (c₂ - c₁) := by abel
            _ = t • u - D • u := by rw [hDu]
            _ = (t - D) • u := by rw [sub_smul]
            _ = -(D - t) • u := by rw [neg_sub]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sub_nonneg.mpr htD),
          hu_norm, mul_one]
        exact hDt
      refine ⟨x, hx₁, x, hx₂, ?_⟩
      simpa [dist_self] using hδ
    · push Not at hoverlap
      set p : E := c₁ + r₁ • u
      set q : E := c₂ - r₂ • u
      have hp : p ∈ H₁.ball := by
        rw [Hypersphere.mem_ball_iff, dist_eq_norm]
        have hsub : p - c₁ = r₁ • u := by simp [p]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr₁, hu_norm, mul_one]
      have hq : q ∈ H₂.ball := by
        rw [Hypersphere.mem_ball_iff, dist_eq_norm]
        have hsub : q - c₂ = -(r₂ • u) := by simp [q]
        rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr₂, hu_norm, mul_one]
      have hpq : dist p q = D - r₁ - r₂ := by
        rw [dist_eq_norm]
        have hDu : D • u = c₂ - c₁ := by
          simp only [u, smul_smul, mul_inv_cancel₀ (ne_of_gt hDpos), one_smul]
        have hsub : p - q = -(D - r₁ - r₂) • u := by
          calc
            p - q = (c₁ + r₁ • u) - (c₂ - r₂ • u) := rfl
            _ = (r₁ + r₂) • u - (c₂ - c₁) := by rw [add_smul]; abel
            _ = (r₁ + r₂) • u - D • u := by rw [hDu]
            _ = (r₁ + r₂ - D) • u := by rw [sub_smul]
            _ = -(D - r₁ - r₂) • u := by congr 1; ring
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by linarith), hu_norm, mul_one]
      refine ⟨p, hp, q, hq, ?_⟩
      rw [hpq]
      exact hnot

/-- **Necessary and sufficient characterization of the Pruning Lemma** in any real normed space
(including `EuclideanSpace ℝ (Fin d)`): for `0 ≤ δ`, the pruning condition holds if and only
if every pair of points in the two closed hyperspheres has distance strictly exceeding `δ`. -/
theorem shouldPrune_iff_forall_ball_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 ≤ δ) {H₁ H₂ : Hypersphere E} :
    shouldPrune δ H₁ H₂ ↔ ∀ p ∈ H₁.ball, ∀ q ∈ H₂.ball, dist p q > δ := by
  constructor
  · exact pruning_lemma
  · intro hall
    by_contra hnot
    obtain ⟨p, hp, q, hq, hle⟩ := exists_mem_ball_dist_le_of_not_shouldPrune hδ hnot
    exact (not_le.mpr (hall p hp q hq)) hle

/-- Equivalent `HasSimilarRealization` formulation of the sharpness of the Pruning Lemma. -/
theorem shouldPrune_iff_not_hasSimilarRealization {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {δ : ℝ} (hδ : 0 ≤ δ) {H₁ H₂ : Hypersphere E} :
    shouldPrune δ H₁ H₂ ↔ ¬ HasSimilarRealization δ H₁.ball H₂.ball := by
  rw [shouldPrune_iff_forall_ball_gt hδ, hasSimilarRealization_iff]
  push Not
  rfl

/-- **Boundary optimality of the strict inequality `> δ` in the Pruning Lemma**:
when `0 ≤ δ` and `dist H₁.center H₂.center - H₁.radius - H₂.radius = δ`, there exist points
`p ∈ H₁.ball` and `q ∈ H₂.ball` achieving exact distance `dist p q = δ`, so `>` cannot be
relaxed to `≥`. -/
theorem pruning_boundary_sharp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 ≤ δ) {H₁ H₂ : Hypersphere E}
    (heq : dist H₁.center H₂.center - H₁.radius - H₂.radius = δ) :
    ∃ p ∈ H₁.ball, ∃ q ∈ H₂.ball, dist p q = δ := by
  have hnot : ¬ shouldPrune δ H₁ H₂ := by
    rw [shouldPrune_iff]
    linarith
  obtain ⟨p, hp, q, hq, hle⟩ := exists_mem_ball_dist_le_of_not_shouldPrune hδ hnot
  have hge : δ ≤ dist p q := by
    rw [← heq]
    exact pruning_dist_lower_bound hp hq
  exact ⟨p, hp, q, hq, le_antisymm hle hge⟩

/-! ### DRSP Phase 2: Sliding-Window Candidate Matching and Pruning -/

/-- Updated sliding window at timestamp `t + 1` upon arrival of `xNew`, covering indices
`t - wsize + 2 ≤ k ≤ t + 1` (`paper.md:88, 190, 197`). -/
def arrivalWindow {α : Type*} (wsize : ℕ) (stream : List α) (xNew : α) : List α :=
  slidingWindow wsize (stream ++ [xNew])

/-- Length of `arrivalWindow` is at most `wsize`. -/
theorem arrivalWindow_length_le {α : Type*} (wsize : ℕ) (stream : List α) (xNew : α) :
    (arrivalWindow wsize stream xNew).length ≤ wsize :=
  slidingWindow_length_le wsize (stream ++ [xNew])

/-- When `0 < wsize`, the newly arrived element `xNew` always belongs to `arrivalWindow`. -/
theorem mem_arrivalWindow_self {α : Type*} {wsize : ℕ} (hw : 0 < wsize)
    (stream : List α) (xNew : α) :
    xNew ∈ arrivalWindow wsize stream xNew := by
  unfold arrivalWindow
  by_cases hle : wsize ≤ stream.length
  · rw [slidingWindow_append_singleton hw hle xNew]
    simp
  · rw [slidingWindow_eq_self_of_le (by simp; omega)]
    simp

/-- Exact slide-by-one update of `arrivalWindow` when `0 < wsize ≤ stream.length`
(`paper.md:88`). -/
theorem arrivalWindow_eq_tail_append {α : Type*} {wsize : ℕ} {stream : List α}
    (hw : 0 < wsize) (hle : wsize ≤ stream.length) (xNew : α) :
    arrivalWindow wsize stream xNew = (slidingWindow wsize stream).tail ++ [xNew] :=
  slidingWindow_append_singleton hw hle xNew

/-- Candidate pairs generated at timestamp `t + 1` in DRSP Phase 2 (`paper.md:190-198`):
pairs the new object `xNew` of `T₁` with every object in `arrivalWindow wsize T₂ yNew`, and
symmetrically pairs every object in `arrivalWindow wsize T₁ xNew` with `yNew`. -/
def arrivalCandidates {E : Type*} [PseudoMetricSpace E] (wsize : ℕ)
    (T₁ T₂ : List (BoundedObject E)) (xNew yNew : BoundedObject E) :
    List (BoundedObject E × BoundedObject E) :=
  (arrivalWindow wsize T₂ yNew).map (fun y ↦ (xNew, y)) ++
    (arrivalWindow wsize T₁ xNew).map (fun x ↦ (x, yNew))

/-- Exact candidate count at a single arrival step. -/
theorem arrivalCandidates_length {E : Type*} [PseudoMetricSpace E] (wsize : ℕ)
    (T₁ T₂ : List (BoundedObject E)) (xNew yNew : BoundedObject E) :
    (arrivalCandidates wsize T₁ T₂ xNew yNew).length =
      (arrivalWindow wsize T₂ yNew).length + (arrivalWindow wsize T₁ xNew).length := by
  simp [arrivalCandidates]

/-- Every arrival step generates at most `2 * wsize` candidate pairs (`paper.md:190-198`). -/
theorem arrivalCandidates_length_le {E : Type*} [PseudoMetricSpace E] (wsize : ℕ)
    (T₁ T₂ : List (BoundedObject E)) (xNew yNew : BoundedObject E) :
    (arrivalCandidates wsize T₁ T₂ xNew yNew).length ≤ 2 * wsize := by
  rw [arrivalCandidates_length]
  have h1 := arrivalWindow_length_le wsize T₂ yNew
  have h2 := arrivalWindow_length_le wsize T₁ xNew
  omega

/-- Boolean decision helper for keeping a candidate pair that is not pruned by `shouldPrune`. -/
private noncomputable def keepUnpruned {E : Type*} [PseudoMetricSpace E] (δ : ℝ)
    (p : BoundedObject E × BoundedObject E) : Bool := by
  classical
  exact decide (¬ shouldPrune δ p.1.envelope p.2.envelope)

/-- Boolean decision helper for exact similarity refinement (`HasSimilarRealization`). -/
private noncomputable def keepSimilar {E : Type*} [PseudoMetricSpace E] (δ : ℝ)
    (p : BoundedObject E × BoundedObject E) : Bool := by
  classical
  exact decide (HasSimilarRealization δ p.1.realizations p.2.realizations)

/-- DRSP Phase 2 hypersphere pruning filter: removes every candidate pair `(A, B)` that
satisfies `shouldPrune δ A.envelope B.envelope` (`paper.md:195-199, 230-239`). -/
noncomputable def pruneCandidates {E : Type*} [PseudoMetricSpace E] (δ : ℝ)
    (cands : List (BoundedObject E × BoundedObject E)) :
    List (BoundedObject E × BoundedObject E) :=
  cands.filter (keepUnpruned δ)

/-- Exact similarity join filter: retains every candidate pair `(A, B)` admitting a `δ`-similar
pair of realizations (`paper.md:91, 199`). -/
noncomputable def refineSimilar {E : Type*} [PseudoMetricSpace E] (δ : ℝ)
    (cands : List (BoundedObject E × BoundedObject E)) :
    List (BoundedObject E × BoundedObject E) :=
  cands.filter (keepSimilar δ)

/-- Membership characterization for `pruneCandidates`. -/
theorem mem_pruneCandidates_iff {E : Type*} [PseudoMetricSpace E] {δ : ℝ}
    {cands : List (BoundedObject E × BoundedObject E)}
    {p : BoundedObject E × BoundedObject E} :
    p ∈ pruneCandidates δ cands ↔ p ∈ cands ∧ ¬ shouldPrune δ p.1.envelope p.2.envelope := by
  unfold pruneCandidates keepUnpruned
  simp [List.mem_filter]

/-- Membership characterization for `refineSimilar`. -/
theorem mem_refineSimilar_iff {E : Type*} [PseudoMetricSpace E] {δ : ℝ}
    {cands : List (BoundedObject E × BoundedObject E)}
    {p : BoundedObject E × BoundedObject E} :
    p ∈ refineSimilar δ cands ↔
      p ∈ cands ∧ HasSimilarRealization δ p.1.realizations p.2.realizations := by
  unfold refineSimilar keepSimilar
  simp [List.mem_filter]

/-- **DRSP Phase 2 Zero-False-Dismissals Theorem**: every candidate pair admitting a
`δ`-similar realization survives hypersphere pruning. -/
theorem drspPhase2_no_false_dismissals {E : Type*} [PseudoMetricSpace E] {δ : ℝ}
    {cands : List (BoundedObject E × BoundedObject E)}
    {p : BoundedObject E × BoundedObject E}
    (hp : p ∈ cands) (hsim : HasSimilarRealization δ p.1.realizations p.2.realizations) :
    p ∈ pruneCandidates δ cands := by
  rw [mem_pruneCandidates_iff]
  exact ⟨hp, fun hprune ↦ pruning_lemma_boundedObject hprune hsim⟩

/-- **DRSP Phase 2 Exact Filter-and-Refine Join Theorem**: applying hypersphere pruning
followed by exact similarity matching produces the exact same output list as brute-force
similarity matching over all sliding-window candidates (zero false dismissals and zero false
positives). -/
theorem drspPhase2_exact_join {E : Type*} [PseudoMetricSpace E] (δ : ℝ)
    (cands : List (BoundedObject E × BoundedObject E)) :
    refineSimilar δ (pruneCandidates δ cands) = refineSimilar δ cands := by
  unfold refineSimilar pruneCandidates
  rw [List.filter_filter]
  refine List.filter_congr fun p _ ↦ ?_
  unfold keepSimilar keepUnpruned
  by_cases hsim : HasSimilarRealization δ p.1.realizations p.2.realizations
  · have hnot : ¬ shouldPrune δ p.1.envelope p.2.envelope :=
      fun hprune ↦ pruning_lemma_boundedObject hprune hsim
    simp [hsim, hnot]
  · simp [hsim]

/-- Exactness on deterministic point objects: when every candidate pair consists of
zero-radius `BoundedObject.singleton` points, hypersphere pruning alone produces the exact
similarity join with zero pseudo pairs (`paper.md:380`). -/
theorem drspPhase2_singleton_exact {E : Type*} [PseudoMetricSpace E] (δ : ℝ)
    (pairs : List (E × E)) :
    pruneCandidates δ
        (pairs.map fun p ↦ (BoundedObject.singleton p.1, BoundedObject.singleton p.2)) =
      refineSimilar δ
        (pairs.map fun p ↦ (BoundedObject.singleton p.1, BoundedObject.singleton p.2)) := by
  unfold pruneCandidates refineSimilar
  refine List.filter_congr fun p hp ↦ ?_
  rw [List.mem_map] at hp
  rcases hp with ⟨⟨x, y⟩, _, rfl⟩
  unfold keepUnpruned keepSimilar
  classical
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [BoundedObject.singleton_envelope, BoundedObject.singleton_realizations,
    shouldPrune_iff, Hypersphere.point_center, Hypersphere.point_radius, sub_zero,
    hasSimilarRealization_iff, Set.mem_singleton_iff, exists_eq_left, not_lt]

end Papers.arxiv_1312_2669
