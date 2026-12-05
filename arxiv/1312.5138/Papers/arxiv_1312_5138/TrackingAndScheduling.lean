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
public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1312_5138.Defs
public import Papers.arxiv_1312_5138.LocatingConditions

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.List.Sort

/-!
# Anonymous-Distance Tracking, Particle Filtering, and Time-Slot Scheduling

This module formalizes the mathematical results of Sections V and VI of Lei Song and Yongcai Wang,
*Locating Multiple Ultrasound Targets in Chorus* (`arXiv:1312.5138v1`), under standard Lean axioms.

## Main declarations

- **Historical consistency** (`isHistoricallyConsistent_of_dist_le`,
  `isHistoricallyConsistent_of_dist_le_of_abs_sub_le`, `mem_historicallyConsistentDistances_iff`,
  `mem_historicallyConsistentDistances_of_dist_le`): reverse-triangle-inequality soundness of
  anonymous-distance labeling under bounded target velocity and bounded ranging noise.
- **Self-consistency residual & exact trilateration** (`selfConsistencyResidual_nonneg`,
  `selfConsistencyResidual_eq_zero_iff`, `trilaterateThreeAnchors_exact_recovery`,
  `topConsistentPositions_length`, `mem_topConsistentPositions_sub`,
  `exists_partition_topConsistentPositions`): nonnegativity, exact zero-residual characterization,
  unique recovery from three non-collinear receivers via
  `EuclideanGeometry.trilaterateThreeAnchors`, and residual-ranking optimality of
  `topConsistentPositions`.
- **Probabilistic Particle Filter & comparison complexity** (`length_generateScoredParticles`,
  `length_updateTargetParticleFilter_fst`, `updateTargetParticleFilter_snd_isSome_iff`,
  `updateTargetParticleFilter_maximizes_likelihood`, `mergeSortComparisons_le_mul_clog`,
  `particleFilterOperationCount_nat_bound`, `particleFilterOperationCount_le_real_log`,
  `particleFilterOperationCount_isBigO`): particle count, nonemptiness, maximum-likelihood
  optimality of the estimated target position, sharp `m ⌈log₂ m⌉` merge-sort comparison bound, and
  `O(n N_c l log(N_c l))` operation complexity.
- **Greedy `DivideClosestTargets`, disk-graph coloring & LBTA**
  (`divideClosestTargets_isSeparatedPartition`,
  `divideClosestTargets_eq_singleton_of_isSeparatedGroup`,
  `length_divideClosestTargets_le_card`, `isSeparatedGroup_iff_isIndepSet_geometricGraph`,
  `coloringOfIsSeparatedPartition`, `exists_isSeparatedPartition_of_coloring`,
  `chromaticNumber_geometricGraph_eq_iInf_isSeparatedPartition`, `lbtaSchedule_partition_spec`,
  `length_lbtaSchedule_empty_known`, `lbtaSchedule_online_single_slot`,
  `divideClosestTargets_group_tdr_prob_ge`, `lbtaSchedule_slot_tdr_prob_ge`,
  `exists_chorus_tracking_and_scheduling_scenario`): correctness of greedy `d_s`-separated
  target partitioning, exact bridge to independent sets and proper vertex colorings of
  `SimpleGraph.geometricGraph`, LBTA slot and Poisson three-receiver TDR coverage guarantees, and
  a concrete multi-target ultrasound realization.

## Source correspondence

- `chorus-2.tex` lines 824–841 (Eqs. (7)–(8) and historical-consistency distance labeling):
  `isHistoricallyConsistent_of_dist_le`, `isHistoricallyConsistent_of_dist_le_of_abs_sub_le`,
  `mem_historicallyConsistentDistances_iff`, `mem_historicallyConsistentDistances_of_dist_le`.
- `chorus-2.tex` lines 842–847 (Eq. (9): self-consistency residue and top-`N_c` selection):
  `selfConsistencyResidual_nonneg`, `selfConsistencyResidual_eq_zero_iff`,
  `trilaterateThreeAnchors_exact_recovery`, `topConsistentPositions_length`,
  `mem_topConsistentPositions_sub`, `exists_partition_topConsistentPositions`.
- `chorus-2.tex` lines 955–1014 (Eqs. (10)–(11), Algorithm 1, Lemma 1):
  `length_generateScoredParticles`, `length_updateTargetParticleFilter_fst`,
  `updateTargetParticleFilter_snd_isSome_iff`, `updateTargetParticleFilter_maximizes_likelihood`,
  `mergeSortComparisons_le_mul_clog`, `particleFilterOperationCount_nat_bound`,
  `particleFilterOperationCount_le_real_log`, `particleFilterOperationCount_isBigO`.
- `chorus-2.tex` lines 1029–1066 (Algorithm 2 and LBTA):
  `divideClosestTargets_isSeparatedPartition`,
  `divideClosestTargets_eq_singleton_of_isSeparatedGroup`, `length_divideClosestTargets_le_card`,
  `isSeparatedGroup_iff_isIndepSet_geometricGraph`, `coloringOfIsSeparatedPartition`,
  `exists_isSeparatedPartition_of_coloring`,
  `chromaticNumber_geometricGraph_eq_iInf_isSeparatedPartition`, `lbtaSchedule_partition_spec`,
  `length_lbtaSchedule_empty_known`, `lbtaSchedule_online_single_slot`,
  `divideClosestTargets_group_tdr_prob_ge`, `lbtaSchedule_slot_tdr_prob_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1312_5138

open Asymptotics EuclideanGeometry Filter Set

/-! ### Private Sorting and Sum Helpers -/

private lemma pairwise_mergeSort_le {α : Type*} (f : α → ℝ) (L : List α) :
    (L.mergeSort fun a b ↦ @decide (f a ≤ f b) (Classical.propDecidable _)).Pairwise
      (fun a b ↦ f a ≤ f b) := by
  refine (List.pairwise_mergeSort ?_ ?_ L).imp
    fun {a b} h ↦ @of_decide_eq_true _ (Classical.propDecidable _) h
  · intro a b c hab hbc
    exact @decide_eq_true _ (Classical.propDecidable _)
      ((@of_decide_eq_true _ (Classical.propDecidable _) hab).trans
        (@of_decide_eq_true _ (Classical.propDecidable _) hbc))
  · intro a b
    rcases le_total (f a) (f b) with hab | hba
    · exact Bool.or_eq_true_iff.mpr (Or.inl (@decide_eq_true _ (Classical.propDecidable _) hab))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (@decide_eq_true _ (Classical.propDecidable _) hba))

private lemma pairwise_mergeSort_ge {α : Type*} (f : α → ℝ) (L : List α) :
    (L.mergeSort fun a b ↦ @decide (f b ≤ f a) (Classical.propDecidable _)).Pairwise
      (fun a b ↦ f b ≤ f a) := by
  refine (List.pairwise_mergeSort ?_ ?_ L).imp
    fun {a b} h ↦ @of_decide_eq_true _ (Classical.propDecidable _) h
  · intro a b c hab hbc
    exact @decide_eq_true _ (Classical.propDecidable _)
      ((@of_decide_eq_true _ (Classical.propDecidable _) hbc).trans
        (@of_decide_eq_true _ (Classical.propDecidable _) hab))
  · intro a b
    rcases le_total (f b) (f a) with hba | hab
    · exact Bool.or_eq_true_iff.mpr (Or.inl (@decide_eq_true _ (Classical.propDecidable _) hba))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (@decide_eq_true _ (Classical.propDecidable _) hab))

private lemma sum_sq_map_nonneg {α : Type*} (g : α → ℝ) :
    ∀ L : List α, 0 ≤ (L.map fun a ↦ (g a) ^ 2).sum
  | [] => le_rfl
  | a :: tl => add_nonneg (sq_nonneg (g a)) (sum_sq_map_nonneg g tl)

private lemma sum_sq_map_eq_zero_iff {α : Type*} (g : α → ℝ) :
    ∀ L : List α, (L.map fun a ↦ (g a) ^ 2).sum = 0 ↔ ∀ a ∈ L, g a = 0
  | [] => by simp
  | a :: tl => by
      simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
      rw [add_eq_zero_iff_of_nonneg (sq_nonneg (g a)) (sum_sq_map_nonneg g tl),
        sq_eq_zero_iff, sum_sq_map_eq_zero_iff g tl]

private lemma head?_isSome_iff_length_pos {α : Type*} :
    ∀ L : List α, L.head?.isSome = true ↔ 0 < L.length
  | [] => by simp
  | _ :: _ => by simp

/-! ### Section V-B1: Historical Consistency Soundness -/

/-- If a target moves from `x_prev` at step `t - 1` to `x_curr` at step `t` with displacement at
most `v_e`, then for every receiver at `x_r` the noiseless range `dist x_r x_curr` is historically
consistent with `x_prev`. -/
theorem isHistoricallyConsistent_of_dist_le {v_e : ℝ} {x_r x_prev x_curr : Plane}
    (hmove : dist x_curr x_prev ≤ v_e) :
    IsHistoricallyConsistent v_e x_r x_prev (dist x_r x_curr) := by
  rw [isHistoricallyConsistent_iff, dist_comm x_r x_curr, dist_comm x_r x_prev]
  exact (abs_dist_sub_le x_curr x_prev x_r).trans hmove

/-- Noisy ranging generalization of historical consistency: if target displacement is bounded by
`dist x_curr x_prev ≤ v_e` and measurement error satisfies `|D_k - dist x_r x_curr| ≤ ε`, then
`D_k` is historically consistent at threshold `v_e + ε`. -/
theorem isHistoricallyConsistent_of_dist_le_of_abs_sub_le {v_e ε D_k : ℝ}
    {x_r x_prev x_curr : Plane} (hmove : dist x_curr x_prev ≤ v_e)
    (herr : |D_k - dist x_r x_curr| ≤ ε) :
    IsHistoricallyConsistent (v_e + ε) x_r x_prev D_k := by
  have htrue : |dist x_r x_curr - dist x_r x_prev| ≤ v_e :=
    isHistoricallyConsistent_iff.mp (isHistoricallyConsistent_of_dist_le hmove)
  rw [isHistoricallyConsistent_iff,
    show D_k - dist x_r x_prev =
      (D_k - dist x_r x_curr) + (dist x_r x_curr - dist x_r x_prev) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Membership in `historicallyConsistentDistances` holds if and only if the distance belongs to
the input list `Ds` and satisfies `IsHistoricallyConsistent`. -/
@[simp]
theorem mem_historicallyConsistentDistances_iff {v_e D_k : ℝ} {x_r x_prev : Plane}
    {Ds : List ℝ} :
    D_k ∈ historicallyConsistentDistances v_e x_r x_prev Ds ↔
      D_k ∈ Ds ∧ IsHistoricallyConsistent v_e x_r x_prev D_k := by
  rw [historicallyConsistentDistances_def, List.mem_filter]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ @of_decide_eq_true _ (Classical.propDecidable _) h,
      fun h ↦ @decide_eq_true _ (Classical.propDecidable _) h⟩

/-- Whenever `dist x_curr x_prev ≤ v_e` and the true range `dist x_r x_curr` appears in `Ds`, it
is retained by `historicallyConsistentDistances v_e x_r x_prev Ds`. -/
theorem mem_historicallyConsistentDistances_of_dist_le {v_e : ℝ} {x_r x_prev x_curr : Plane}
    {Ds : List ℝ} (hmove : dist x_curr x_prev ≤ v_e) (hmem : dist x_r x_curr ∈ Ds) :
    dist x_r x_curr ∈ historicallyConsistentDistances v_e x_r x_prev Ds :=
  mem_historicallyConsistentDistances_iff.mpr ⟨hmem, isHistoricallyConsistent_of_dist_le hmove⟩

/-- Noisy ranging retention: if `dist x_curr x_prev ≤ v_e`, `|D_k - dist x_r x_curr| ≤ ε`, and
`D_k ∈ Ds`, then `D_k` is retained by `historicallyConsistentDistances (v_e + ε) x_r x_prev Ds`. -/
theorem mem_historicallyConsistentDistances_of_dist_le_of_abs_sub_le {v_e ε D_k : ℝ}
    {x_r x_prev x_curr : Plane} {Ds : List ℝ} (hmove : dist x_curr x_prev ≤ v_e)
    (herr : |D_k - dist x_r x_curr| ≤ ε) (hmem : D_k ∈ Ds) :
    D_k ∈ historicallyConsistentDistances (v_e + ε) x_r x_prev Ds :=
  mem_historicallyConsistentDistances_iff.mpr
    ⟨hmem, isHistoricallyConsistent_of_dist_le_of_abs_sub_le hmove herr⟩

/-- Historical-consistency filtering produces a sublist of the raw distance measurements `Ds`. -/
theorem historicallyConsistentDistances_sublist (v_e : ℝ) (x_r x_prev : Plane) (Ds : List ℝ) :
    (historicallyConsistentDistances v_e x_r x_prev Ds).Sublist Ds := by
  rw [historicallyConsistentDistances_def]
  exact List.filter_sublist

/-! ### Section V-B2: Self-Consistency Residual & Exact Trilateration Recovery -/

/-- The self-consistency mean-squared range residual is nonnegative for all observations and
candidate positions. -/
theorem selfConsistencyResidual_nonneg (obs : List (Plane × ℝ)) (x : Plane) :
    0 ≤ selfConsistencyResidual obs x := by
  rw [selfConsistencyResidual_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (sum_sq_map_nonneg (fun p : Plane × ℝ ↦ p.2 - dist x p.1) obs)
      (Nat.cast_nonneg obs.length)

/-- On a nonempty observation list `obs ≠ []`, the self-consistency residual vanishes at `x` if
and only if `x` reproduces every observed distance `p.2 = dist x p.1`. -/
theorem selfConsistencyResidual_eq_zero_iff {obs : List (Plane × ℝ)} (hobs : obs ≠ [])
    (x : Plane) :
    selfConsistencyResidual obs x = 0 ↔ ∀ p ∈ obs, p.2 = dist x p.1 := by
  rw [selfConsistencyResidual_def, List.isEmpty_eq_false_iff.mpr hobs]
  have hlen : (obs.length : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hobs).ne'
  simp only [Bool.false_eq_true, ↓reduceIte, div_eq_zero_iff, hlen, or_false,
    sum_sq_map_eq_zero_iff (fun p : Plane × ℝ ↦ p.2 - dist x p.1) obs, sub_eq_zero]

/-- For three non-collinear receivers `r₁, r₂, r₃`, a candidate location `x` has zero
self-consistency residual against noiseless ranges of `x_true` if and only if `x = x_true`. -/
theorem selfConsistencyResidual_three_eq_zero_iff {r₁ r₂ r₃ x_true x : Plane}
    (hnc : ¬Collinear ℝ ({r₁, r₂, r₃} : Set Plane)) :
    selfConsistencyResidual
      [(r₁, dist x_true r₁), (r₂, dist x_true r₂), (r₃, dist x_true r₃)] x = 0 ↔
      x = x_true := by
  rw [selfConsistencyResidual_eq_zero_iff (by simp)]
  constructor
  · intro h
    have h₁ : dist x r₁ = dist x_true r₁ := (h (r₁, dist x_true r₁) (by simp)).symm
    have h₂ : dist x r₂ = dist x_true r₂ := (h (r₂, dist x_true r₂) (by simp)).symm
    have h₃ : dist x r₃ = dist x_true r₃ := (h (r₃, dist x_true r₃) (by simp)).symm
    exact eq_of_dist_eq_threeAnchors
      ((planarCross_ne_zero_iff_not_collinear r₁ r₂ r₃).mpr hnc) h₁ h₂ h₃
  · rintro rfl p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl

/-- Exact trilateration recovery and zero-residual uniqueness: for three non-collinear receivers
`r₁, r₂, r₃` measuring noiseless distances to `x_true`, `trilaterateThreeAnchors` recovers
`x_true` exactly, achieves zero self-consistency residual, and `x_true` is the unique zero-residual
candidate in the plane. -/
theorem trilaterateThreeAnchors_exact_recovery {r₁ r₂ r₃ x_true : Plane}
    (hnc : ¬Collinear ℝ ({r₁, r₂, r₃} : Set Plane)) :
    let d₁ := dist x_true r₁
    let d₂ := dist x_true r₂
    let d₃ := dist x_true r₃
    let obs := [(r₁, d₁), (r₂, d₂), (r₃, d₃)]
    trilaterateThreeAnchors r₁ r₂ r₃ d₁ d₂ d₃ = x_true ∧
      selfConsistencyResidual obs (trilaterateThreeAnchors r₁ r₂ r₃ d₁ d₂ d₃) = 0 ∧
      ∀ x : Plane, selfConsistencyResidual obs x = 0 ↔ x = x_true := by
  dsimp only
  have hrec :
      trilaterateThreeAnchors r₁ r₂ r₃
        (dist x_true r₁) (dist x_true r₂) (dist x_true r₃) = x_true :=
    trilaterateThreeAnchors_eq_self_of_not_collinear hnc x_true
  refine ⟨hrec, ?_, fun x ↦ selfConsistencyResidual_three_eq_zero_iff hnc⟩
  rw [hrec]
  exact (selfConsistencyResidual_three_eq_zero_iff hnc).mpr rfl

/-- Number of candidate positions output by `topConsistentPositions`. -/
@[simp]
theorem topConsistentPositions_length (N_c : ℕ)
    (candidates : List (Plane × List (Plane × ℝ))) :
    (topConsistentPositions N_c candidates).length = min N_c candidates.length := by
  rw [topConsistentPositions_def, List.length_map, List.length_take,
    (List.mergeSort_perm candidates _).length_eq]

/-- Every position retained in `topConsistentPositions N_c candidates` originates from a scored
candidate `(x, obs)` in `candidates`. -/
theorem mem_topConsistentPositions_sub {N_c : ℕ}
    {candidates : List (Plane × List (Plane × ℝ))} {x : Plane}
    (hx : x ∈ topConsistentPositions N_c candidates) :
    ∃ obs, (x, obs) ∈ candidates := by
  rw [topConsistentPositions_def, List.mem_map] at hx
  obtain ⟨⟨y, obs⟩, hmem, rfl⟩ := hx
  exact ⟨obs, (List.mergeSort_perm candidates _).mem_iff.mp (List.mem_of_mem_take hmem)⟩

/-- Residual-ranking optimality of `topConsistentPositions`: `candidates` decomposes into a
permutation of `retained ++ dropped` where `retained` projects to `topConsistentPositions`, has
length `min N_c candidates.length`, is sorted in nondecreasing residual order, and every retained
candidate has residual less than or equal to every dropped candidate. -/
theorem exists_partition_topConsistentPositions (N_c : ℕ)
    (candidates : List (Plane × List (Plane × ℝ))) :
    ∃ retained dropped : List (Plane × List (Plane × ℝ)),
      (retained ++ dropped).Perm candidates ∧
      retained.map Prod.fst = topConsistentPositions N_c candidates ∧
      retained.length = min N_c candidates.length ∧
      retained.Pairwise
        (fun c₁ c₂ ↦ selfConsistencyResidual c₁.2 c₁.1 ≤ selfConsistencyResidual c₂.2 c₂.1) ∧
      ∀ c₁ ∈ retained, ∀ c₂ ∈ dropped,
        selfConsistencyResidual c₁.2 c₁.1 ≤ selfConsistencyResidual c₂.2 c₂.1 := by
  let sorted := candidates.mergeSort fun c₁ c₂ ↦
    @decide (selfConsistencyResidual c₁.2 c₁.1 ≤ selfConsistencyResidual c₂.2 c₂.1)
      (Classical.propDecidable _)
  have hpair :
      sorted.Pairwise
        (fun c₁ c₂ ↦ selfConsistencyResidual c₁.2 c₁.1 ≤ selfConsistencyResidual c₂.2 c₂.1) :=
    pairwise_mergeSort_le
      (fun c : Plane × List (Plane × ℝ) ↦ selfConsistencyResidual c.2 c.1) candidates
  rw [← List.take_append_drop N_c sorted, List.pairwise_append] at hpair
  refine ⟨sorted.take N_c, sorted.drop N_c, ?_, ?_, ?_, hpair.1, hpair.2.2⟩
  · rw [List.take_append_drop]
    exact List.mergeSort_perm candidates _
  · rw [topConsistentPositions_def]
  · rw [List.length_take, (List.mergeSort_perm candidates _).length_eq]

/-! ### Section V-C: Probabilistic Particle Filter & Operation Complexity -/

/-- Extending `tracks` across `candidates` produces `tracks.length * candidates.length` scored
particles. -/
@[simp]
theorem length_generateScoredParticles (p_v p_a : ℝ → ℝ) (tracks : List ParticleTrack)
    (candidates : List Plane) :
    (generateScoredParticles p_v p_a tracks candidates).length =
      tracks.length * candidates.length := by
  rw [generateScoredParticles_def]
  induction tracks with
  | nil => simp
  | cons trk tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
      ring

/-- Characterization of membership in `generateScoredParticles`. -/
theorem mem_generateScoredParticles_iff {p_v p_a : ℝ → ℝ} {tracks : List ParticleTrack}
    {candidates : List Plane} {q : ParticleTrack × ℝ} :
    q ∈ generateScoredParticles p_v p_a tracks candidates ↔
      ∃ trk ∈ tracks, ∃ x_new ∈ candidates,
        q = (extendParticleTrack trk x_new, particleLikelihood p_v p_a trk x_new) := by
  rw [generateScoredParticles_def, List.mem_flatMap]
  simp only [List.mem_map, eq_comm]

/-- Number of retained tracks returned by `updateTargetParticleFilter`. -/
@[simp]
theorem length_updateTargetParticleFilter_fst (l : ℕ) (p_v p_a : ℝ → ℝ)
    (tracks : List ParticleTrack) (candidates : List Plane) :
    (updateTargetParticleFilter l p_v p_a tracks candidates).1.length =
      min l (tracks.length * candidates.length) := by
  rw [updateTargetParticleFilter_def]
  simp only [List.length_map, List.length_take, (List.mergeSort_perm _ _).length_eq,
    length_generateScoredParticles]

/-- The Probabilistic Particle Filter outputs a location estimate (`isSome`) if and only if
`0 < l`, `tracks ≠ []`, and `candidates ≠ []`. -/
theorem updateTargetParticleFilter_snd_isSome_iff (l : ℕ) (p_v p_a : ℝ → ℝ)
    (tracks : List ParticleTrack) (candidates : List Plane) :
    (updateTargetParticleFilter l p_v p_a tracks candidates).2.isSome ↔
      0 < l ∧ tracks ≠ [] ∧ candidates ≠ [] := by
  have hfst_eq :
      (updateTargetParticleFilter l p_v p_a tracks candidates).2 =
        (updateTargetParticleFilter l p_v p_a tracks candidates).1.head?.map
          ParticleTrack.lastPos := by
    rw [updateTargetParticleFilter_def]
  rw [hfst_eq, Option.isSome_map, head?_isSome_iff_length_pos,
    length_updateTargetParticleFilter_fst, lt_min_iff]
  by_cases htr : 0 < tracks.length
  · rw [Nat.mul_pos_iff_of_pos_left htr]
    have htr_ne : tracks ≠ [] := List.length_pos_iff.mp htr
    simp [htr_ne, List.length_pos_iff]
  · have htr0 : tracks = [] := List.length_eq_zero_iff.mp (by omega)
    simp [htr0]

/-- Maximum-likelihood optimality of `updateTargetParticleFilter`: whenever `0 < l`, `tracks ≠ []`,
and `candidates ≠ []`, the leading retained particle extends some `trk₀ ∈ tracks` to some
`x_best ∈ candidates`, the output position estimate is `some x_best`, and `(trk₀, x_best)` maximizes
`particleLikelihood p_v p_a` over all pairs in `tracks × candidates`. -/
theorem updateTargetParticleFilter_maximizes_likelihood {l : ℕ} (hl : 0 < l)
    (p_v p_a : ℝ → ℝ) {tracks : List ParticleTrack} (htracks : tracks ≠ [])
    {candidates : List Plane} (hcand : candidates ≠ []) :
    ∃ trk₀ ∈ tracks, ∃ x_best ∈ candidates,
      (updateTargetParticleFilter l p_v p_a tracks candidates).1.head? =
        some (extendParticleTrack trk₀ x_best) ∧
      (updateTargetParticleFilter l p_v p_a tracks candidates).2 = some x_best ∧
      ∀ trk ∈ tracks, ∀ x_new ∈ candidates,
        particleLikelihood p_v p_a trk x_new ≤ particleLikelihood p_v p_a trk₀ x_best := by
  let scored := generateScoredParticles p_v p_a tracks candidates
  let ranked := scored.mergeSort fun q₁ q₂ ↦
    @decide (q₂.2 ≤ q₁.2) (Classical.propDecidable _)
  have hperm : ranked.Perm scored := List.mergeSort_perm scored _
  have hranked_pos : 0 < ranked.length := by
    rw [hperm.length_eq, length_generateScoredParticles]
    exact Nat.mul_pos (List.length_pos_iff.mpr htracks) (List.length_pos_iff.mpr hcand)
  obtain ⟨q_best, tail, hranked_eq⟩ := List.exists_cons_of_length_pos hranked_pos
  have hq_mem : q_best ∈ scored :=
    hperm.mem_iff.mp (by rw [hranked_eq]; simp)
  obtain ⟨trk₀, htrk₀, x_best, hx_best, rfl⟩ := mem_generateScoredParticles_iff.mp hq_mem
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have hhead :
      (updateTargetParticleFilter (l' + 1) p_v p_a tracks candidates).1.head? =
        some (extendParticleTrack trk₀ x_best) := by
    rw [updateTargetParticleFilter_def]
    dsimp only
    change ((ranked.take (l' + 1)).map Prod.fst).head? = _
    rw [hranked_eq, List.take_succ_cons, List.map_cons, List.head?_cons]
  have hsnd :
      (updateTargetParticleFilter (l' + 1) p_v p_a tracks candidates).2 = some x_best := by
    have h2 :
        (updateTargetParticleFilter (l' + 1) p_v p_a tracks candidates).2 =
          (updateTargetParticleFilter (l' + 1) p_v p_a tracks candidates).1.head?.map
            ParticleTrack.lastPos := by
      rw [updateTargetParticleFilter_def]
    rw [h2, hhead, Option.map_some, extendParticleTrack_lastPos]
  refine ⟨trk₀, htrk₀, x_best, hx_best, hhead, hsnd, ?_⟩
  have hpair : ranked.Pairwise (fun q₁ q₂ ↦ q₂.2 ≤ q₁.2) :=
    pairwise_mergeSort_ge Prod.snd scored
  rw [hranked_eq, List.pairwise_cons] at hpair
  intro trk htrk x_new hx_new
  have hmem_scored :
      (extendParticleTrack trk x_new, particleLikelihood p_v p_a trk x_new) ∈ scored :=
    mem_generateScoredParticles_iff.mpr ⟨trk, htrk, x_new, hx_new, rfl⟩
  have hmem_ranked :
      (extendParticleTrack trk x_new, particleLikelihood p_v p_a trk x_new) ∈ ranked :=
    hperm.mem_iff.mpr hmem_scored
  rw [hranked_eq, List.mem_cons] at hmem_ranked
  rcases hmem_ranked with heq | htail
  · rw [Prod.mk.injEq] at heq
    exact heq.2.le
  · exact hpair.1 _ htail

private lemma mergeComparisons_le_add_sub_one (a b : ℕ) :
    mergeComparisons a b ≤ a + b - 1 := by
  rw [mergeComparisons_def]
  split_ifs <;> omega

/-- Sharp worst-case comparison bound for top-down merge sort: sorting `m` items uses at most
`m * ⌈log₂ m⌉` (`m * Nat.clog 2 m`) comparisons. -/
theorem mergeSortComparisons_le_mul_clog (m : ℕ) :
    mergeSortComparisons m ≤ m * Nat.clog 2 m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      match m with
      | 0 => simp
      | 1 => simp
      | n + 2 =>
          rw [mergeSortComparisons_add_two]
          set left := (n + 3) / 2
          set right := (n + 2) / 2
          set k := Nat.clog 2 (n + 2)
          have hk_pos : 0 < k := Nat.clog_pos (by decide) (by omega)
          have hpow : n + 2 ≤ 2 ^ k := Nat.le_pow_clog (by decide) (n + 2)
          have hpow_split : 2 ^ k = 2 * 2 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          have hleft_pow : left ≤ 2 ^ (k - 1) := by omega
          have hright_pow : right ≤ 2 ^ (k - 1) := by omega
          have hclog_left : Nat.clog 2 left ≤ k - 1 := Nat.clog_le_of_le_pow hleft_pow
          have hclog_right : Nat.clog 2 right ≤ k - 1 := Nat.clog_le_of_le_pow hright_pow
          have ih_l : mergeSortComparisons left ≤ left * (k - 1) :=
            (ih left (by omega)).trans (Nat.mul_le_mul_left left hclog_left)
          have ih_r : mergeSortComparisons right ≤ right * (k - 1) :=
            (ih right (by omega)).trans (Nat.mul_le_mul_left right hclog_right)
          have hmerge : mergeComparisons left right ≤ n + 1 :=
            (mergeComparisons_le_add_sub_one left right).trans (by omega)
          have hsum_lr : left + right = n + 2 := by omega
          calc
            mergeSortComparisons left + mergeSortComparisons right +
                mergeComparisons left right
              ≤ left * (k - 1) + right * (k - 1) + (n + 1) :=
                Nat.add_le_add (Nat.add_le_add ih_l ih_r) hmerge
            _ = (left + right) * (k - 1) + (n + 1) := by ring
            _ = (n + 2) * (k - 1) + (n + 1) := by rw [hsum_lr]
            _ ≤ (n + 2) * (k - 1) + (n + 2) := by omega
            _ = (n + 2) * ((k - 1) + 1) := by ring
            _ = (n + 2) * k := by rw [show (k - 1) + 1 = k by omega]

/-- Discrete operation-count bound for running the Probabilistic Particle Filter across `n`
targets with `N_c * l ≥ 2`: total operations are at most
`3 * n * N_c * l * Nat.clog 2 (N_c * l)`. -/
theorem particleFilterOperationCount_nat_bound {n N_c l : ℕ} (hm : 2 ≤ N_c * l) :
    particleFilterOperationCount n N_c l ≤ 3 * n * N_c * l * Nat.clog 2 (N_c * l) := by
  rw [particleFilterOperationCount_def, mul_comm l N_c]
  have hNc : 1 ≤ N_c := by
    by_contra h0
    have : N_c = 0 := by omega
    subst this
    omega
  have hl_le : l ≤ N_c * l := by
    simpa only [one_mul] using Nat.mul_le_mul_right l hNc
  have hclog_pos : 1 ≤ Nat.clog 2 (N_c * l) := Nat.clog_pos (by decide) (by omega)
  have h1 : N_c * l ≤ N_c * l * Nat.clog 2 (N_c * l) :=
    Nat.le_mul_of_pos_right _ hclog_pos
  have h2 : mergeSortComparisons (N_c * l) ≤ N_c * l * Nat.clog 2 (N_c * l) :=
    mergeSortComparisons_le_mul_clog (N_c * l)
  have h3 : l ≤ N_c * l * Nat.clog 2 (N_c * l) := hl_le.trans h1
  calc
    n * (N_c * l + mergeSortComparisons (N_c * l) + l)
      ≤ n * (3 * (N_c * l * Nat.clog 2 (N_c * l))) := by
        apply Nat.mul_le_mul_left
        omega
    _ = 3 * n * N_c * l * Nat.clog 2 (N_c * l) := by ring

private lemma clog_two_cast_le_real_log {m : ℕ} (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ (2 / Real.log 2) * Real.log (m : ℝ) := by
  set k := Nat.clog 2 m
  have hk_pos : 1 ≤ k := Nat.clog_pos (by decide) (by omega)
  have hpow_lt : 2 ^ (k - 1) < m := by
    simpa only [Nat.pred_eq_sub_one] using
      Nat.pow_pred_clog_lt_self (b := 2) (x := m) (by omega)
  have hpow_le_real : ((2 : ℝ) ^ (k - 1)) ≤ (m : ℝ) := by exact_mod_cast hpow_lt.le
  have hlog_pow : ((k - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow_le_real
  have hlog2_le : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hm)
  have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    have hk_eq : (k - 1) + 1 = k := by omega
    exact_mod_cast hk_eq.symm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos, hk_cast]
  linarith

/-- Explicit real-logarithm upper bound on the Probabilistic Particle Filter operation count:
for all `n, N_c, l : ℕ` with `2 ≤ N_c * l`,
`(particleFilterOperationCount n N_c l : ℝ) ≤ (6 / log 2) * n * N_c * l * log (N_c * l)`. -/
theorem particleFilterOperationCount_le_real_log {n N_c l : ℕ} (hm : 2 ≤ N_c * l) :
    (particleFilterOperationCount n N_c l : ℝ) ≤
      (6 / Real.log 2) * (n : ℝ) * (N_c : ℝ) * (l : ℝ) * Real.log ((N_c : ℝ) * (l : ℝ)) := by
  have hnat :
      (particleFilterOperationCount n N_c l : ℝ) ≤
        ((3 * n * N_c * l * Nat.clog 2 (N_c * l) : ℕ) : ℝ) := by
    exact_mod_cast particleFilterOperationCount_nat_bound hm
  have hclog : (Nat.clog 2 (N_c * l) : ℝ) ≤ (2 / Real.log 2) * Real.log ((N_c * l : ℕ) : ℝ) :=
    clog_two_cast_le_real_log hm
  have hnonneg : (0 : ℝ) ≤ 3 * (n : ℝ) * (N_c : ℝ) * (l : ℝ) := by positivity
  calc
    (particleFilterOperationCount n N_c l : ℝ)
      ≤ 3 * (n : ℝ) * (N_c : ℝ) * (l : ℝ) * (Nat.clog 2 (N_c * l) : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hnat
    _ ≤ 3 * (n : ℝ) * (N_c : ℝ) * (l : ℝ) *
          ((2 / Real.log 2) * Real.log ((N_c : ℝ) * (l : ℝ))) := by
        rw [← Nat.cast_mul N_c l]
        exact mul_le_mul_of_nonneg_left hclog hnonneg
    _ = (6 / Real.log 2) * (n : ℝ) * (N_c : ℝ) * (l : ℝ) * Real.log ((N_c : ℝ) * (l : ℝ)) := by
        ring

/-- Asymptotic complexity of the Probabilistic Particle Filter across `n` targets, `N_c`
self-consistent candidate positions, and `l` retained tracks: the total operation count is
`O(n N_c l log(N_c l))` as `(n, N_c, l) → ∞`. -/
theorem particleFilterOperationCount_isBigO :
    (fun p : ℕ × ℕ × ℕ ↦ (particleFilterOperationCount p.1 p.2.1 p.2.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ × ℕ ↦
        (p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) * Real.log ((p.2.1 : ℝ) * (p.2.2 : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6 / Real.log 2, Filter.eventually_atTop.mpr ⟨(0, (2, 1)), ?_⟩⟩
  rintro ⟨n, N_c, l⟩ ⟨-, hNc, hl⟩
  have hm : 2 ≤ N_c * l := by
    calc
      2 = 2 * 1 := by ring
      _ ≤ N_c * l := Nat.mul_le_mul hNc hl
  have hlog_nonneg : 0 ≤ Real.log ((N_c : ℝ) * (l : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N_c * l by omega))
  have hrhs_nonneg :
      0 ≤ (n : ℝ) * (N_c : ℝ) * (l : ℝ) * Real.log ((N_c : ℝ) * (l : ℝ)) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  simpa only [mul_assoc] using particleFilterOperationCount_le_real_log hm

/-! ### Section VI: `DivideClosestTargets`, Disk-Graph Coloring, and LBTA Scheduling -/

/-- Membership in `orderedDistinctPairs S` holds if and only if both coordinates lie in `S` and
satisfy `i < j`. -/
@[simp]
theorem mem_orderedDistinctPairs_iff {ι : Type*} [LinearOrder ι] {S : Finset ι} {i j : ι} :
    (i, j) ∈ orderedDistinctPairs S ↔ i ∈ S ∧ j ∈ S ∧ i < j := by
  rw [orderedDistinctPairs_def]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_sort, Prod.mk.injEq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩
    exact ⟨ha, hb, hab⟩
  · rintro ⟨hi, hj, hij⟩
    exact ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩

/-- If `selectClosestViolatingPair d_s x S = some p`, then `p.1, p.2 ∈ S` with `p.1 < p.2`, their
distance is at most `d_s`, and `p` minimizes pairwise distance over all distinct elements of `S`. -/
theorem selectClosestViolatingPair_eq_some_spec {ι : Type*} [LinearOrder ι] {d_s : ℝ}
    {x : ι → Plane} {S : Finset ι} {p : ι × ι}
    (hp : selectClosestViolatingPair d_s x S = some p) :
    p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ dist (x p.1) (x p.2) ≤ d_s ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → dist (x p.1) (x p.2) ≤ dist (x a) (x b) := by
  let violating := (orderedDistinctPairs S).filter fun q ↦
    @decide (dist (x q.1) (x q.2) ≤ d_s) (Classical.propDecidable _)
  let sorted := violating.mergeSort fun q₁ q₂ ↦
    @decide (dist (x q₁.1) (x q₁.2) ≤ dist (x q₂.1) (x q₂.2)) (Classical.propDecidable _)
  have hperm : sorted.Perm violating := List.mergeSort_perm violating _
  have hhead : sorted.head? = some p := by
    rw [← hp, selectClosestViolatingPair_def]
  obtain ⟨tail, hsorted_eq⟩ : ∃ tail, sorted = p :: tail := by
    cases h : sorted with
    | nil =>
        rw [h] at hhead
        simp at hhead
    | cons hd tl =>
        rw [h, List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact ⟨tl, rfl⟩
  have hp_viol : p ∈ violating :=
    hperm.mem_iff.mp (by rw [hsorted_eq]; simp)
  rw [List.mem_filter] at hp_viol
  have hp_ord : (p.1, p.2) ∈ orderedDistinctPairs S := hp_viol.1
  rw [mem_orderedDistinctPairs_iff] at hp_ord
  have hp_le : dist (x p.1) (x p.2) ≤ d_s :=
    @of_decide_eq_true _ (Classical.propDecidable _) hp_viol.2
  have hpair : sorted.Pairwise (fun q₁ q₂ ↦ dist (x q₁.1) (x q₁.2) ≤ dist (x q₂.1) (x q₂.2)) :=
    pairwise_mergeSort_le (fun q : ι × ι ↦ dist (x q.1) (x q.2)) violating
  rw [hsorted_eq, List.pairwise_cons] at hpair
  refine ⟨hp_ord.1, hp_ord.2.1, hp_ord.2.2, hp_le, fun a ha b hb hab ↦ ?_⟩
  have hord_min : ∀ u ∈ S, ∀ v ∈ S, u < v → dist (x p.1) (x p.2) ≤ dist (x u) (x v) := by
    intro u hu v hv huv
    by_cases hviol : dist (x u) (x v) ≤ d_s
    · have hmem_v : (u, v) ∈ violating :=
        List.mem_filter.mpr ⟨mem_orderedDistinctPairs_iff.mpr ⟨hu, hv, huv⟩,
          @decide_eq_true _ (Classical.propDecidable _) hviol⟩
      have hmem_s : (u, v) ∈ sorted := hperm.mem_iff.mpr hmem_v
      rw [hsorted_eq, List.mem_cons] at hmem_s
      rcases hmem_s with rfl | htl
      · exact le_rfl
      · exact hpair.1 (u, v) htl
    · exact hp_le.trans (le_of_not_ge hviol)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hord_min a ha b hb hlt
  · rw [dist_comm (x a) (x b)]
    exact hord_min b hb a ha hgt

/-- `selectClosestViolatingPair d_s x S` returns `none` if and only if `S` is `d_s`-separated. -/
theorem selectClosestViolatingPair_eq_none_iff {ι : Type*} [LinearOrder ι] (d_s : ℝ)
    (x : ι → Plane) (S : Finset ι) :
    selectClosestViolatingPair d_s x S = none ↔ IsSeparatedGroup d_s x S := by
  rw [selectClosestViolatingPair_def, List.head?_eq_none_iff]
  set violating := (orderedDistinctPairs S).filter fun q ↦
    @decide (dist (x q.1) (x q.2) ≤ d_s) (Classical.propDecidable _)
  rw [← List.length_eq_zero_iff, (List.mergeSort_perm violating _).length_eq,
    List.length_eq_zero_iff, List.filter_eq_nil_iff, isSeparatedGroup_iff]
  constructor
  · intro h i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hnot := h (i, j) (mem_orderedDistinctPairs_iff.mpr ⟨hi, hj, hlt⟩)
      exact lt_of_not_ge fun hle ↦ hnot (@decide_eq_true _ (Classical.propDecidable _) hle)
    · rw [dist_comm]
      have hnot := h (j, i) (mem_orderedDistinctPairs_iff.mpr ⟨hj, hi, hgt⟩)
      exact lt_of_not_ge fun hle ↦ hnot (@decide_eq_true _ (Classical.propDecidable _) hle)
  · rintro hsep ⟨i, j⟩ hij hdec
    rw [mem_orderedDistinctPairs_iff] at hij
    exact not_lt_of_ge (@of_decide_eq_true _ (Classical.propDecidable _) hdec)
      (hsep hij.1 hij.2.1 hij.2.2.ne)

private lemma splitOneGroup_of_eq_some {ι : Type*} [LinearOrder ι] {d_s : ℝ}
    {x : ι → Plane} {G₁ G₂ : Finset ι} {p : ι × ι}
    (hsome : selectClosestViolatingPair d_s x G₁ = some p) :
    splitOneGroup d_s x G₁ G₂ = splitOneGroup d_s x (G₁.erase p.1) (insert p.1 G₂) := by
  have hp1 : p.1 ∈ G₁ := (selectClosestViolatingPair_eq_some_spec hsome).1
  rw [splitOneGroup_eq]
  simp [hsome, hp1]

private lemma splitOneGroup_of_eq_none {ι : Type*} [LinearOrder ι] {d_s : ℝ}
    {x : ι → Plane} {G₁ G₂ : Finset ι}
    (hnone : selectClosestViolatingPair d_s x G₁ = none) :
    splitOneGroup d_s x G₁ G₂ = (G₁, G₂) := by
  rw [splitOneGroup_eq]
  simp [hnone]

/-- Combined invariants of the inner `while` loop `splitOneGroup`: it preserves the union
`tempG₁ ∪ tempG₂`, preserves disjointness when `Disjoint tempG₁ tempG₂`, produces a
`d_s`-separated first group, and preserves nonemptiness of `tempG₁`. -/
theorem splitOneGroup_spec {ι : Type*} [LinearOrder ι] (d_s : ℝ) (x : ι → Plane)
    (tempG₁ tempG₂ : Finset ι) :
    (splitOneGroup d_s x tempG₁ tempG₂).1 ∪ (splitOneGroup d_s x tempG₁ tempG₂).2 =
        tempG₁ ∪ tempG₂ ∧
      (Disjoint tempG₁ tempG₂ →
        Disjoint (splitOneGroup d_s x tempG₁ tempG₂).1 (splitOneGroup d_s x tempG₁ tempG₂).2) ∧
      IsSeparatedGroup d_s x (splitOneGroup d_s x tempG₁ tempG₂).1 ∧
      (tempG₁.Nonempty → (splitOneGroup d_s x tempG₁ tempG₂).1.Nonempty) := by
  suffices ∀ n : ℕ, ∀ G₁ G₂ : Finset ι, G₁.card = n →
      (splitOneGroup d_s x G₁ G₂).1 ∪ (splitOneGroup d_s x G₁ G₂).2 = G₁ ∪ G₂ ∧
        (Disjoint G₁ G₂ →
          Disjoint (splitOneGroup d_s x G₁ G₂).1 (splitOneGroup d_s x G₁ G₂).2) ∧
        IsSeparatedGroup d_s x (splitOneGroup d_s x G₁ G₂).1 ∧
        (G₁.Nonempty → (splitOneGroup d_s x G₁ G₂).1.Nonempty) from
    this tempG₁.card tempG₁ tempG₂ rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro G₁ G₂ hcard
      cases hsel : selectClosestViolatingPair d_s x G₁ with
      | none =>
          rw [splitOneGroup_of_eq_none hsel]
          exact ⟨rfl, id, (selectClosestViolatingPair_eq_none_iff d_s x G₁).mp hsel, id⟩
      | some p =>
          rw [splitOneGroup_of_eq_some hsel]
          obtain ⟨hp1, hp2, hlt, -, -⟩ := selectClosestViolatingPair_eq_some_spec hsel
          have hlt_card : (G₁.erase p.1).card < n := hcard ▸ Finset.card_erase_lt_of_mem hp1
          obtain ⟨hU, hD, hS, hNE⟩ :=
            ih (G₁.erase p.1).card hlt_card (G₁.erase p.1) (insert p.1 G₂) rfl
          have hunion_step : G₁.erase p.1 ∪ insert p.1 G₂ = G₁ ∪ G₂ := by
            ext a
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
            by_cases ha : a = p.1
            · subst ha; exact ⟨fun _ ↦ Or.inl hp1, fun _ ↦ Or.inr (Or.inl rfl)⟩
            · simp [ha]
          have hdisj_step : Disjoint G₁ G₂ → Disjoint (G₁.erase p.1) (insert p.1 G₂) := by
            intro hdisj
            rw [Finset.disjoint_left] at hdisj ⊢
            intro a ha₁ ha₂
            rw [Finset.mem_erase] at ha₁
            rcases Finset.mem_insert.mp ha₂ with rfl | ha₂'
            · exact ha₁.1 rfl
            · exact hdisj ha₁.2 ha₂'
          have hne_step : (G₁.erase p.1).Nonempty :=
            ⟨p.2, Finset.mem_erase.mpr ⟨hlt.ne', hp2⟩⟩
          exact ⟨hU.trans hunion_step, fun hd ↦ hD (hdisj_step hd), hS, fun _ ↦ hNE hne_step⟩

private lemma splitOneGroup_empty_eq_of_isSeparatedGroup {ι : Type*} [LinearOrder ι] {d_s : ℝ}
    {x : ι → Plane} {U : Finset ι} (hsep : IsSeparatedGroup d_s x U) :
    splitOneGroup d_s x U ∅ = (U, ∅) :=
  splitOneGroup_of_eq_none ((selectClosestViolatingPair_eq_none_iff d_s x U).mpr hsep)

private lemma mem_foldr_union_iff {ι : Type*} [DecidableEq ι] {a : ι} :
    ∀ groups : List (Finset ι), a ∈ groups.foldr (· ∪ ·) (∅ : Finset ι) ↔ ∃ G ∈ groups, a ∈ G
  | [] => by simp
  | G :: tl => by
      simp only [List.foldr_cons, Finset.mem_union, mem_foldr_union_iff tl, List.mem_cons,
        exists_eq_or_imp]

private lemma subset_foldr_union_of_mem {ι : Type*} [DecidableEq ι] {G : Finset ι}
    {groups : List (Finset ι)} (hG : G ∈ groups) :
    G ⊆ groups.foldr (· ∪ ·) (∅ : Finset ι) :=
  fun _ ha ↦ (mem_foldr_union_iff groups).mpr ⟨G, hG, ha⟩

private lemma length_le_card_foldr_of_nonempty_disjoint {ι : Type*} [DecidableEq ι] :
    ∀ groups : List (Finset ι),
      (∀ G ∈ groups, G.Nonempty) →
      groups.Pairwise Disjoint →
      groups.length ≤ (groups.foldr (· ∪ ·) (∅ : Finset ι)).card
  | [], _, _ => by simp
  | G :: tl, hne, hdisj => by
      rw [List.pairwise_cons] at hdisj
      have hG_pos : 1 ≤ G.card := Finset.card_pos.mpr (hne G List.mem_cons_self)
      have hdisj_union : Disjoint G (tl.foldr (· ∪ ·) (∅ : Finset ι)) := by
        rw [Finset.disjoint_left]
        intro a haG hatl
        obtain ⟨H, hH, haH⟩ := (mem_foldr_union_iff tl).mp hatl
        exact Finset.disjoint_left.mp (hdisj.1 H hH) haG haH
      have ih := length_le_card_foldr_of_nonempty_disjoint tl
        (fun H hH ↦ hne H (List.mem_cons_of_mem G hH)) hdisj.2
      rw [List.length_cons, List.foldr_cons, Finset.card_union_of_disjoint hdisj_union]
      omega

/-- Main correctness of `DivideClosestTargets`: for every finite target set `U`,
`divideClosestTargets d_s x U` forms a valid `d_s`-separated partition of `U` into nonempty,
pairwise-disjoint, `d_s`-separated groups covering `U`. -/
theorem divideClosestTargets_isSeparatedPartition {ι : Type*} [LinearOrder ι] (d_s : ℝ)
    (x : ι → Plane) (U : Finset ι) :
    IsSeparatedPartition d_s x U (divideClosestTargets d_s x U) := by
  suffices ∀ n : ℕ, ∀ S : Finset ι, S.card = n →
      IsSeparatedPartition d_s x S (divideClosestTargets d_s x S) from
    this U.card U rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro S hcard
      rw [divideClosestTargets_eq, isSeparatedPartition_def]
      by_cases hS : S.Nonempty
      · obtain ⟨hU, hD, hSep₁, hNE₁⟩ := splitOneGroup_spec d_s x S ∅
        rw [Finset.union_empty] at hU
        have hdisj_step : Disjoint (splitOneGroup d_s x S ∅).1 (splitOneGroup d_s x S ∅).2 :=
          hD (Finset.disjoint_empty_right S)
        have hne₁ : (splitOneGroup d_s x S ∅).1.Nonempty := hNE₁ hS
        have hcard_sum :
            (splitOneGroup d_s x S ∅).1.card + (splitOneGroup d_s x S ∅).2.card = S.card := by
          rw [← Finset.card_union_of_disjoint hdisj_step, hU]
        have hlt : (splitOneGroup d_s x S ∅).2.card < S.card := by
          have : 0 < (splitOneGroup d_s x S ∅).1.card := Finset.card_pos.mpr hne₁
          omega
        simp only [hS, ↓reduceIte, hlt]
        have ih_tail := ih (splitOneGroup d_s x S ∅).2.card (hcard ▸ hlt)
          (splitOneGroup d_s x S ∅).2 rfl
        rw [isSeparatedPartition_def] at ih_tail
        obtain ⟨hne_tl, hdisj_tl, hfold_tl, hsep_tl⟩ := ih_tail
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro G hG
          rcases List.mem_cons.mp hG with rfl | htl
          · exact hne₁
          · exact hne_tl G htl
        · rw [List.pairwise_cons]
          refine ⟨fun G hG ↦ hdisj_step.mono_right ?_, hdisj_tl⟩
          rw [← hfold_tl]
          exact subset_foldr_union_of_mem hG
        · simp only [List.foldr_cons, hfold_tl, hU]
        · intro G hG
          rcases List.mem_cons.mp hG with rfl | htl
          · exact hSep₁
          · exact hsep_tl G htl
      · have hS_emp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        subst hS_emp
        simp

/-- When `U` is nonempty and already `d_s`-separated, `DivideClosestTargets` places all targets of
`U` in a single shared chorus time slot `[U]`. -/
theorem divideClosestTargets_eq_singleton_of_isSeparatedGroup {ι : Type*} [LinearOrder ι]
    {d_s : ℝ} {x : ι → Plane} {U : Finset ι} (hU : U.Nonempty)
    (hsep : IsSeparatedGroup d_s x U) :
    divideClosestTargets d_s x U = [U] := by
  rw [divideClosestTargets_eq, splitOneGroup_empty_eq_of_isSeparatedGroup hsep]
  have hlt : (∅ : Finset ι).card < U.card := by
    simpa only [Finset.card_empty] using Finset.card_pos.mpr hU
  simp only [hU, hlt, ↓reduceIte]
  rw [divideClosestTargets_eq]
  simp

/-- The number of time slots produced by `divideClosestTargets d_s x U` never exceeds `U.card`. -/
theorem length_divideClosestTargets_le_card {ι : Type*} [LinearOrder ι] (d_s : ℝ)
    (x : ι → Plane) (U : Finset ι) :
    (divideClosestTargets d_s x U).length ≤ U.card := by
  have hpart := divideClosestTargets_isSeparatedPartition d_s x U
  rw [isSeparatedPartition_def] at hpart
  have hle := length_le_card_foldr_of_nonempty_disjoint _ hpart.1 hpart.2.1
  rwa [hpart.2.2.1] at hle

/-- Equivalence between `d_s`-separated target groups and independent vertex sets in the planar
disk graph `SimpleGraph.geometricGraph x d_s`. -/
theorem isSeparatedGroup_iff_isIndepSet_geometricGraph {ι : Type*} (d_s : ℝ) (x : ι → Plane)
    (G : Finset ι) :
    IsSeparatedGroup d_s x G ↔ (SimpleGraph.geometricGraph x d_s).IsIndepSet (G : Set ι) := by
  rw [isSeparatedGroup_iff, SimpleGraph.isIndepSet_iff]
  refine ⟨fun h u hu v hv huv hadj ↦ ?_, fun h u hu v hv huv ↦ ?_⟩
  · rw [SimpleGraph.geometricGraph_adj] at hadj
    exact not_lt_of_ge hadj.2 (h hu hv huv)
  · exact lt_of_not_ge fun hle ↦
      h hu hv huv ((SimpleGraph.geometricGraph_adj x d_s u v).mpr ⟨huv, hle⟩)

private lemma exists_fin_mem_of_isSeparatedPartition_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d_s : ℝ} {x : ι → Plane} {groups : List (Finset ι)}
    (hpart : IsSeparatedPartition d_s x Finset.univ groups) (v : ι) :
    ∃ k : Fin groups.length, v ∈ groups[k] := by
  rw [isSeparatedPartition_def] at hpart
  have hv : v ∈ groups.foldr (· ∪ ·) (∅ : Finset ι) := hpart.2.2.1.symm ▸ Finset.mem_univ v
  obtain ⟨G, hG, hvG⟩ := (mem_foldr_union_iff groups).mp hv
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hG
  exact ⟨k, hvG⟩

/-- Any `d_s`-separated partition `groups` of `Finset.univ` induces a proper vertex coloring of
`SimpleGraph.geometricGraph x d_s` with `groups.length` colors. -/
noncomputable def coloringOfIsSeparatedPartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d_s : ℝ} {x : ι → Plane} {groups : List (Finset ι)}
    (hpart : IsSeparatedPartition d_s x Finset.univ groups) :
    (SimpleGraph.geometricGraph x d_s).Coloring (Fin groups.length) :=
  SimpleGraph.Coloring.mk
    (fun v ↦ Classical.choose (exists_fin_mem_of_isSeparatedPartition_univ hpart v))
    (by
      intro v w hadj heq
      rw [SimpleGraph.geometricGraph_adj] at hadj
      let k := Classical.choose (exists_fin_mem_of_isSeparatedPartition_univ hpart v)
      have hv : v ∈ groups[k] :=
        Classical.choose_spec (exists_fin_mem_of_isSeparatedPartition_univ hpart v)
      have hw : w ∈ groups[k] := by
        have hw' := Classical.choose_spec (exists_fin_mem_of_isSeparatedPartition_univ hpart w)
        rwa [← heq] at hw'
      rw [isSeparatedPartition_def] at hpart
      have hsep : IsSeparatedGroup d_s x groups[k] := hpart.2.2.2 groups[k] (List.get_mem _ _)
      exact not_lt_of_ge hadj.2 (isSeparatedGroup_iff.mp hsep hv hw hadj.1))

/-- Conversely, every proper `k`-coloring of `SimpleGraph.geometricGraph x d_s` induces a
`d_s`-separated partition of `Finset.univ` into at most `k` nonempty groups. -/
theorem exists_isSeparatedPartition_of_coloring {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d_s : ℝ} {x : ι → Plane} {k : ℕ}
    (C : (SimpleGraph.geometricGraph x d_s).Coloring (Fin k)) :
    ∃ groups : List (Finset ι),
      IsSeparatedPartition d_s x Finset.univ groups ∧ groups.length ≤ k := by
  let classFinset : Fin k → Finset ι := fun c ↦ Finset.univ.filter fun v ↦ C v = c
  let raw : List (Finset ι) := (List.finRange k).map classFinset
  let groups : List (Finset ι) := raw.filter fun G ↦ decide G.Nonempty
  refine ⟨groups, ?_, ?_⟩
  · rw [isSeparatedPartition_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro G hG
      exact of_decide_eq_true (List.mem_filter.mp hG).2
    · have hraw_disj : raw.Pairwise Disjoint := by
        rw [List.pairwise_map]
        refine (List.nodup_finRange k).imp fun {c₁ c₂} hne ↦ ?_
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        rw [Finset.mem_filter] at hv₁ hv₂
        exact hne (hv₁.2.symm.trans hv₂.2)
      exact hraw_disj.filter _
    · ext v
      rw [mem_foldr_union_iff]
      simp only [Finset.mem_univ, iff_true]
      refine ⟨classFinset (C v), ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨C v, List.mem_finRange (C v), rfl⟩, ?_⟩
      exact decide_eq_true ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
    · intro G hG
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hG).1
      rw [isSeparatedGroup_iff_isIndepSet_geometricGraph]
      have hset : (classFinset c : Set ι) = C.colorClass c := by
        ext v
        simp [classFinset, SimpleGraph.Coloring.colorClass]
      rw [hset]
      exact C.isIndepSet_colorClass c
  · calc
      groups.length ≤ raw.length := List.length_filter_le _ _
      _ = k := by simp [raw]

/-- Existence of a `d_s`-separated partition of `Finset.univ` into at most `k` groups is
equivalent to `k`-colorability of the disk graph `SimpleGraph.geometricGraph x d_s`. -/
theorem exists_isSeparatedPartition_le_iff_colorable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d_s : ℝ) (x : ι → Plane) (k : ℕ) :
    (∃ groups : List (Finset ι),
      IsSeparatedPartition d_s x Finset.univ groups ∧ groups.length ≤ k) ↔
      (SimpleGraph.geometricGraph x d_s).Colorable k := by
  constructor
  · rintro ⟨groups, hpart, hle⟩
    let C₀ := coloringOfIsSeparatedPartition hpart
    exact ⟨SimpleGraph.recolorOfEmbedding (SimpleGraph.geometricGraph x d_s)
      (Fin.castLEEmb hle) C₀⟩
  · rintro ⟨C⟩
    exact exists_isSeparatedPartition_of_coloring C

/-- The chromatic number of the disk graph `SimpleGraph.geometricGraph x d_s` equals the minimum
number of groups across all `d_s`-separated partitions of `Finset.univ`. -/
theorem chromaticNumber_geometricGraph_eq_iInf_isSeparatedPartition {ι : Type*} [Fintype ι]
    [DecidableEq ι] (d_s : ℝ) (x : ι → Plane) :
    (SimpleGraph.geometricGraph x d_s).chromaticNumber =
      ⨅ (groups : List (Finset ι)) (_ : IsSeparatedPartition d_s x Finset.univ groups),
        (groups.length : ℕ∞) := by
  rw [SimpleGraph.chromaticNumber_eq_biInf]
  apply le_antisymm
  · refine le_iInf₂ fun groups hpart ↦ ?_
    have hcol :
        groups.length ∈ Set.ofPred (SimpleGraph.geometricGraph x d_s).Colorable :=
      ⟨coloringOfIsSeparatedPartition hpart⟩
    exact iInf₂_le groups.length hcol
  · refine le_iInf₂ fun k hk ↦ ?_
    obtain ⟨groups, hpart, hle⟩ := (exists_isSeparatedPartition_le_iff_colorable d_s x k).mpr hk
    exact iInf₂_le_of_le groups hpart (Nat.cast_le.mpr hle)

/-- Full schedule specification of Location-Based Time-Slot Assignment (`lbtaSchedule`):
`lbtaSchedule d_s x known unknown` partitions `known ∪ unknown` into nonempty pairwise-disjoint
`d_s`-separated time slots, where `divideClosestTargets` schedules `known` and every unknown
target `u ∈ unknown \ known` receives an exclusive singleton slot `{u}`. -/
theorem lbtaSchedule_partition_spec {ι : Type*} [LinearOrder ι] (d_s : ℝ) (x : ι → Plane)
    (known unknown : Finset ι) :
    IsSeparatedPartition d_s x (known ∪ unknown) (lbtaSchedule d_s x known unknown) ∧
      (∀ G ∈ divideClosestTargets d_s x known, IsSeparatedGroup d_s x G) ∧
      ∀ u ∈ unknown \ known, ({u} : Finset ι) ∈ lbtaSchedule d_s x known unknown := by
  have hknown := divideClosestTargets_isSeparatedPartition d_s x known
  rw [isSeparatedPartition_def] at hknown
  obtain ⟨hne_k, hdisj_k, hfold_k, hsep_k⟩ := hknown
  set unkList := ((unknown \ known).sort (· ≤ ·)).map fun u ↦ ({u} : Finset ι)
  have hmem_unkList : ∀ G : Finset ι, G ∈ unkList ↔ ∃ u ∈ unknown \ known, G = {u} := by
    intro G
    simp [unkList, eq_comm]
  have hfold_unk : unkList.foldr (· ∪ ·) (∅ : Finset ι) = unknown \ known := by
    ext a
    rw [mem_foldr_union_iff]
    constructor
    · rintro ⟨G, hG, ha⟩
      obtain ⟨u, hu, rfl⟩ := (hmem_unkList G).mp hG
      rw [Finset.mem_singleton] at ha
      exact ha ▸ hu
    · intro ha
      exact ⟨{a}, (hmem_unkList {a}).mpr ⟨a, ha, rfl⟩, Finset.mem_singleton_self a⟩
  have hdisj_unk : unkList.Pairwise Disjoint := by
    rw [List.pairwise_map]
    refine ((unknown \ known).sort_nodup (· ≤ ·)).imp fun {u v} huv ↦ ?_
    exact Finset.disjoint_singleton.mpr huv
  refine ⟨?_, hsep_k, fun u hu ↦ ?_⟩
  · rw [lbtaSchedule_def, isSeparatedPartition_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro G hG
      rcases List.mem_append.mp hG with hk | hu
      · exact hne_k G hk
      · obtain ⟨u, -, rfl⟩ := (hmem_unkList G).mp hu
        exact Finset.singleton_nonempty u
    · rw [List.pairwise_append]
      refine ⟨hdisj_k, hdisj_unk, fun G hG H hH ↦ ?_⟩
      obtain ⟨u, hu, rfl⟩ := (hmem_unkList H).mp hH
      rw [Finset.disjoint_singleton_right]
      have hG_sub : G ⊆ known := hfold_k ▸ subset_foldr_union_of_mem hG
      exact fun huG ↦ (Finset.mem_sdiff.mp hu).2 (hG_sub huG)
    · rw [List.foldr_append]
      have hfold_both :
          (divideClosestTargets d_s x known).foldr (· ∪ ·)
              (unkList.foldr (· ∪ ·) (∅ : Finset ι)) =
            (divideClosestTargets d_s x known).foldr (· ∪ ·) (∅ : Finset ι) ∪
              unkList.foldr (· ∪ ·) (∅ : Finset ι) := by
        ext a
        simp only [Finset.mem_union]
        induction (divideClosestTargets d_s x known) with
        | nil => simp
        | cons hd tl ih =>
            simp only [List.foldr_cons, Finset.mem_union, ih]
            tauto
      rw [hfold_both, hfold_k, hfold_unk, Finset.union_sdiff_self_eq_union]
    · intro G hG
      rcases List.mem_append.mp hG with hk | hu
      · exact hsep_k G hk
      · obtain ⟨u, -, rfl⟩ := (hmem_unkList G).mp hu
        rw [isSeparatedGroup_iff, Finset.coe_singleton]
        exact Set.pairwise_singleton u _
  · rw [lbtaSchedule_def]
    exact List.mem_append_right _ ((hmem_unkList {u}).mpr ⟨u, hu, rfl⟩)

/-- At initialization (`known = ∅`), `lbtaSchedule` assigns `unknown.card` exclusive time slots,
one per target. -/
@[simp]
theorem length_lbtaSchedule_empty_known {ι : Type*} [LinearOrder ι] (d_s : ℝ) (x : ι → Plane)
    (unknown : Finset ι) :
    (lbtaSchedule d_s x ∅ unknown).length = unknown.card := by
  have hempty : divideClosestTargets d_s x (∅ : Finset ι) = [] := by
    rw [divideClosestTargets_eq]
    simp
  rw [lbtaSchedule_def, hempty, List.nil_append, List.length_map, Finset.sdiff_empty,
    Finset.length_sort]

/-- In online steady state (`unknown = ∅`) when `known` is nonempty and `d_s`-separated,
`lbtaSchedule` schedules all `known` targets into a single shared chorus time slot `[known]`. -/
theorem lbtaSchedule_online_single_slot {ι : Type*} [LinearOrder ι] {d_s : ℝ} {x : ι → Plane}
    {known : Finset ι} (hknown : known.Nonempty) (hsep : IsSeparatedGroup d_s x known) :
    lbtaSchedule d_s x known ∅ = [known] ∧ (lbtaSchedule d_s x known ∅).length = 1 := by
  have hsched : lbtaSchedule d_s x known ∅ = [known] := by
    rw [lbtaSchedule_def, divideClosestTargets_eq_singleton_of_isSeparatedGroup hknown hsep,
      Finset.empty_sdiff, Finset.sort_empty, List.map_nil, List.append_nil]
  exact ⟨hsched, by rw [hsched]; rfl⟩

/-- Upper bound on the total number of LBTA time slots: at most `(known ∪ unknown).card`. -/
theorem length_lbtaSchedule_le_card_union {ι : Type*} [LinearOrder ι] (d_s : ℝ) (x : ι → Plane)
    (known unknown : Finset ι) :
    (lbtaSchedule d_s x known unknown).length ≤ (known ∪ unknown).card := by
  have hpart := (lbtaSchedule_partition_spec d_s x known unknown).1
  rw [isSeparatedPartition_def] at hpart
  have hle := length_le_card_foldr_of_nonempty_disjoint _ hpart.1 hpart.2.1
  rwa [hpart.2.2.1] at hle

section ScheduledPoissonCoverage

open MeasureTheory
open scoped ENNReal NNReal

/-- Finite set of planar positions `{pos b | b ∈ G}` occupied by a finite group `G` of targets. -/
noncomputable def groupPositions {ι : Type*} (pos : ι → Plane) (G : Finset ι) : Finset Plane := by
  classical
  exact G.image pos

@[simp]
theorem mem_groupPositions_iff {ι : Type*} {pos : ι → Plane} {G : Finset ι} {x : Plane} :
    x ∈ groupPositions pos G ↔ ∃ b ∈ G, pos b = x := by
  classical
  change x ∈ G.image pos ↔ ∃ b ∈ G, pos b = x
  exact Finset.mem_image

private lemma dist_groupPositions_ge_of_isSeparatedGroup {ι : Type*} {d_s : ℝ}
    {pos : ι → Plane} {G : Finset ι} (hsep : IsSeparatedGroup d_s pos G) {a : ι} (ha : a ∈ G) :
    ∀ x_s ∈ groupPositions pos G, x_s ≠ pos a → d_s ≤ dist (pos a) x_s := by
  intro x_s hx_s hne
  obtain ⟨b, hb, rfl⟩ := mem_groupPositions_iff.mp hx_s
  have hba : b ≠ a := fun h ↦ hne (congrArg pos h)
  exact ((isSeparatedGroup_iff.mp hsep) ha hb hba.symm).le

/-- Every concurrent group `G ∈ divideClosestTargets d_s pos U` produced by greedy target
splitting guarantees at least `repairedThreeReceiverLowerBound lam d_s` probability of observing
three or more Poisson-distributed receivers in the TOA detectable region of each target `a ∈ G`
whenever `0 ≤ d_s ≤ 2 * r`. -/
theorem divideClosestTargets_group_tdr_prob_ge {ι Ω : Type*} [LinearOrder ι] [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure Plane} {lam : ℝ≥0} {r ω d_s : ℝ}
    {pos : ι → Plane} {U G : Finset ι} {a : ι}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((lam : ℝ≥0∞) • (volume : Measure Plane)))
    (hd : 0 ≤ d_s) (hdr : d_s ≤ 2 * r)
    (hG : G ∈ divideClosestTargets d_s pos U) (ha : a ∈ G) :
    repairedThreeReceiverLowerBound (lam : ℝ) d_s ≤
      P.real {ω₀ | 3 ≤ N ω₀ (toaDetectableRegion r ω (pos a) (groupPositions pos G))} := by
  have hpart := divideClosestTargets_isSeparatedPartition d_s pos U
  rw [isSeparatedPartition_def] at hpart
  exact repairedThreeReceiverLowerBound_le_prob_tdr hN hd hdr
    (dist_groupPositions_ge_of_isSeparatedGroup (hpart.2.2.2 G hG) ha)

/-- Every time slot `G ∈ lbtaSchedule d_s pos known unknown` (whether a concurrent `d_s`-separated
chorus group or an exclusive singleton slot for an unknown target) guarantees at least
`repairedThreeReceiverLowerBound lam d_s` probability of observing three or more
Poisson-distributed receivers in the TOA detectable region of each target `a ∈ G` whenever
`0 ≤ d_s ≤ 2 * r`. -/
theorem lbtaSchedule_slot_tdr_prob_ge {ι Ω : Type*} [LinearOrder ι] [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure Plane} {lam : ℝ≥0} {r ω d_s : ℝ}
    {pos : ι → Plane} {known unknown G : Finset ι} {a : ι}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((lam : ℝ≥0∞) • (volume : Measure Plane)))
    (hd : 0 ≤ d_s) (hdr : d_s ≤ 2 * r)
    (hG : G ∈ lbtaSchedule d_s pos known unknown) (ha : a ∈ G) :
    repairedThreeReceiverLowerBound (lam : ℝ) d_s ≤
      P.real {ω₀ | 3 ≤ N ω₀ (toaDetectableRegion r ω (pos a) (groupPositions pos G))} := by
  have hpart := (lbtaSchedule_partition_spec d_s pos known unknown).1
  rw [isSeparatedPartition_def] at hpart
  exact repairedThreeReceiverLowerBound_le_prob_tdr hN hd hdr
    (dist_groupPositions_ge_of_isSeparatedGroup (hpart.2.2.2 G hG) ha)

end ScheduledPoissonCoverage

/-! ### Joint Intended-Domain Non-Vacuity Realization -/

/-- Concrete ultrasound tracking and LBTA scheduling realization on planar Cricket-scale
parameters (`d_s = 2`, `v_e = 1 / 2`): three non-collinear receivers recover target positions
with zero self-consistency residual, historical consistency retains displaced target ranges, the
Probabilistic Particle Filter selects the maximum-likelihood updated position under strictly
positive unimodal velocity and acceleration densities, and LBTA schedules three known targets
(two conflicting at distance `1 ≤ 2` and one separated at distance `≥ 3 > 2`) plus a fourth
unknown target into three nonempty disjoint slots (`[{1, 2}, {0}, {3}]`). -/
theorem exists_chorus_tracking_and_scheduling_scenario :
    ∃ (r₁ r₂ r₃ x_prev x_curr : Plane) (v_e d_s : ℝ) (p_v p_a : ℝ → ℝ)
      (tracks : List ParticleTrack) (candidates : List Plane)
      (pos : Fin 4 → Plane),
      0 < v_e ∧ 0 < d_s ∧
      (∀ z : ℝ, 0 < p_v z) ∧ (∀ z : ℝ, 0 < p_a z) ∧
      ¬Collinear ℝ ({r₁, r₂, r₃} : Set Plane) ∧
      dist x_curr x_prev ≤ v_e ∧
      IsHistoricallyConsistent v_e r₁ x_prev (dist r₁ x_curr) ∧
      trilaterateThreeAnchors r₁ r₂ r₃
        (dist x_curr r₁) (dist x_curr r₂) (dist x_curr r₃) = x_curr ∧
      selfConsistencyResidual
        [(r₁, dist x_curr r₁), (r₂, dist x_curr r₂), (r₃, dist x_curr r₃)] x_curr = 0 ∧
      (updateTargetParticleFilter 2 p_v p_a tracks candidates).2 = some x_curr ∧
      divideClosestTargets d_s pos ({0, 1, 2} : Finset (Fin 4)) = [{1, 2}, {0}] ∧
      (lbtaSchedule d_s pos ({0, 1, 2} : Finset (Fin 4)) ({3} : Finset (Fin 4))).length = 3 ∧
      IsSeparatedPartition d_s pos (Finset.univ : Finset (Fin 4))
        (lbtaSchedule d_s pos ({0, 1, 2} : Finset (Fin 4)) ({3} : Finset (Fin 4))) := by
  let r₁ : Plane := planarPoint 0 0
  let r₂ : Plane := planarPoint 3 0
  let r₃ : Plane := planarPoint 0 3
  let x_prev : Plane := planarPoint 1 1
  let x_curr : Plane := planarPoint 1 (5 / 4)
  let x_alt : Plane := planarPoint 3 1
  let v_e : ℝ := 1 / 2
  let d_s : ℝ := 2
  let p_v : ℝ → ℝ := fun v ↦ (1 + v ^ 2)⁻¹
  let p_a : ℝ → ℝ := fun a ↦ (1 + a ^ 2)⁻¹
  let trk₀ : ParticleTrack := ⟨[x_prev], x_prev, 1 / 4⟩
  let pos : Fin 4 → Plane :=
    ![planarPoint 0 0, planarPoint 1 0, planarPoint 4 0, planarPoint 0 5]
  have hcross : planarCross (r₂ - r₁) (r₃ - r₁) ≠ 0 := by
    rw [planarCross_def]
    simp [r₁, r₂, r₃]
  have hnc : ¬Collinear ℝ ({r₁, r₂, r₃} : Set Plane) :=
    (planarCross_ne_zero_iff_not_collinear r₁ r₂ r₃).mp hcross
  have hdist_move : dist x_curr x_prev = 1 / 4 := by
    rw [dist_planarPoint, show (1 - 1 : ℝ) ^ 2 + (5 / 4 - 1) ^ 2 = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  have hdist_alt : dist x_alt x_prev = 2 := by
    rw [dist_planarPoint, show (3 - 1 : ℝ) ^ 2 + (1 - 1) ^ 2 = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  have hmove : dist x_curr x_prev ≤ v_e := by
    rw [hdist_move]
    norm_num [v_e]
  have hrec := trilaterateThreeAnchors_exact_recovery (x_true := x_curr) hnc
  have hpf_snd :
      (updateTargetParticleFilter 2 p_v p_a [trk₀] [x_curr, x_alt]).2 = some x_curr := by
    obtain ⟨trk, htrk, x_best, hx_best, -, hsnd, hmax⟩ :=
      updateTargetParticleFilter_maximizes_likelihood (l := 2) (by decide) p_v p_a
        (tracks := [trk₀]) (by simp) (candidates := [x_curr, x_alt]) (by simp)
    rw [List.mem_singleton] at htrk
    subst htrk
    have hlik_curr : particleLikelihood p_v p_a trk₀ x_curr = 16 / 17 := by
      rw [particleLikelihood_def, particleVelocity_apply, particleAcceleration_apply, hdist_move]
      norm_num [p_v, p_a, trk₀]
    have hlik_alt : particleLikelihood p_v p_a trk₀ x_alt = 16 / 325 := by
      rw [particleLikelihood_def, particleVelocity_apply, particleAcceleration_apply, hdist_alt]
      norm_num [p_v, p_a, trk₀]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_best
    rcases hx_best with rfl | rfl
    · exact hsnd
    · exfalso
      have hle := hmax trk₀ (by simp) x_curr (by simp)
      rw [hlik_curr, hlik_alt] at hle
      norm_num at hle
  have hd01 : dist (pos 0) (pos 1) = 1 := by
    change dist (planarPoint 0 0) (planarPoint 1 0) = 1
    rw [dist_planarPoint, show (0 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 = (1 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  have hd02 : dist (pos 0) (pos 2) = 4 := by
    change dist (planarPoint 0 0) (planarPoint 4 0) = 4
    rw [dist_planarPoint, show (0 - 4 : ℝ) ^ 2 + (0 - 0) ^ 2 = (4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  have hd12 : dist (pos 1) (pos 2) = 3 := by
    change dist (planarPoint 1 0) (planarPoint 4 0) = 3
    rw [dist_planarPoint, show (1 - 4 : ℝ) ^ 2 + (0 - 0) ^ 2 = (3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  have hsep12 : IsSeparatedGroup d_s pos ({1, 2} : Finset (Fin 4)) := by
    rw [isSeparatedGroup_iff]
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · rw [hd12]; norm_num [d_s]
    · rw [dist_comm, hd12]; norm_num [d_s]
    · exact absurd rfl hij
  have hnot_sep012 : ¬IsSeparatedGroup d_s pos ({0, 1, 2} : Finset (Fin 4)) := by
    rw [isSeparatedGroup_iff]
    intro h
    have h01 : d_s < dist (pos 0) (pos 1) :=
      h (by simp : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)))
        (by simp : (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))) (by decide)
    rw [hd01] at h01
    norm_num [d_s] at h01
  have hsplit :
      splitOneGroup d_s pos ({0, 1, 2} : Finset (Fin 4)) ∅ = ({1, 2}, {0}) := by
    cases hsel : selectClosestViolatingPair d_s pos ({0, 1, 2} : Finset (Fin 4)) with
    | none =>
        exact absurd ((selectClosestViolatingPair_eq_none_iff d_s pos _).mp hsel) hnot_sep012
    | some p =>
        rw [splitOneGroup_of_eq_some hsel]
        obtain ⟨hp1, hp2, hlt, hle, -⟩ := selectClosestViolatingPair_eq_some_spec hsel
        have hp1_zero : p.1 = 0 := by
          rcases p with ⟨i, j⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
          rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with rfl | rfl | rfl
          · exact absurd hlt (lt_irrefl _)
          · rfl
          · rfl
          · exact absurd hlt (by decide)
          · exact absurd hlt (lt_irrefl _)
          · exfalso; rw [hd12] at hle; norm_num [d_s] at hle
          · exact absurd hlt (by decide)
          · exact absurd hlt (by decide)
          · exact absurd hlt (lt_irrefl _)
        have herase : ({0, 1, 2} : Finset (Fin 4)).erase p.1 = {1, 2} := by rw [hp1_zero]; decide
        have hins : insert p.1 (∅ : Finset (Fin 4)) = {0} := by rw [hp1_zero]; decide
        rw [herase, hins,
          splitOneGroup_of_eq_none ((selectClosestViolatingPair_eq_none_iff d_s pos _).mpr hsep12)]
  have hdiv : divideClosestTargets d_s pos ({0, 1, 2} : Finset (Fin 4)) = [{1, 2}, {0}] := by
    rw [divideClosestTargets_eq, hsplit]
    have hne012 : ({0, 1, 2} : Finset (Fin 4)).Nonempty := ⟨0, by decide⟩
    have hlt_card : ({0} : Finset (Fin 4)).card < ({0, 1, 2} : Finset (Fin 4)).card := by decide
    simp only [hne012, hlt_card, ↓reduceIte]
    have hsep0 : IsSeparatedGroup d_s pos ({0} : Finset (Fin 4)) := by
      rw [isSeparatedGroup_iff, Finset.coe_singleton]
      exact Set.pairwise_singleton 0 _
    rw [divideClosestTargets_eq_singleton_of_isSeparatedGroup ⟨0, by decide⟩ hsep0]
  have hlbta_len :
      (lbtaSchedule d_s pos ({0, 1, 2} : Finset (Fin 4)) ({3} : Finset (Fin 4))).length = 3 := by
    rw [lbtaSchedule_def, hdiv, List.length_append, List.length_map, Finset.length_sort]
    have hsdiff : (({3} : Finset (Fin 4)) \ {0, 1, 2}).card = 1 := by decide
    rw [hsdiff]
    rfl
  have huniv :
      ({0, 1, 2} : Finset (Fin 4)) ∪ ({3} : Finset (Fin 4)) = (Finset.univ : Finset (Fin 4)) := by
    decide
  refine ⟨r₁, r₂, r₃, x_prev, x_curr, v_e, d_s, p_v, p_a, [trk₀], [x_curr, x_alt], pos,
    by norm_num [v_e], by norm_num [d_s], fun z ↦ by positivity, fun z ↦ by positivity,
    hnc, hmove, isHistoricallyConsistent_of_dist_le hmove, hrec.1,
    (hrec.2.2 x_curr).mpr rfl, hpf_snd, hdiv, hlbta_len, ?_⟩
  rw [← huniv]
  exact (lbtaSchedule_partition_spec d_s pos {0, 1, 2} {3}).1

end Papers.arxiv_1312_5138
