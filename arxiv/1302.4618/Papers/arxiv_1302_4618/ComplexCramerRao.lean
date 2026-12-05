module

public import Papers.arxiv_1302_4618.RealCramerRao

import Mathlib.Algebra.Order.Star.Real

/-!
# Complex Phase-Retrieval Cramér–Rao Bound, Unbiasedness Impossibility, and Local Repair

Formalization of the complex Fisher-information Cramér–Rao analysis for noisy phase retrieval
(`arXiv:1302.4618`, Section 3.2), proved under standard Lean axioms:

- Canonical complex phase normalization `complexNormalizedParam` and parameter domain
  `complexNormalizedParamSet M`, showing that its ambient interior in `ℝ^{2M}` is empty
  (`interior_complexNormalizedParamSet_eq_empty`,
  `interior_complexNormalizedParam_nonzero_eq_empty`)
  while its relative interior inside `{θ | θ_{2M-1} = 0}` is nonempty and equals
  `complexParamRelInterior M` (`interior_preimage_complexNormalizedParamSet_eq`).
- Positive definiteness of the `(2M - 1) × (2M - 1)` reduced Fisher information matrix
  `reducedFisherInfoComplex` on `complexParamRelInterior M` whenever `intensityQuotientComplex Φ`
  is injective (`posDef_reducedFisherInfoComplex`).
- Verification that the `(2M) × (2M)` score cross-moment matrix `complexScoreCrossMatrix`
  has vanishing `(2M - 1)`-th row and never equals `1` when `est` and `θ` lie in
  `complexNormalizedParamSet M` (`complex_score_cross_matrix_last_row_eq_zero`,
  `complex_score_cross_matrix_ne_one`), while the `(2M - 1) × (2M - 1)` reduced block equals `1`
  under first-order local unbiasedness (`complex_score_cross_reduced_eq_one`).
- Exact unbiasedness impossibility
  (`not_exists_unbiased_complex_estimator_with_finite_second_moment`,
  `not_exists_unbiased_complex_estimator_on_normalizedSet`): no measurable estimator with finite
  second moment at `θ₀ ∈ complexParamRelInterior M` can be unbiased on `complexParamRelInterior M`
  or `complexNormalizedParamSet M`.
- First-order local repair `IsLocallyFirstOrderUnbiasedComplex` and the non-vacuous complex
  Cramér–Rao covariance and trace-MSE bounds
  (`reducedEstimatorCovComplex_sub_inv_of_locallyFirstOrderUnbiased`,
  `complex_cramer_rao_phase_retrieval_of_locallyFirstOrderUnbiased`,
  `mse_ge_trace_reducedFisherInfoComplex_inv_of_locallyFirstOrderUnbiased`). (Concrete equality-
  achieving and bounded `complexParamRelInterior`-valued witnesses live in
  `Papers.«arxiv-1302.4618».ComplexCramerRaoWitnesses`.)

## Main declarations

* `Papers.«arxiv-1302.4618».complexNormalizedParam`,
  `Papers.«arxiv-1302.4618».complexNormalizedParamSet`,
  `Papers.«arxiv-1302.4618».complexNormalizedParam_last_eq_zero`,
  `Papers.«arxiv-1302.4618».complexNormalizedParam_mid_nonneg`,
  `Papers.«arxiv-1302.4618».interior_complexNormalizedParamSet_eq_empty`,
  `Papers.«arxiv-1302.4618».interior_complexNormalizedParam_nonzero_eq_empty`,
  `Papers.«arxiv-1302.4618».complexParamRelInterior`,
  `Papers.«arxiv-1302.4618».mem_complexParamRelInterior_iff`,
  `Papers.«arxiv-1302.4618».complexParamRelInterior_subset_complexNormalizedParamSet`,
  `Papers.«arxiv-1302.4618».complexParamRelInterior_nonempty`,
  `Papers.«arxiv-1302.4618».interior_preimage_complexNormalizedParamSet_eq`,
  `Papers.«arxiv-1302.4618».add_single_mem_complexNormalizedParamSet`.
* `Papers.«arxiv-1302.4618».reducedFisherInfoComplex`,
  `Papers.«arxiv-1302.4618».reducedEstimatorCovComplex`,
  `Papers.«arxiv-1302.4618».posDef_reducedFisherInfoComplex`,
  `Papers.«arxiv-1302.4618».IsUnbiasedComplexEstimator`,
  `Papers.«arxiv-1302.4618».estimatorCovComplex`,
  `Papers.«arxiv-1302.4618».IsLocallyFirstOrderUnbiasedComplex`,
  `Papers.«arxiv-1302.4618».isLocallyFirstOrderUnbiasedComplex_of_rel_ball`,
  `Papers.«arxiv-1302.4618».isLocallyFirstOrderUnbiasedComplex_of_normalizedSet`,
  `Papers.«arxiv-1302.4618».reducedEstimatorCovComplex_sub_inv_of_locallyFirstOrderUnbiased`,
  `Papers.«arxiv-1302.4618».complex_cramer_rao_phase_retrieval_of_locallyFirstOrderUnbiased`,
  `Papers.«arxiv-1302.4618».complex_cramer_rao_phase_retrieval`,
  `Papers.«arxiv-1302.4618».reducedEstimatorCovComplex_trace`,
  `Papers.«arxiv-1302.4618».mse_ge_trace_reducedFisherInfoComplex_inv_of_locallyFirstOrderUnbiased`,
  `Papers.«arxiv-1302.4618».mse_ge_trace_reducedFisherInfoComplex_inv`.
* `Papers.«arxiv-1302.4618».complexScoreCrossMatrix`,
  `Papers.«arxiv-1302.4618».complex_score_cross_matrix_last_row_eq_zero`,
  `Papers.«arxiv-1302.4618».complex_score_cross_matrix_ne_one`,
  `Papers.«arxiv-1302.4618».complex_score_cross_reduced_eq_one`,
  `Papers.«arxiv-1302.4618».not_exists_unbiased_complex_estimator_with_finite_second_moment`,
  `Papers.«arxiv-1302.4618».not_exists_unbiased_complex_estimator_on_normalizedSet`.

## Source correspondence

* `stability_acha_2013_10_11_mixon.tex`:
  Section 3.2 (L1355–1469, `\label{lemma.J is invertible}` and
  `\label{thm.complex random stability}`).
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Matrix Topology NNReal

namespace Papers.arxiv_1302_4618

/-! ### Complex Parameter Space, Empty Ambient Interior, and Relative Interior -/

section ComplexNormalizedDomain

/-- Canonical complex phase normalization: maps `0` to `0`, and `x ≠ 0` to `x` divided by the
phase `x_k / ‖x_k‖` of its last nonzero coordinate, stacked as a `2M`-dimensional real vector. -/
def complexNormalizedParam {M : ℕ} (x : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℝ (Fin (2 * M)) :=
  if hx : (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0).Nonempty then
    let k := (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0).max' hx
    realImagStack M (((‖x k‖ : ℂ) / x k) • x)
  else 0

/-- Definitional unfolding of `complexNormalizedParam`. -/
theorem complexNormalizedParam_def {M : ℕ} (x : EuclideanSpace ℂ (Fin M)) :
    complexNormalizedParam x =
      if hx : (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0).Nonempty then
        let k := (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0).max' hx
        realImagStack M (((‖x k‖ : ℂ) / x k) • x)
      else 0 := by rfl

/-- Parameter set `Ω ⊆ ℝ^{2M}` of phase-normalized vectors `complexNormalizedParam x`. -/
def complexNormalizedParamSet (M : ℕ) : Set (EuclideanSpace ℝ (Fin (2 * M))) :=
  Set.range complexNormalizedParam

/-- Definitional unfolding of `complexNormalizedParamSet`. -/
theorem complexNormalizedParamSet_def (M : ℕ) :
    complexNormalizedParamSet M = Set.range complexNormalizedParam := by rfl

private lemma fin_last_cast_natAdd {M : ℕ} (hM : 1 ≤ M) :
    (⟨2 * M - 1, by omega⟩ : Fin (2 * M)) =
      Fin.cast (two_mul M).symm (Fin.natAdd M ⟨M - 1, by omega⟩) := by
  ext; simp; omega

private lemma fin_mid_cast_castAdd {M : ℕ} (hM : 1 ≤ M) :
    (⟨M - 1, by omega⟩ : Fin (2 * M)) =
      Fin.cast (two_mul M).symm (Fin.castAdd M ⟨M - 1, by omega⟩) := by
  ext; simp

/-- For `1 ≤ M`, every `θ ∈ complexNormalizedParamSet M` has vanishing last coordinate. -/
theorem complexNormalizedParam_last_eq_zero {M : ℕ} (hM : 1 ≤ M) (x : EuclideanSpace ℂ (Fin M)) :
    complexNormalizedParam x ⟨2 * M - 1, by omega⟩ = 0 := by
  rw [complexNormalizedParam_def]; split_ifs with hx
  · rw [fin_last_cast_natAdd hM, realImagStack_apply_natAdd]
    let k := (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0).max' hx
    by_cases hk : k = ⟨M - 1, by omega⟩
    · have hxk : x k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hx)).2
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [← hk, div_mul_cancel₀ _ hxk, Complex.ofReal_im]
    · simp [eq_zero_of_max_lt hM x hx hk]
  · simp

/-- For `1 ≤ M`, every `θ ∈ complexNormalizedParamSet M` has nonnegative `(M - 1)`-th coordinate. -/
theorem complexNormalizedParam_mid_nonneg {M : ℕ} (hM : 1 ≤ M) (x : EuclideanSpace ℂ (Fin M)) :
    0 ≤ complexNormalizedParam x ⟨M - 1, by omega⟩ := by
  rw [complexNormalizedParam_def]; split_ifs with hx
  · rw [fin_mid_cast_castAdd hM, realImagStack_apply_castAdd]
    let k := (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0).max' hx
    by_cases hk : k = ⟨M - 1, by omega⟩
    · have hxk : x k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hx)).2
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [← hk, div_mul_cancel₀ _ hxk, Complex.ofReal_re]
      exact norm_nonneg _
    · simp [eq_zero_of_max_lt hM x hx hk]
  · simp

/-- For `1 ≤ M`, the ambient interior of `complexNormalizedParamSet M` in `ℝ^{2M}` is empty. -/
theorem interior_complexNormalizedParamSet_eq_empty {M : ℕ} (hM : 1 ≤ M) :
    interior (complexNormalizedParamSet M) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro θ hθ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hθ)
  have hθ0 : θ ⟨2 * M - 1, by omega⟩ = 0 := by
    obtain ⟨x, rfl⟩ := interior_subset hθ; exact complexNormalizedParam_last_eq_zero hM x
  let w := θ + (r / 2) • EuclideanSpace.single (⟨2 * M - 1, by omega⟩ : Fin (2 * M)) 1
  have hw_ball : w ∈ Metric.ball θ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity),
      show ‖EuclideanSpace.single (⟨2 * M - 1, by omega⟩ : Fin (2 * M)) (1 : ℝ)‖ = 1 by simp,
      mul_one]
    linarith
  obtain ⟨y, hy⟩ := hball hw_ball
  have hw0 : w ⟨2 * M - 1, by omega⟩ = 0 := by
    rw [← hy]; exact complexNormalizedParam_last_eq_zero hM y
  dsimp [w] at hw0; simp [hθ0] at hw0; linarith

/-- Excluding `0` from `complexNormalizedParamSet M` still yields empty ambient interior. -/
theorem interior_complexNormalizedParam_nonzero_eq_empty {M : ℕ} (hM : 1 ≤ M) :
    interior {θ | ∃ x : EuclideanSpace ℂ (Fin M), x ≠ 0 ∧ complexNormalizedParam x = θ} = ∅ := by
  refine Set.eq_empty_of_subset (interior_mono ?_) (interior_complexNormalizedParamSet_eq_empty hM)
  rintro θ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩

/-- Relative interior `{θ | 1 ≤ M → 0 < θ_{M-1} ∧ θ_{2M-1} = 0}` of `complexNormalizedParamSet M`
inside `{θ | θ_{2M-1} = 0}`. -/
def complexParamRelInterior (M : ℕ) : Set (EuclideanSpace ℝ (Fin (2 * M))) :=
  {θ | ∀ hM : 1 ≤ M, 0 < θ ⟨M - 1, by omega⟩ ∧ θ ⟨2 * M - 1, by omega⟩ = 0}

/-- Definitional unfolding of `complexParamRelInterior`. -/
theorem complexParamRelInterior_def (M : ℕ) :
    complexParamRelInterior M =
      {θ | ∀ hM : 1 ≤ M, 0 < θ ⟨M - 1, by omega⟩ ∧ θ ⟨2 * M - 1, by omega⟩ = 0} := by rfl

/-- Membership characterization for `complexParamRelInterior`. -/
@[simp, grind =]
theorem mem_complexParamRelInterior_iff {M : ℕ} {θ : EuclideanSpace ℝ (Fin (2 * M))} :
    θ ∈ complexParamRelInterior M ↔
      ∀ hM : 1 ≤ M, 0 < θ ⟨M - 1, by omega⟩ ∧ θ ⟨2 * M - 1, by omega⟩ = 0 := by rfl

/-- `complexParamRelInterior M` is contained in `complexNormalizedParamSet M`. -/
theorem complexParamRelInterior_subset_complexNormalizedParamSet (M : ℕ) :
    complexParamRelInterior M ⊆ complexNormalizedParamSet M := by
  intro θ hθ; rw [complexNormalizedParamSet_def]
  by_cases hM : 1 ≤ M
  · obtain ⟨hpos, hlast⟩ := hθ hM
    let z : EuclideanSpace ℂ (Fin M) := (realImagStack M).symm θ
    refine ⟨z, ?_⟩
    have hz_last : z ⟨M - 1, by omega⟩ = ⟨θ ⟨M - 1, by omega⟩, 0⟩ := by
      dsimp [z]
      rw [realImagStack_symm_apply, ← fin_mid_cast_castAdd hM, ← fin_last_cast_natAdd hM, hlast]
    have hz_ne : z ⟨M - 1, by omega⟩ ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; rw [hz_last] at hre; simp at hre; linarith
    have hne : (Finset.univ.filter fun m : Fin M ↦ z m ≠ 0).Nonempty :=
      ⟨⟨M - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ne⟩⟩
    have hmax : (Finset.univ.filter fun m : Fin M ↦ z m ≠ 0).max' hne = ⟨M - 1, by omega⟩ :=
      le_antisymm (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt
        ((Finset.univ.filter _).max' hne).isLt))
        (Finset.le_max' (Finset.univ.filter fun m : Fin M ↦ z m ≠ 0) ⟨M - 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ne⟩))
    have hnorm : (‖z ⟨M - 1, by omega⟩‖ : ℂ) = z ⟨M - 1, by omega⟩ :=
      Complex.ext (by simp [hz_last, Complex.norm_def, Complex.normSq_apply, hpos.le])
        (by simp [hz_last])
    rw [complexNormalizedParam_def]; split_ifs; dsimp only
    rw [hmax, hnorm, div_self hz_ne, one_smul]; exact (realImagStack M).apply_symm_apply θ
  · have hM0 : M = 0 := by omega
    subst hM0; exact ⟨0, by ext k; exact Fin.elim0 k⟩

/-- For every `M`, `complexParamRelInterior M` is nonempty. -/
theorem complexParamRelInterior_nonempty (M : ℕ) : (complexParamRelInterior M).Nonempty := by
  by_cases hM : 1 ≤ M
  · refine ⟨EuclideanSpace.single ⟨M - 1, by omega⟩ 1, fun _ ↦ ?_⟩
    have hne : (⟨2 * M - 1, by omega⟩ : Fin (2 * M)) ≠ ⟨M - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  · exact ⟨0, fun h ↦ absurd h hM⟩

/-- For `1 ≤ M`, `complexParamRelInterior M` equals the topological interior of
`complexNormalizedParamSet M` inside `{θ : ℝ^{2M} | θ_{2M-1} = 0}`. -/
theorem interior_preimage_complexNormalizedParamSet_eq {M : ℕ} (hM : 1 ≤ M) :
    interior ((Subtype.val :
      {θ : EuclideanSpace ℝ (Fin (2 * M)) // θ ⟨2 * M - 1, by omega⟩ = 0} →
        EuclideanSpace ℝ (Fin (2 * M))) ⁻¹' complexNormalizedParamSet M) =
      Subtype.val ⁻¹' complexParamRelInterior M := by
  ext θ; constructor
  · intro hθ
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hθ)
    have hne : (⟨2 * M - 1, by omega⟩ : Fin (2 * M)) ≠ ⟨M - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    let v : EuclideanSpace ℝ (Fin (2 * M)) :=
      θ.1 - (r / 2) • EuclideanSpace.single (⟨M - 1, by omega⟩ : Fin (2 * M)) (1 : ℝ)
    have hv_last : v ⟨2 * M - 1, by omega⟩ = 0 := by simp [v, hne, θ.2]
    have hv_ball : (⟨v, hv_last⟩ : _) ∈ Metric.ball θ r := by
      change dist v θ.1 < r; rw [← Metric.mem_ball]
      exact ball_sub_single_mem θ.1 ⟨M - 1, by omega⟩ hr
    obtain ⟨x, hx⟩ := hball hv_ball
    have hv_nn :
        0 ≤ (θ.1 - (r / 2) • EuclideanSpace.single (⟨M - 1, by omega⟩ : Fin (2 * M)) (1 : ℝ))
          ⟨M - 1, by omega⟩ := by
      have hx' := congrArg (fun u : EuclideanSpace ℝ (Fin (2 * M)) ↦ u ⟨M - 1, by omega⟩) hx
      change 0 ≤ v ⟨M - 1, by omega⟩; rw [← hx']; exact complexNormalizedParam_mid_nonneg hM x
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true,
      mul_one] at hv_nn
    exact fun _ ↦ ⟨by linarith, θ.2⟩
  · intro hθ
    have hsub : {w : {w : EuclideanSpace ℝ (Fin (2 * M)) // w ⟨2 * M - 1, by omega⟩ = 0} |
        0 < w.1 ⟨M - 1, by omega⟩} ⊆
        (Subtype.val ⁻¹' complexNormalizedParamSet M) := fun w hw ↦
      complexParamRelInterior_subset_complexNormalizedParamSet M fun _ ↦ ⟨hw, w.2⟩
    exact interior_maximal hsub (isOpen_lt continuous_const
      ((EuclideanSpace.proj (⟨M - 1, by omega⟩ : Fin (2 * M))).continuous.comp
        continuous_subtype_val)) (hθ hM).1

/-- Moving along any of the first `2 * M - 1` coordinate axes by `|t| < θ_{M-1}` from
`θ ∈ complexParamRelInterior M` stays inside `complexNormalizedParamSet M`. -/
theorem add_single_mem_complexNormalizedParamSet {M : ℕ} (hM : 1 ≤ M)
    {θ : EuclideanSpace ℝ (Fin (2 * M))} (hθ : θ ∈ complexParamRelInterior M)
    (i : Fin (2 * M - 1)) {t : ℝ} (ht : |t| < θ ⟨M - 1, by omega⟩) :
    θ + t • EuclideanSpace.single (Fin.castLE (Nat.sub_le (2 * M) 1) i) 1 ∈
      complexNormalizedParamSet M := by
  refine complexParamRelInterior_subset_complexNormalizedParamSet M fun _ ↦ ?_
  obtain ⟨hpos, hlast⟩ := hθ hM
  have hne_last : (Fin.castLE (Nat.sub_le (2 * M) 1) i : Fin (2 * M)) ≠ ⟨2 * M - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  constructor
  · have hlower := (abs_lt.mp ht).1
    by_cases hmid : (Fin.castLE (Nat.sub_le (2 * M) 1) i : Fin (2 * M)) = ⟨M - 1, by omega⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmid, PiLp.single_apply, ite_true,
        mul_one]; linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Ne.symm hmid,
        ite_false, mul_zero, add_zero]; exact hpos
  · simp [PiLp.add_apply, PiLp.smul_apply, Ne.symm hne_last, hlast]

end ComplexNormalizedDomain

/-! ### Reduced Fisher Information, Complex Cramér–Rao Bound, and Local Repair -/

section ComplexCramerRao

/-- Reduced `(2M - 1) × (2M - 1)` complex Fisher information matrix `J̃(θ)`. -/
def reducedFisherInfoComplex {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) : Matrix (Fin (2 * M - 1)) (Fin (2 * M - 1)) ℝ :=
  (fisherInfoComplex σ Φ θ).submatrix
    (Fin.castLE (Nat.sub_le (2 * M) 1)) (Fin.castLE (Nat.sub_le (2 * M) 1))

/-- Definitional unfolding of `reducedFisherInfoComplex`. -/
theorem reducedFisherInfoComplex_def {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) :
    reducedFisherInfoComplex σ Φ θ = (fisherInfoComplex σ Φ θ).submatrix
      (Fin.castLE (Nat.sub_le (2 * M) 1)) (Fin.castLE (Nat.sub_le (2 * M) 1)) := by rfl

/-- Entrywise evaluation of `reducedFisherInfoComplex`. -/
@[simp, grind =] theorem reducedFisherInfoComplex_apply {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (θ : EuclideanSpace ℝ (Fin (2 * M)))
    (i j : Fin (2 * M - 1)) :
    reducedFisherInfoComplex σ Φ θ i j = fisherInfoComplex σ Φ θ
      (Fin.castLE (Nat.sub_le (2 * M) 1) i) (Fin.castLE (Nat.sub_le (2 * M) 1) j) := by rfl

/-- Reduced `(2M - 1) × (2M - 1)` complex estimator covariance matrix `C̃(est)`. -/
def reducedEstimatorCovComplex {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) : Matrix (Fin (2 * M - 1)) (Fin (2 * M - 1)) ℝ :=
  (estimatorCovMatrix (complexIntensityPdf σ Φ θ) est θ).submatrix
    (Fin.castLE (Nat.sub_le (2 * M) 1)) (Fin.castLE (Nat.sub_le (2 * M) 1))

/-- Definitional unfolding of `reducedEstimatorCovComplex`. -/
theorem reducedEstimatorCovComplex_def {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) :
    reducedEstimatorCovComplex σ Φ est θ =
      (estimatorCovMatrix (complexIntensityPdf σ Φ θ) est θ).submatrix
        (Fin.castLE (Nat.sub_le (2 * M) 1)) (Fin.castLE (Nat.sub_le (2 * M) 1)) := by rfl

/-- Entrywise evaluation of `reducedEstimatorCovComplex`. -/
@[simp, grind =] theorem reducedEstimatorCovComplex_apply {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) (i j : Fin (2 * M - 1)) :
    reducedEstimatorCovComplex σ Φ est θ i j =
      estimatorCovMatrix (complexIntensityPdf σ Φ θ) est θ
        (Fin.castLE (Nat.sub_le (2 * M) 1) i) (Fin.castLE (Nat.sub_le (2 * M) 1) j) := by rfl

private lemma sum_fin_split_last {M : ℕ} (hM : 1 ≤ M) (f : Fin (2 * M) → ℝ) :
    ∑ k : Fin (2 * M), f k =
      (∑ i : Fin (2 * M - 1), f (Fin.castLE (Nat.sub_le (2 * M) 1) i)) +
        f ⟨2 * M - 1, by omega⟩ := by
  let e : Fin (2 * M - 1 + 1) ≃ Fin (2 * M) := finCongr (by omega)
  have he1 : ∀ i : Fin (2 * M - 1), e i.castSucc = Fin.castLE (Nat.sub_le (2 * M) 1) i :=
    fun i ↦ by ext; simp [e]
  have he2 : e (Fin.last (2 * M - 1)) = ⟨2 * M - 1, by omega⟩ := by ext; simp [e]
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc, he2]; simp_rw [he1]

/-- If `intensityQuotientComplex Φ` is injective, `1 ≤ M`, and `0 < σ`, then
`reducedFisherInfoComplex σ Φ θ` is positive definite for all `θ ∈ complexParamRelInterior M`. -/
theorem posDef_reducedFisherInfoComplex {M N : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 0 < σ)
    {Φ : Fin N → EuclideanSpace ℂ (Fin M)}
    (hinj : Function.Injective (intensityQuotientComplex Φ))
    {θ : EuclideanSpace ℝ (Fin (2 * M))} (hθ : θ ∈ complexParamRelInterior M) :
    (reducedFisherInfoComplex σ Φ θ).PosDef := by
  have hJ_psd : (fisherInfoComplex σ Φ θ).PosSemidef := by
    rw [fisherInfoComplex_eq_four_div_sq_mul hσ]
    exact (Matrix.posSemidef_self_mul_conjTranspose (fisherPsiComplex Φ θ)).smul (by positivity)
  have hJ_red_psd := hJ_psd.submatrix (Fin.castLE (Nat.sub_le (2 * M) 1))
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hJ_red_psd.isHermitian, fun x hx ↦
    lt_of_le_of_ne (hJ_red_psd.dotProduct_mulVec_nonneg x) ?_⟩
  intro hzero; have hstar : star x = x := rfl; rw [hstar] at hzero
  let y : Fin (2 * M) → ℝ := fun k ↦ if hk : (k : ℕ) < 2 * M - 1 then x ⟨k.1, hk⟩ else 0
  have hy_cast : ∀ i : Fin (2 * M - 1), y (Fin.castLE (Nat.sub_le (2 * M) 1) i) = x i :=
    fun i ↦ by dsimp [y]; simp [i.isLt]
  have hy_last : y ⟨2 * M - 1, by omega⟩ = 0 := by dsimp [y]; simp
  have hy_ne : y ≠ 0 := fun h0 ↦ hx (by ext i; rw [← hy_cast i, h0]; rfl)
  have hJy : y ⬝ᵥ (fisherInfoComplex σ Φ θ *ᵥ y) = 0 := by
    rw [show y ⬝ᵥ (fisherInfoComplex σ Φ θ *ᵥ y) = x ⬝ᵥ (reducedFisherInfoComplex σ Φ θ *ᵥ x) by
      simp only [dotProduct, Matrix.mulVec, reducedFisherInfoComplex_def, Matrix.submatrix_apply]
      rw [sum_fin_split_last hM]; simp_rw [hy_cast, hy_last, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by
        congr 1; rw [sum_fin_split_last hM]; simp_rw [hy_cast, hy_last, mul_zero, add_zero],
      ← hzero]
  have hpsi_sum : ∑ n : Fin N, ((fisherPsiComplex Φ θ)ᵀ *ᵥ y) n ^ 2 = 0 := by
    have hJy_eq : y ⬝ᵥ (fisherInfoComplex σ Φ θ *ᵥ y) =
        (4 / σ ^ 2) * ∑ n : Fin N, ((fisherPsiComplex Φ θ)ᵀ *ᵥ y) n ^ 2 := by
      rw [fisherInfoComplex_eq_four_div_sq_mul hσ, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]; congr 1
      rw [show y ᵥ* fisherPsiComplex Φ θ = (fisherPsiComplex Φ θ)ᵀ *ᵥ y from
        funext fun n ↦ by simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]]
      simp [dotProduct, sq]
    rw [hJy_eq] at hJy; exact (mul_eq_zero.mp hJy).resolve_left (by positivity)
  have hpsi0 : ∀ n : Fin N, ((fisherPsiComplex Φ θ)ᵀ *ᵥ y) n = 0 := fun n ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hpsi_sum n
      (Finset.mem_univ n))
  let z := (realImagStack M).symm θ; let yvec : EuclideanSpace ℝ (Fin (2 * M)) := WithLp.toLp 2 y
  have hy_orth : yvec ∈ (measurementSpanReal Φ z)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw; rw [measurementSpanReal_def] at hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
    rintro _ ⟨n, rfl⟩; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simpa only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, fisherPsiComplex_apply, z, yvec,
      mul_comm] using hpsi0 n
  obtain ⟨hmid_pos, _⟩ := hθ hM
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have hz_mid := congrArg (fun u : EuclideanSpace ℂ (Fin M) ↦ (u ⟨M - 1, by omega⟩).re) h0
    have hre : (z ⟨M - 1, by omega⟩).re = θ ⟨M - 1, by omega⟩ := by
      dsimp [z]; rw [realImagStack_symm_apply, ← fin_mid_cast_castAdd hM]
    rw [hre] at hz_mid; simp only [PiLp.zero_apply, Complex.zero_re] at hz_mid; linarith
  rw [(injective_intensityQuotientComplex_iff_measurementSpanReal_eq Φ).mp hinj z hz_ne,
    Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hy_orth
  obtain ⟨α, hα⟩ := hy_orth
  have hlast_eq := congrArg (fun u : EuclideanSpace ℝ (Fin (2 * M)) ↦ u ⟨2 * M - 1, by omega⟩) hα
  have hIz_last :
      (realImagStack M (Complex.I • z)) ⟨2 * M - 1, by omega⟩ = θ ⟨M - 1, by omega⟩ := by
    rw [fin_last_cast_natAdd hM, realImagStack_apply_natAdd]
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add]
    dsimp [z]; rw [realImagStack_symm_apply, ← fin_mid_cast_castAdd hM]
  simp only [PiLp.smul_apply, smul_eq_mul, hIz_last] at hlast_eq
  rw [show yvec ⟨2 * M - 1, by omega⟩ = 0 from hy_last] at hlast_eq
  rw [(mul_eq_zero.mp hlast_eq).resolve_right hmid_pos.ne', zero_smul] at hα
  exact hy_ne (by ext k; exact (congrArg (fun u : EuclideanSpace ℝ (Fin (2 * M)) ↦ u k) hα).symm)

/-- Unbiasedness predicate for a complex estimator `est : ℝ^N → ℝ^{2M}` on `Ω`. -/
def IsUnbiasedComplexEstimator {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (Ω : Set (EuclideanSpace ℝ (Fin (2 * M))))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M))) : Prop :=
  ∀ θ ∈ Ω, ∀ i : Fin (2 * M), ∫ y, est y i * complexIntensityPdf σ Φ θ y = θ i

/-- Definitional unfolding of `IsUnbiasedComplexEstimator`. -/
theorem isUnbiasedComplexEstimator_def {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (Ω : Set (EuclideanSpace ℝ (Fin (2 * M))))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M))) :
    IsUnbiasedComplexEstimator σ Φ Ω est =
      ∀ θ ∈ Ω, ∀ i : Fin (2 * M), ∫ y, est y i * complexIntensityPdf σ Φ θ y = θ i := by rfl

/-- Covariance matrix `C(est)` of a complex estimator `est` at `θ`. -/
def estimatorCovComplex {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  estimatorCovMatrix (complexIntensityPdf σ Φ θ) est θ

/-- Definitional unfolding of `estimatorCovComplex`. -/
theorem estimatorCovComplex_def {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) :
    estimatorCovComplex σ Φ est θ = estimatorCovMatrix (complexIntensityPdf σ Φ θ) est θ := by rfl

/-- Entrywise evaluation of `estimatorCovComplex`. -/
@[simp, grind =] theorem estimatorCovComplex_apply {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) (i j : Fin (2 * M)) :
    estimatorCovComplex σ Φ est θ i j =
      ∫ y : EuclideanSpace ℝ (Fin N),
        (est y i - θ i) * (est y j - θ j) * complexIntensityPdf σ Φ θ y := by
  rw [estimatorCovComplex_def, estimatorCovMatrix_apply]

/-- First-order local unbiasedness in complex phase retrieval at `θ`: `est` has exact
expectation `θ` at `θ` and coordinatewise derivative `δ_{ij}` along the first `2M - 1` axes. -/
def IsLocallyFirstOrderUnbiasedComplex {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (θ : EuclideanSpace ℝ (Fin (2 * M)))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M))) : Prop :=
  (∀ j : Fin (2 * M), ∫ y, est y j * complexIntensityPdf σ Φ θ y = θ j) ∧
    ∀ (i : Fin (2 * M - 1)) (j : Fin (2 * M)),
      HasDerivAt (fun t : ℝ ↦
          ∫ y, est y j * complexIntensityPdf σ Φ
            (θ + t • EuclideanSpace.single (Fin.castLE (Nat.sub_le (2 * M) 1) i) 1) y)
        (if Fin.castLE (Nat.sub_le (2 * M) 1) i = j then (1 : ℝ) else 0) 0

/-- Definitional unfolding of `IsLocallyFirstOrderUnbiasedComplex`. -/
theorem isLocallyFirstOrderUnbiasedComplex_def {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (θ : EuclideanSpace ℝ (Fin (2 * M)))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M))) :
    IsLocallyFirstOrderUnbiasedComplex σ Φ θ est =
      ((∀ j : Fin (2 * M), ∫ y, est y j * complexIntensityPdf σ Φ θ y = θ j) ∧
        ∀ (i : Fin (2 * M - 1)) (j : Fin (2 * M)),
          HasDerivAt (fun t : ℝ ↦
              ∫ y, est y j * complexIntensityPdf σ Φ
                (θ + t • EuclideanSpace.single (Fin.castLE (Nat.sub_le (2 * M) 1) i) 1) y)
            (if Fin.castLE (Nat.sub_le (2 * M) 1) i = j then (1 : ℝ) else 0) 0) := by rfl

/-- Unbiasedness on a set `Ω` containing coordinate segments around `θ` in the first `2M - 1`
axes implies first-order local unbiasedness `IsLocallyFirstOrderUnbiasedComplex` at `θ`. -/
theorem isLocallyFirstOrderUnbiasedComplex_of_rel_ball {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (Ω : Set (EuclideanSpace ℝ (Fin (2 * M))))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    {θ : EuclideanSpace ℝ (Fin (2 * M))} {ε : ℝ} (hε : 0 < ε) (hmem : θ ∈ Ω)
    (hseg : ∀ (i : Fin (2 * M - 1)) (t : ℝ), |t| < ε →
      θ + t • EuclideanSpace.single (Fin.castLE (Nat.sub_le (2 * M) 1) i) 1 ∈ Ω)
    (hest_unbiased : IsUnbiasedComplexEstimator σ Φ Ω est) :
    IsLocallyFirstOrderUnbiasedComplex σ Φ θ est := by
  refine ⟨fun j ↦ hest_unbiased θ hmem j, fun i j ↦ ?_⟩
  let e := Fin.castLE (Nat.sub_le (2 * M) 1)
  have hnhds_eq : (fun t : ℝ ↦
      ∫ y, est y j * complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single (e i) 1) y) =ᶠ[𝓝 0]
      fun t : ℝ ↦ θ j + t * (if e i = j then (1 : ℝ) else 0) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hε) fun t ht ↦ ?_
    have ht' : |t| < ε := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    dsimp only; rw [hest_unbiased _ (hseg i t ht') j]
    simp [e, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, eq_comm]
  exact ((by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
    (if e i = j then (1 : ℝ) else 0)).const_add (θ j)) :
      HasDerivAt (fun t : ℝ ↦ θ j + t * (if e i = j then (1 : ℝ) else 0))
        (if e i = j then (1 : ℝ) else 0) 0).congr_of_eventuallyEq hnhds_eq

/-- Unbiasedness on `complexNormalizedParamSet M` implies first-order local unbiasedness at any
`θ ∈ complexParamRelInterior M` (`1 ≤ M`). -/
theorem isLocallyFirstOrderUnbiasedComplex_of_normalizedSet {M N : ℕ} (hM : 1 ≤ M) (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    {θ : EuclideanSpace ℝ (Fin (2 * M))} (hθ : θ ∈ complexParamRelInterior M)
    (hest_unbiased : IsUnbiasedComplexEstimator σ Φ (complexNormalizedParamSet M) est) :
    IsLocallyFirstOrderUnbiasedComplex σ Φ θ est :=
  isLocallyFirstOrderUnbiasedComplex_of_rel_ball σ Φ (complexNormalizedParamSet M) est
    (hθ hM).1 (complexParamRelInterior_subset_complexNormalizedParamSet M hθ)
    (fun i _ ht ↦ add_single_mem_complexNormalizedParamSet hM hθ i ht) hest_unbiased

/-- Repaired reduced complex Cramér–Rao bound at `θ` under first-order local unbiasedness
`IsLocallyFirstOrderUnbiasedComplex σ Φ θ est` (without needing ambient `est ∈ Ω`). -/
theorem reducedEstimatorCovComplex_sub_inv_of_locallyFirstOrderUnbiased {M N : ℕ} {σ : ℝ}
    (hσ : 0 < σ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    {θ : EuclideanSpace ℝ (Fin (2 * M))}
    (hest_unbiased : IsLocallyFirstOrderUnbiasedComplex σ Φ θ est)
    (hest_sq : ∀ i : Fin (2 * M), MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * complexIntensityPdf σ Φ θ y) MeasureTheory.volume) :
    (reducedFisherInfoComplex σ Φ θ).PosDef ∧
      (reducedEstimatorCovComplex σ Φ est θ - (reducedFisherInfoComplex σ Φ θ)⁻¹).PosSemidef := by
  let e : Fin (2 * M - 1) → Fin (2 * M) := Fin.castLE (Nat.sub_le (2 * M) 1)
  let μ : EuclideanSpace ℝ (Fin (2 * M)) → EuclideanSpace ℝ (Fin N) :=
    fun w ↦ intensityMap Φ ((realImagStack M).symm w)
  let μ' : Fin (2 * M) → ℝ → EuclideanSpace ℝ (Fin N) := fun i t ↦ WithLp.toLp 2 fun n ↦
    2 * realImagStack M (⟪Φ n, (realImagStack M).symm
      (θ + t • EuclideanSpace.single i 1)⟫_ℂ • Φ n) i
  have hcurv : ∀ i, Continuous fun t : ℝ ↦
      (realImagStack M).symm (θ + t • EuclideanSpace.single i 1) := fun i ↦
    (realImagStack M).symm.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hsq' : ∀ i : Fin (2 * M), MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * gaussianIntensityPdf σ (μ θ) y) MeasureTheory.volume :=
    fun i ↦ by simpa [complexIntensityPdf_def] using hest_sq i
  have hderiv' : ∀ i j : Fin (2 * M - 1), HasDerivAt (fun t : ℝ ↦ ∫ y, est y (e j) *
      gaussianIntensityPdf σ (μ (θ + t • EuclideanSpace.single (e i) 1)) y)
      (if i = j then (1 : ℝ) else 0) 0 := fun i j ↦ by
    have heq : (if e i = e j then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
      simp [e, Fin.ext_iff]
    have h := hest_unbiased.2 i (e j)
    simp_rw [complexIntensityPdf_def] at h
    rwa [heq] at h
  have hcr := cramerRao_of_intensity_curve_hasDerivAt hσ e μ μ' θ
    (fun i ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun n ↦ by
      simp only [intensityMap_apply]
      exact ((Continuous.inner (𝕜 := ℂ) (continuous_const : Continuous fun _ : ℝ ↦ Φ n)
        (hcurv i)).norm).pow 2))
    (fun i ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun n ↦ by
      change Continuous fun t : ℝ ↦ 2 * (EuclideanSpace.proj i) ((realImagStack M)
        (⟪Φ n, (realImagStack M).symm (θ + t • EuclideanSpace.single i 1)⟫_ℂ • Φ n))
      exact Continuous.const_mul ((EuclideanSpace.proj i).continuous.comp
        ((realImagStack M).continuous.comp ((Continuous.inner (𝕜 := ℂ)
          (continuous_const : Continuous fun _ : ℝ ↦ Φ n) (hcurv i)).smul
          (continuous_const : Continuous fun _ : ℝ ↦ Φ n)))) 2))
    (fun i n t ↦ hasDerivAt_intensityMap_complex Φ θ i n t) est hest_meas hsq' hderiv'
  have hpdf_eq : complexIntensityPdf σ Φ θ = gaussianIntensityPdf σ (μ θ) :=
    funext fun y ↦ complexIntensityPdf_def σ Φ θ y
  rw [reducedFisherInfoComplex_def, reducedEstimatorCovComplex_def, fisherInfoComplex_def, hpdf_eq]
  simp_rw [complexIntensityPdf_def]
  exact hcr

/-- Repaired complex phase-retrieval Cramér–Rao bound at `θ ∈ complexParamRelInterior M` under
first-order local unbiasedness `IsLocallyFirstOrderUnbiasedComplex` when `est` takes values in
`complexNormalizedParamSet M`. -/
theorem complex_cramer_rao_phase_retrieval_of_locallyFirstOrderUnbiased {M N : ℕ} (hM : 1 ≤ M)
    {σ : ℝ} (hσ : 0 < σ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (hest_range : ∀ y, est y ∈ complexNormalizedParamSet M)
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    {θ : EuclideanSpace ℝ (Fin (2 * M))} (hθ : θ ∈ complexParamRelInterior M)
    (hest_unbiased : IsLocallyFirstOrderUnbiasedComplex σ Φ θ est)
    (hest_sq : ∀ i : Fin (2 * M), MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * complexIntensityPdf σ Φ θ y) MeasureTheory.volume) :
    (∀ i : Fin (2 * M),
      estimatorCovComplex σ Φ est θ i ⟨2 * M - 1, by omega⟩ = 0 ∧
      estimatorCovComplex σ Φ est θ ⟨2 * M - 1, by omega⟩ i = 0) ∧
    (reducedFisherInfoComplex σ Φ θ).PosDef ∧
    (reducedEstimatorCovComplex σ Φ est θ - (reducedFisherInfoComplex σ Φ θ)⁻¹).PosSemidef := by
  have hest_last : ∀ y, est y ⟨2 * M - 1, by omega⟩ = 0 := fun y ↦ by
    obtain ⟨x, hx⟩ := hest_range y; rw [← hx]; exact complexNormalizedParam_last_eq_zero hM x
  have hrowcol : ∀ i : Fin (2 * M),
      estimatorCovComplex σ Φ est θ i ⟨2 * M - 1, by omega⟩ = 0 ∧
      estimatorCovComplex σ Φ est θ ⟨2 * M - 1, by omega⟩ i = 0 := fun i ↦ by
    simp [estimatorCovComplex_apply, hest_last, (hθ hM).2]
  exact ⟨hrowcol, reducedEstimatorCovComplex_sub_inv_of_locallyFirstOrderUnbiased hσ Φ est
    hest_meas hest_unbiased hest_sq⟩

/-- Complex phase-retrieval Cramér–Rao bound at `θ ∈ complexParamRelInterior M`. -/
theorem complex_cramer_rao_phase_retrieval {M N : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (hest_range : ∀ y, est y ∈ complexNormalizedParamSet M)
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    (hest_unbiased : IsUnbiasedComplexEstimator σ Φ (complexNormalizedParamSet M) est)
    {θ : EuclideanSpace ℝ (Fin (2 * M))} (hθ : θ ∈ complexParamRelInterior M)
    (hest_sq : ∀ i : Fin (2 * M), MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * complexIntensityPdf σ Φ θ y) MeasureTheory.volume) :
    (∀ i : Fin (2 * M),
      estimatorCovComplex σ Φ est θ i ⟨2 * M - 1, by omega⟩ = 0 ∧
      estimatorCovComplex σ Φ est θ ⟨2 * M - 1, by omega⟩ i = 0) ∧
    (reducedFisherInfoComplex σ Φ θ).PosDef ∧
    (reducedEstimatorCovComplex σ Φ est θ - (reducedFisherInfoComplex σ Φ θ)⁻¹).PosSemidef :=
  complex_cramer_rao_phase_retrieval_of_locallyFirstOrderUnbiased hM hσ Φ est hest_range hest_meas
    hθ (isLocallyFirstOrderUnbiasedComplex_of_normalizedSet hM σ Φ est hθ hest_unbiased) hest_sq

/-- Trace of `reducedEstimatorCovComplex σ Φ est θ` equals the mean squared error when `est` maps
into `complexNormalizedParamSet M` and `θ ∈ complexParamRelInterior M`. -/
theorem reducedEstimatorCovComplex_trace {M N : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (hest_range : ∀ y, est y ∈ complexNormalizedParamSet M)
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    {θ : EuclideanSpace ℝ (Fin (2 * M))} (hθ : θ ∈ complexParamRelInterior M)
    (hest_sq : ∀ i : Fin (2 * M), MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * complexIntensityPdf σ Φ θ y) MeasureTheory.volume) :
    (reducedEstimatorCovComplex σ Φ est θ).trace =
      ∫ y : EuclideanSpace ℝ (Fin N), ‖est y - θ‖ ^ 2 * complexIntensityPdf σ Φ θ y := by
  have hp_eq : complexIntensityPdf σ Φ θ =
      gaussianIntensityPdf σ (intensityMap Φ ((realImagStack M).symm θ)) :=
    funext fun y ↦ complexIntensityPdf_def σ Φ θ y
  have hint : ∀ i : Fin (2 * M - 1), MeasureTheory.Integrable
      (fun y ↦ (est y (Fin.castLE (Nat.sub_le (2 * M) 1) i) -
          θ (Fin.castLE (Nat.sub_le (2 * M) 1) i)) *
        (est y (Fin.castLE (Nat.sub_le (2 * M) 1) i) -
          θ (Fin.castLE (Nat.sub_le (2 * M) 1) i)) * complexIntensityPdf σ Φ θ y)
      MeasureTheory.volume := fun i ↦ by
    have hsub := integrable_sub_sq_mul_pdf
      (gaussianIntensityPdf σ (intensityMap Φ ((realImagStack M).symm θ)))
      (gaussianIntensityPdf_nonneg σ _)
      (continuous_gaussianIntensityPdf σ _).aestronglyMeasurable
      (integrable_gaussianIntensityPdf hσ _) est hest_meas θ
      (fun k ↦ by simpa [hp_eq] using hest_sq k) (Fin.castLE (Nat.sub_le (2 * M) 1) i)
    simpa [hp_eq, sq] using hsub
  rw [Matrix.trace]; simp only [Matrix.diag_apply, reducedEstimatorCovComplex_def,
    Matrix.submatrix_apply, estimatorCovMatrix_apply]
  rw [← MeasureTheory.integral_finsetSum _ fun i _ ↦ hint i]
  congr 1 with y
  have hest_last : est y ⟨2 * M - 1, by omega⟩ = 0 := by
    obtain ⟨x, hx⟩ := hest_range y; rw [← hx]; exact complexNormalizedParam_last_eq_zero hM x
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsplit : ∑ k : Fin (2 * M), (est y k - θ k) ^ 2 =
      ∑ i : Fin (2 * M - 1), (est y (Fin.castLE (Nat.sub_le (2 * M) 1) i) -
        θ (Fin.castLE (Nat.sub_le (2 * M) 1) i)) ^ 2 := by
    rw [sum_fin_split_last hM, hest_last, (hθ hM).2]; norm_num
  simp_rw [← sq]; rw [← Finset.sum_mul, ← hsplit]; rfl

/-- Trace MSE lower bound in complex phase retrieval under first-order local unbiasedness:
`Tr[J̃(θ)⁻¹] ≤ E‖est(Y) - θ‖²`. -/
theorem mse_ge_trace_reducedFisherInfoComplex_inv_of_locallyFirstOrderUnbiased {M N : ℕ}
    (hM : 1 ≤ M) {σ : ℝ} (hσ : 0 < σ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (hest_range : ∀ y, est y ∈ complexNormalizedParamSet M)
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    {θ : EuclideanSpace ℝ (Fin (2 * M))} (hθ : θ ∈ complexParamRelInterior M)
    (hest_unbiased : IsLocallyFirstOrderUnbiasedComplex σ Φ θ est)
    (hest_sq : ∀ i : Fin (2 * M), MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * complexIntensityPdf σ Φ θ y) MeasureTheory.volume) :
    (reducedFisherInfoComplex σ Φ θ)⁻¹.trace ≤
      ∫ y : EuclideanSpace ℝ (Fin N), ‖est y - θ‖ ^ 2 * complexIntensityPdf σ Φ θ y := by
  have htr := (complex_cramer_rao_phase_retrieval_of_locallyFirstOrderUnbiased hM hσ Φ est
    hest_range hest_meas hθ hest_unbiased hest_sq).2.2.trace_nonneg
  rw [Matrix.trace_sub,
    reducedEstimatorCovComplex_trace hM hσ Φ est hest_range hest_meas hθ hest_sq] at htr
  linarith

/-- Trace MSE lower bound in complex phase retrieval: `Tr[J̃(θ)⁻¹] ≤ E‖est(Y) - θ‖²`. -/
theorem mse_ge_trace_reducedFisherInfoComplex_inv {M N : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (hest_range : ∀ y, est y ∈ complexNormalizedParamSet M)
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    (hest_unbiased : IsUnbiasedComplexEstimator σ Φ (complexNormalizedParamSet M) est)
    {θ : EuclideanSpace ℝ (Fin (2 * M))} (hθ : θ ∈ complexParamRelInterior M)
    (hest_sq : ∀ i : Fin (2 * M), MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * complexIntensityPdf σ Φ θ y) MeasureTheory.volume) :
    (reducedFisherInfoComplex σ Φ θ)⁻¹.trace ≤
      ∫ y : EuclideanSpace ℝ (Fin N), ‖est y - θ‖ ^ 2 * complexIntensityPdf σ Φ θ y :=
  mse_ge_trace_reducedFisherInfoComplex_inv_of_locallyFirstOrderUnbiased hM hσ Φ est hest_range
    hest_meas hθ (isLocallyFirstOrderUnbiasedComplex_of_normalizedSet hM σ Φ est hθ hest_unbiased)
    hest_sq

end ComplexCramerRao

/-! ### Score Matrix Identity Counterexample and Exact Unbiasedness Impossibility -/

section ComplexErrataAndImpossibility

/-- Full `(2M) × (2M)` score cross-moment matrix
`∫ (est(y) - θ)(∇_θ log f(y; θ))ᵀ f(y; θ) dy` with `(j, i)` entry
`∫ (est(y)_j - θ_j) * (∂ log f / ∂θ_i) * f(y; θ) dy`. -/
def complexScoreCrossMatrix {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  Matrix.of fun j i ↦ ∫ y : EuclideanSpace ℝ (Fin N),
    (est y j - θ j) *
      deriv (fun t : ℝ ↦
        Real.log (complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y)) 0 *
      complexIntensityPdf σ Φ θ y

/-- Definitional unfolding of `complexScoreCrossMatrix`. -/
theorem complexScoreCrossMatrix_def {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) :
    complexScoreCrossMatrix σ Φ est θ = Matrix.of fun j i ↦
      ∫ y : EuclideanSpace ℝ (Fin N),
        (est y j - θ j) *
          deriv (fun t : ℝ ↦
            Real.log (complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y)) 0 *
          complexIntensityPdf σ Φ θ y := by rfl

/-- Entrywise evaluation of `complexScoreCrossMatrix`. -/
@[simp, grind =] theorem complexScoreCrossMatrix_apply {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) (j i : Fin (2 * M)) :
    complexScoreCrossMatrix σ Φ est θ j i = ∫ y : EuclideanSpace ℝ (Fin N),
      (est y j - θ j) *
        deriv (fun t : ℝ ↦
          Real.log (complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y)) 0 *
        complexIntensityPdf σ Φ θ y := by rfl

/-- For `1 ≤ M`, whenever `est` and `θ` lie in `complexNormalizedParamSet M`, the entire
`(2M - 1)`-th row of `complexScoreCrossMatrix` vanishes. -/
theorem complex_score_cross_matrix_last_row_eq_zero {M N : ℕ} (hM : 1 ≤ M) (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (hest_range : ∀ y, est y ∈ complexNormalizedParamSet M)
    {θ : EuclideanSpace ℝ (Fin (2 * M))} (hθ : θ ∈ complexNormalizedParamSet M)
    (i : Fin (2 * M)) :
    complexScoreCrossMatrix σ Φ est θ ⟨2 * M - 1, by omega⟩ i = 0 := by
  obtain ⟨xθ, hxθ⟩ := hθ
  have hθ0 : θ ⟨2 * M - 1, by omega⟩ = 0 := by
    rw [← hxθ]; exact complexNormalizedParam_last_eq_zero hM xθ
  have hest0 : ∀ y, est y ⟨2 * M - 1, by omega⟩ = 0 := fun y ↦ by
    obtain ⟨x, hx⟩ := hest_range y; rw [← hx]; exact complexNormalizedParam_last_eq_zero hM x
  simp [complexScoreCrossMatrix_apply, hest0, hθ0]

/-- Counterexample to the `2M × 2M` matrix identity `I = ∫ (est - θ)(∇_θ log f)ᵀ f`: for any
`1 ≤ M`, `θ ∈ complexNormalizedParamSet M`, and `est` mapping into `complexNormalizedParamSet M`,
`complexScoreCrossMatrix` cannot equal `1` because its `(2M - 1, 2M - 1)` entry is `0 ≠ 1`. -/
theorem complex_score_cross_matrix_ne_one {M N : ℕ} (hM : 1 ≤ M) (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (hest_range : ∀ y, est y ∈ complexNormalizedParamSet M)
    {θ : EuclideanSpace ℝ (Fin (2 * M))} (hθ : θ ∈ complexNormalizedParamSet M) :
    complexScoreCrossMatrix σ Φ est θ ≠ 1 := by
  intro heq
  have hdiag := congr_fun (congr_fun heq ⟨2 * M - 1, by omega⟩) ⟨2 * M - 1, by omega⟩
  rw [complex_score_cross_matrix_last_row_eq_zero hM σ Φ est hest_range hθ] at hdiag
  simp at hdiag

/-- Repaired score cross-moment identity on the `(2M - 1) × (2M - 1)` reduced block: under
first-order local unbiasedness `IsLocallyFirstOrderUnbiasedComplex σ Φ θ est`, the top-left
`(2M - 1) × (2M - 1)` submatrix of `complexScoreCrossMatrix σ Φ est θ` equals `1`. -/
theorem complex_score_cross_reduced_eq_one {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    {θ : EuclideanSpace ℝ (Fin (2 * M))}
    (hest_unbiased : IsLocallyFirstOrderUnbiasedComplex σ Φ θ est)
    (hest_sq : ∀ i : Fin (2 * M), MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * complexIntensityPdf σ Φ θ y) MeasureTheory.volume) :
    (complexScoreCrossMatrix σ Φ est θ).submatrix
      (Fin.castLE (Nat.sub_le (2 * M) 1)) (Fin.castLE (Nat.sub_le (2 * M) 1)) = 1 := by
  ext j i
  rw [Matrix.submatrix_apply, complexScoreCrossMatrix_apply, Matrix.one_apply]
  let e := Fin.castLE (Nat.sub_le (2 * M) 1)
  let p := complexIntensityPdf σ Φ θ
  let s : Fin (2 * M) → EuclideanSpace ℝ (Fin N) → ℝ := fun k y ↦
    deriv (fun t : ℝ ↦ Real.log (complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single k 1) y)) 0
  have hp_eq : p = gaussianIntensityPdf σ (intensityMap Φ ((realImagStack M).symm θ)) :=
    funext fun y ↦ complexIntensityPdf_def σ Φ θ y
  have hp_pos : ∀ y, 0 < p y := fun y ↦ complexIntensityPdf_pos hσ Φ θ y
  have hp_meas : MeasureTheory.AEStronglyMeasurable p MeasureTheory.volume := by
    rw [hp_eq]; exact (continuous_gaussianIntensityPdf σ _).aestronglyMeasurable
  have hp_int : MeasureTheory.Integrable p MeasureTheory.volume := by
    rw [hp_eq]; exact integrable_gaussianIntensityPdf hσ _
  have hs_eq : ∀ k y, s k y = ∑ n : Fin N,
      (y n - intensityMap Φ ((realImagStack M).symm θ) n) *
        (2 * fisherPsiComplex Φ θ k n) / σ ^ 2 := fun k y ↦ by
    simpa using (hasDerivAt_log_complexIntensityPdf hσ Φ θ k y 0).deriv
  have hpdf_deriv : ∀ k y, deriv (fun t : ℝ ↦
      complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single k 1) y) 0 = s k y * p y :=
    fun k y ↦ by
      have hd1 := (hasDerivAt_complexIntensityPdf hσ Φ θ k y 0).deriv
      simpa [hs_eq k y, p] using hd1
  have hs_meas : ∀ k, MeasureTheory.AEStronglyMeasurable (s k) MeasureTheory.volume := fun k ↦ by
    rw [show s k = fun y ↦ ∑ n : Fin N,
        (y n - intensityMap Φ ((realImagStack M).symm θ) n) *
          (2 * fisherPsiComplex Φ θ k n) / σ ^ 2 from funext (hs_eq k)]
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have hs_sq : ∀ k, MeasureTheory.Integrable (fun y ↦ (s k y) ^ 2 * p y) MeasureTheory.volume :=
    fun k ↦ by
      let μθ := intensityMap Φ ((realImagStack M).symm θ)
      rw [show (fun y ↦ (s k y) ^ 2 * p y) = fun y ↦ ∑ n : Fin N, ∑ n' : Fin N,
          ((2 * fisherPsiComplex Φ θ k n / σ ^ 2) *
            (2 * fisherPsiComplex Φ θ k n' / σ ^ 2)) *
            ((y n - μθ n) * (y n' - μθ n') * gaussianIntensityPdf σ μθ y) by
        ext y; rw [hs_eq k y, sq, Finset.sum_mul]; simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ by
          rw [congrFun hp_eq y]; ring]
      exact MeasureTheory.integrable_finsetSum _ fun n _ ↦ MeasureTheory.integrable_finsetSum _
        fun n' _ ↦ (integrable_sub_mul_sub_mul_gaussianIntensityPdf hσ μθ n n').const_mul _
  have h1 := (hasDerivAt_integral_complexIntensityPdf hσ Φ (fun y ↦ est y (e j)) θ
    ((EuclideanSpace.proj (e j)).continuous.comp_aestronglyMeasurable hest_meas)
    (hest_sq (e j)) (e i)).unique (hest_unbiased.2 i (e j))
  have hconst_1 : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 0] fun t : ℝ ↦ ∫ y, (1 : ℝ) *
      complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single (e i) 1) y :=
    Filter.Eventually.of_forall fun t ↦ by
      simp_rw [one_mul, complexIntensityPdf_def]
      exact (integral_gaussianIntensityPdf hσ _).symm
  have h2 := ((hasDerivAt_integral_complexIntensityPdf hσ Φ (fun _ ↦ (1 : ℝ)) θ
    MeasureTheory.aestronglyMeasurable_const (by simpa using hp_int)
    (e i)).congr_of_eventuallyEq hconst_1).unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  have hint_1 : MeasureTheory.Integrable (fun y ↦ est y (e j) * (s (e i) y * p y))
      MeasureTheory.volume := (integrable_mul_mul_pdf_of_sq p (fun y ↦ est y (e j)) (s (e i))
    (fun y ↦ (hp_pos y).le) hp_meas
    ((EuclideanSpace.proj (e j)).continuous.comp_aestronglyMeasurable hest_meas) (hs_meas (e i))
    (hest_sq (e j)) (hs_sq (e i))).congr (MeasureTheory.ae_of_all _ fun y ↦ by dsimp; ring)
  have hint_2 : MeasureTheory.Integrable (fun y ↦ θ (e j) * (s (e i) y * p y))
      MeasureTheory.volume := ((integrable_mul_mul_pdf_of_sq p (fun _ ↦ 1) (s (e i))
    (fun y ↦ (hp_pos y).le) hp_meas MeasureTheory.aestronglyMeasurable_const (hs_meas (e i))
    (by simpa using hp_int) (hs_sq (e i))).const_mul (θ (e j))).congr
    (MeasureTheory.ae_of_all _ fun y ↦ by dsimp; ring)
  simp_rw [hpdf_deriv (e i)] at h1 h2
  change ∫ y, (est y (e j) - θ (e j)) * s (e i) y * p y = if j = i then 1 else 0
  rw [show (fun y ↦ (est y (e j) - θ (e j)) * s (e i) y * p y) =
      fun y ↦ est y (e j) * (s (e i) y * p y) - θ (e j) * (s (e i) y * p y) from
    funext fun y ↦ by ring, MeasureTheory.integral_sub hint_1 hint_2,
    MeasureTheory.integral_const_mul, h1, show ∫ y, s (e i) y * p y = 0 by simpa using h2,
    mul_zero, sub_zero]
  simp [e, Fin.ext_iff, eq_comm]

/-- **Exact unbiasedness impossibility (complex case)**: for `1 ≤ M`, no measurable estimator with
finite second moment at `θ₀ ∈ complexParamRelInterior M` can be unbiased on
`complexParamRelInterior M`. -/
theorem not_exists_unbiased_complex_estimator_with_finite_second_moment {M N : ℕ} (hM : 1 ≤ M)
    {σ : ℝ} (hσ : 0 < σ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    {θ₀ : EuclideanSpace ℝ (Fin (2 * M))} (hθ₀ : θ₀ ∈ complexParamRelInterior M)
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    (hest_unbiased : IsUnbiasedComplexEstimator σ Φ (complexParamRelInterior M) est)
    (hest_sq : ∀ i : Fin (2 * M), MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * complexIntensityPdf σ Φ θ₀ y) MeasureTheory.volume) : False := by
  let k₀ : Fin (2 * M) := ⟨M - 1, by omega⟩
  obtain ⟨hpos, hlast⟩ := hθ₀ hM
  have hsq : MeasureTheory.Integrable (fun y ↦ (est y k₀) ^ 2 *
      gaussianIntensityPdf σ (intensityMap Φ ((realImagStack M).symm θ₀)) y)
      MeasureTheory.volume := by simpa [complexIntensityPdf_def] using hest_sq k₀
  refine not_exists_ray_unbiased_of_integrable_sq hσ
    (intensityMap Φ ((realImagStack M).symm θ₀)) (intensityMap Φ ((realImagStack M).symm θ₀))
    (fun y ↦ est y k₀) ((EuclideanSpace.proj k₀).continuous.comp_aestronglyMeasurable hest_meas)
    hsq hpos.ne' (show (1 / 2 : ℝ) < 3 / 2 by norm_num) fun t ht ↦ ?_
  have ht_pos : 0 < t := by linarith [ht.1]
  have hmem : t • θ₀ ∈ complexParamRelInterior M := fun _ ↦
    ⟨mul_pos ht_pos hpos, by simp [PiLp.smul_apply, hlast]⟩
  have hpdf : (fun y ↦ gaussianIntensityPdf σ
      ((t ^ 2) • intensityMap Φ ((realImagStack M).symm θ₀)) y) =
      fun y ↦ complexIntensityPdf σ Φ (t • θ₀) y := by
    ext y; rw [complexIntensityPdf_def, (realImagStack M).symm.map_smul]
    have hsmul : (t : ℝ) • ((realImagStack M).symm θ₀) = (t : ℂ) • ((realImagStack M).symm θ₀) :=
      rfl
    rw [hsmul, intensityMap_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hpdf]; rw [hest_unbiased (t • θ₀) hmem k₀, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- No measurable estimator with finite second moment at `θ₀ ∈ complexParamRelInterior M`
(`1 ≤ M`) is unbiased on `complexNormalizedParamSet M`. -/
theorem not_exists_unbiased_complex_estimator_on_normalizedSet {M N : ℕ} (hM : 1 ≤ M) {σ : ℝ}
    (hσ : 0 < σ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    (hest_unbiased : IsUnbiasedComplexEstimator σ Φ (complexNormalizedParamSet M) est)
    {θ₀ : EuclideanSpace ℝ (Fin (2 * M))} (hθ₀ : θ₀ ∈ complexParamRelInterior M)
    (hest_sq : ∀ i : Fin (2 * M), MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * complexIntensityPdf σ Φ θ₀ y) MeasureTheory.volume) : False :=
  not_exists_unbiased_complex_estimator_with_finite_second_moment hM hσ Φ hθ₀ est hest_meas
    (fun θ hθ ↦ hest_unbiased θ (complexParamRelInterior_subset_complexNormalizedParamSet M hθ))
    hest_sq

end ComplexErrataAndImpossibility

end Papers.arxiv_1302_4618

end
