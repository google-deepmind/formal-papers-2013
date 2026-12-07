module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhong, Wenyi Zhang, Martin Haenggi,
   "Managing Interference Correlation Through Random Medium Access", arXiv:1304.1851 (v2),
   https://arxiv.org/abs/1304.1851, DOI: https://doi.org/10.1109/TWC.2013.122313.131613.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1304_1851.Defs
public import Papers.arxiv_1304_1851.DtsRadial
public import Papers.arxiv_1304_1851.SlotChannel
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-!
# Infinite-Configuration Rayleigh-MAC Slot Laws and Local Delay Mixture Bridges

Extends the finite-set Rayleigh-fading and random-MAC single-slot probability space of
`Papers.arxiv_1304_1851.SlotChannel` to arbitrary locally finite `PointConfig` realizations
`ω : PointConfig (ℝ^d)` via `Measure.infinitePi`, proving exact agreement with
`fhmaCondSuccessProb`, `boundedFhmaCondSuccessProb`, and `alohaCondSuccessProb`, almost-sure
interference summability and `{θ < SINR}` bridges on `palmPoissonConfigMeasure`, and direct
identifications with `fhmaLocalDelayMeasure`, `alohaLocalDelayMeasure`, and
`boundedFhmaLocalDelayMeasure`.

## Main declarations

- Countable-product `[0, 1]`-bounded integration: `countable_pts_pointConfig`,
  `lintegral_infinitePi_tprod_of_le_one`.
- Infinite-configuration FHMA and bounded-FHMA slot laws:
  `fhmaSlotMeasure`, `fhmaSlotFadingInf`, `fhmaSlotSubbandInf`, `fhmaSlotCaptureSet`,
  `fhmaSlotMeasure_capture_eq_fhmaCondSuccessProb`,
  `fhmaSlotMeasure_real_capture_eq_fhmaCondSuccessProb`,
  `boundedFhmaSlotMeasure_capture_eq_boundedFhmaCondSuccessProb`,
  `boundedFhmaSlotMeasure_real_capture_eq_boundedFhmaCondSuccessProb`.
- Infinite-configuration ALOHA slot law:
  `alohaSlotMeasure`, `alohaSlotFadingInf`, `alohaSlotActiveInf`, `alohaSlotCaptureSet`,
  `alohaSlotMeasure_capture_eq_alohaCondSuccessProb`,
  `alohaSlotMeasure_real_capture_eq_alohaCondSuccessProb`.
- Almost-sure PPP summability, `{θ < SINR}` bridges, and `LocalDelayMeasure` identifications:
  `ae_summable_norm_neg_rpow_palmPoissonConfigMeasure`,
  `fhmaSlotMeasure_real_sinr_gt_ae_palm`, `boundedFhmaSlotMeasure_real_sinr_gt_ae_palm`,
  `alohaSlotMeasure_real_sinr_gt_ae_palm`,
  `fhmaLocalDelayMeasure_eq_slotCapture_mixture`, `alohaLocalDelayMeasure_eq_slotCapture_mixture`,
  `boundedFhmaLocalDelayMeasure_eq_slotCapture_mixture`,
  `fhmaLocalDelayMeasure_eq_sinr_mixture`, `alohaLocalDelayMeasure_eq_sinr_mixture`,
  `boundedFhmaLocalDelayMeasure_eq_sinr_mixture`.
-/

noncomputable section

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_1304_1851

/-! ### 1. Countable infinite-product integration of `[0, 1]`-bounded factors -/

/-- Every locally finite point configuration in `ℝ^d` has a countable support set. -/
public theorem countable_pts_pointConfig {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ω.pts.Countable := by
  have huniv : (univ : Set (EuclideanSpace ℝ (Fin d))) =
      ⋃ n : ℕ, Metric.closedBall 0 (n : ℝ) := by
    ext x
    simp only [mem_univ, mem_iUnion, mem_closedBall, dist_zero_right, true_iff]
    exact exists_nat_ge ‖x‖
  have hω : ω.pts = ⋃ n : ℕ, ω.pts ∩ Metric.closedBall 0 (n : ℝ) := by
    rw [← inter_iUnion, ← huniv, inter_univ]
  rw [hω]
  exact countable_iUnion fun n ↦ (ω.finite_inter Metric.isBounded_closedBall).countable

private lemma tprod_ennreal_eq_iInf_finset {ι : Type*} {a : ι → ℝ≥0∞} (ha : ∀ i, a i ≤ 1) :
    (∏' i : ι, a i) = ⨅ s : Finset ι, ∏ i ∈ s, a i := by
  classical
  have hanti : Antitone fun s : Finset ι ↦ ∏ i ∈ s, a i := by
    intro s t hst
    dsimp only
    rw [← Finset.prod_sdiff hst]
    exact mul_le_of_le_one_left' (Finset.prod_le_one fun i _ ↦ ha i)
  exact HasProd.tprod_eq (tendsto_atTop_iInf hanti)

private lemma tprod_ennreal_eq_iInf_exhaustion {ι : Type*} {a : ι → ℝ≥0∞} (ha : ∀ i, a i ≤ 1)
    {t : ℕ → Finset ι} (ht_mono : Monotone t) (ht_cov : ∀ i, ∃ n, i ∈ t n) :
    (∏' i : ι, a i) = ⨅ n : ℕ, ∏ i ∈ t n, a i := by
  classical
  rw [tprod_ennreal_eq_iInf_finset ha]
  refine le_antisymm (le_iInf fun n ↦ iInf_le _ (t n)) (le_iInf fun s ↦ ?_)
  have hex : ∃ n : ℕ, s ⊆ t n := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | @insert x s hx ih =>
      obtain ⟨n₁, hn₁⟩ := ih
      obtain ⟨n₂, hn₂⟩ := ht_cov x
      refine ⟨max n₁ n₂, Finset.insert_subset_iff.mpr ⟨ht_mono (le_max_right _ _) hn₂, ?_⟩⟩
      exact hn₁.trans (ht_mono (le_max_left _ _))
  obtain ⟨n, hn⟩ := hex
  have hle : ∏ i ∈ t n, a i ≤ ∏ i ∈ s, a i := by
    rw [← Finset.prod_sdiff hn]
    exact mul_le_of_le_one_left' (Finset.prod_le_one fun i _ ↦ ha i)
  exact (iInf_le _ n).trans hle

private lemma exists_monotone_finset_exhaustion (ι : Type*) [Countable ι] [Nonempty ι] :
    ∃ t : ℕ → Finset ι, Monotone t ∧ ∀ i : ι, ∃ n : ℕ, i ∈ t n := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  refine ⟨fun n ↦ (Finset.range n).image e,
    fun _ _ hmn ↦ Finset.image_subset_image (Finset.range_mono hmn), fun i ↦ ?_⟩
  obtain ⟨k, rfl⟩ := he i
  exact ⟨k + 1, Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self k))⟩

private lemma measurable_tprod_infinitePi {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hf1 : ∀ i ω, f i ω ≤ 1) :
    Measurable fun ω : Ω ↦ ∏' i : ι, f i ω := by
  classical
  by_cases hem : IsEmpty ι
  · simp
  · have : Nonempty ι := not_isEmpty_iff.mp hem
    obtain ⟨t, ht_mono, ht_cov⟩ := exists_monotone_finset_exhaustion ι
    have hEq : (fun ω : Ω ↦ ∏' i : ι, f i ω) = fun ω : Ω ↦ ⨅ n : ℕ, ∏ i ∈ t n, f i ω := by
      ext ω
      exact tprod_ennreal_eq_iInf_exhaustion (fun i ↦ hf1 i ω) ht_mono ht_cov
    rw [hEq]
    exact Measurable.iInf fun n ↦
      Finset.measurable_prod (t n) fun i _ ↦ hf i

private lemma one_sub_iInf_eq_iSup_one_sub {ι : Type*} (b : ι → ℝ≥0∞) :
    1 - ⨅ n, b n = ⨆ n, (1 - b n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ tsub_le_tsub_left (iInf_le b n) 1)
  have h1 : 1 - ⨆ m, (1 - b m) ≤ ⨅ n, b n := by
    refine le_iInf fun n ↦ ?_
    rw [tsub_le_iff_right, add_comm, ← tsub_le_iff_right]
    exact le_iSup (fun m ↦ 1 - b m) n
  rw [tsub_le_iff_right] at h1
  rwa [tsub_le_iff_right, add_comm]

private lemma lintegral_pi_prod_of_le_one {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (i : ι) → X i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (hf1 : ∀ i q, f i q ≤ 1) :
    ∫⁻ y : Π i, X i, (∏ i, f i (y i)) ∂Measure.pi μ = ∏ i, ∫⁻ q, f i q ∂μ i := by
  have htop : ∀ i q, f i q ≠ ⊤ := fun i q ↦ ((hf1 i q).trans_lt ENNReal.one_lt_top).ne
  have hint_prod : Integrable (fun y : Π i, X i ↦ ∏ i, (f i (y i)).toReal) (Measure.pi μ) := by
    refine Integrable.fintype_prod_dep (𝕜 := ℝ) (f := fun i q ↦ (f i q).toReal) (μ := μ)
      fun i ↦ ?_
    exact Integrable.of_bound ((hf i).ennreal_toReal.aestronglyMeasurable) 1
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hf1 i q))
  have hLHS : ENNReal.ofReal (∫ y : Π i, X i, (∏ i, (f i (y i)).toReal) ∂Measure.pi μ) =
      ∫⁻ y : Π i, X i, (∏ i, f i (y i)) ∂Measure.pi μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_prod
      (Eventually.of_forall fun y ↦ Finset.prod_nonneg fun i _ ↦ ENNReal.toReal_nonneg)]
    congr 1; ext y
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ ENNReal.toReal_nonneg]
    refine Finset.prod_congr rfl fun i _ ↦ ENNReal.ofReal_toReal (htop i (y i))
  have hRHS : ENNReal.ofReal (∏ i, ∫ q, (f i q).toReal ∂μ i) = ∏ i, ∫⁻ q, f i q ∂μ i := by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : Integrable (fun q ↦ (f i q).toReal) (μ i) :=
      Integrable.of_bound ((hf i).ennreal_toReal.aestronglyMeasurable) 1
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hf1 i q))
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    congr 1; ext q
    exact ENNReal.ofReal_toReal (htop i q)
  rw [← hLHS, ← hRHS]
  congr 1
  exact integral_fintype_prod_eq_prod (fun i q ↦ (f i q).toReal)

private lemma lintegral_infinitePi_tprod_of_le_one {ι : Type*} [Countable ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (μ : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (i : ι) → X i → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (hf1 : ∀ i q, f i q ≤ 1) :
    ∫⁻ η : Π i, X i, (∏' i : ι, f i (η i)) ∂Measure.infinitePi μ =
      ∏' i : ι, ∫⁻ q, f i q ∂μ i := by
  classical
  by_cases hem : IsEmpty ι
  · simp
  · have : Nonempty ι := not_isEmpty_iff.mp hem
    obtain ⟨t, ht_mono, ht_cov⟩ := exists_monotone_finset_exhaustion ι
    have hc1 : ∀ i : ι, ∫⁻ q, f i q ∂μ i ≤ 1 := fun i ↦
      (lintegral_mono (hf1 i)).trans (by simp)
    have hRHS_cov : (∏' i : ι, ∫⁻ q, f i q ∂μ i) = ⨅ n : ℕ, ∏ i ∈ t n, ∫⁻ q, f i q ∂μ i :=
      tprod_ennreal_eq_iInf_exhaustion hc1 ht_mono ht_cov
    have hLHS_cov : ∀ η : Π i, X i,
        (∏' i : ι, f i (η i)) = ⨅ n : ℕ, ∏ i ∈ t n, f i (η i) := fun η ↦
      tprod_ennreal_eq_iInf_exhaustion (fun i ↦ hf1 i (η i)) ht_mono ht_cov
    have hanti_η : ∀ η : Π i, X i, Antitone fun n : ℕ ↦ ∏ i ∈ t n, f i (η i) := by
      intro η m n hmn
      dsimp only
      rw [← Finset.prod_sdiff (ht_mono hmn)]
      exact mul_le_of_le_one_left' (Finset.prod_le_one fun i _ ↦ hf1 i (η i))
    have hmono_sub : Monotone fun (n : ℕ) (η : Π i, X i) ↦ 1 - ∏ i ∈ t n, f i (η i) :=
      fun m n hmn η ↦ tsub_le_tsub_left (hanti_η η hmn) 1
    have hmeas_n : ∀ n : ℕ, Measurable fun η : Π i, X i ↦ ∏ i ∈ t n, f i (η i) := fun n ↦
      Finset.measurable_prod (t n) fun i _ ↦ (hf i).comp (measurable_pi_apply i)
    have hle_n : ∀ (n : ℕ) (η : Π i, X i), ∏ i ∈ t n, f i (η i) ≤ 1 := fun n η ↦
      Finset.prod_le_one fun i _ ↦ hf1 i (η i)
    have hfin : ∀ n : ℕ, ∫⁻ η : Π i, X i, (∏ i ∈ t n, f i (η i)) ∂Measure.infinitePi μ =
        ∏ i ∈ t n, ∫⁻ q, f i q ∂μ i := fun n ↦ by
      let g : (Π i : ↥(t n), X i.1) → ℝ≥0∞ := fun y ↦ ∏ i : ↥(t n), f i.1 (y i)
      have hg_meas : Measurable g :=
        Finset.measurable_prod Finset.univ fun (i : ↥(t n)) _ ↦
          (hf i.1).comp (measurable_pi_apply i)
      have hLHS_n : ∫⁻ η : Π i, X i, (∏ i ∈ t n, f i (η i)) ∂Measure.infinitePi μ =
          ∫⁻ η : Π i, X i, g ((t n).restrict η) ∂Measure.infinitePi μ := by
        refine lintegral_congr fun η ↦ ?_
        dsimp [g]
        exact (Finset.prod_coe_sort (t n) (fun i ↦ f i (η i))).symm
      rw [hLHS_n, lintegral_restrict_infinitePi μ hg_meas]
      have hpi := lintegral_pi_prod_of_le_one (fun i : ↥(t n) ↦ μ i.1) (fun i ↦ hf i.1)
        (fun i ↦ hf1 i.1)
      change ∫⁻ y : (Π i : ↥(t n), X i.1), (∏ i : ↥(t n), f i.1 (y i))
          ∂Measure.pi (fun i : ↥(t n) ↦ μ i.1) = ∏ i ∈ t n, ∫⁻ q, f i q ∂μ i
      rw [hpi]
      exact Finset.prod_coe_sort (t n) (fun i ↦ ∫⁻ q, f i q ∂μ i)
    have hcomp : ∫⁻ η : Π i, X i, (1 - ∏' i : ι, f i (η i)) ∂Measure.infinitePi μ =
        1 - ∏' i : ι, ∫⁻ q, f i q ∂μ i := by
      have hfun : (fun η : Π i, X i ↦ 1 - ∏' i : ι, f i (η i)) =
          fun η ↦ ⨆ n : ℕ, (1 - ∏ i ∈ t n, f i (η i)) := by
        ext η
        rw [hLHS_cov η, one_sub_iInf_eq_iSup_one_sub]
      rw [hfun, lintegral_iSup (f := fun n (η : Π i, X i) ↦ 1 - ∏ i ∈ t n, f i (η i))
        (fun n ↦ measurable_const.sub (hmeas_n n)) hmono_sub]
      have hstep : ∀ n : ℕ, ∫⁻ η : Π i, X i, (1 - ∏ i ∈ t n, f i (η i)) ∂Measure.infinitePi μ =
          1 - ∏ i ∈ t n, ∫⁻ q, f i q ∂μ i := fun n ↦ by
        rw [lintegral_sub (f := fun _ ↦ (1 : ℝ≥0∞)) (hmeas_n n) _ (Eventually.of_forall (hle_n n))]
        · simp [hfin n]
        · exact ((lintegral_mono (hle_n n)).trans_lt (by simp)).ne
      simp_rw [hstep, hRHS_cov, one_sub_iInf_eq_iSup_one_sub]
    have hLHS_le : ∫⁻ η : Π i, X i, (∏' i : ι, f i (η i)) ∂Measure.infinitePi μ ≤ 1 := by
      calc ∫⁻ η : Π i, X i, (∏' i : ι, f i (η i)) ∂Measure.infinitePi μ
          ≤ ∫⁻ _ : Π i, X i, 1 ∂Measure.infinitePi μ := by
            refine lintegral_mono fun η ↦ ?_
            rw [hLHS_cov η]
            exact (iInf_le _ 0).trans (hle_n 0 η)
        _ = 1 := by simp
    have hRHS_le : (∏' i : ι, ∫⁻ q, f i q ∂μ i) ≤ 1 := by
      rw [hRHS_cov]
      exact (iInf_le _ 0).trans (Finset.prod_le_one fun i _ ↦ hc1 i)
    have hsub : 1 - ∫⁻ η : Π i, X i, (∏' i : ι, f i (η i)) ∂Measure.infinitePi μ =
        1 - ∏' i : ι, ∫⁻ q, f i q ∂μ i := by
      have hmeas_tprod : Measurable fun η : Π i, X i ↦ ∏' i : ι, f i (η i) :=
        measurable_tprod_infinitePi (fun i ↦ (hf i).comp (measurable_pi_apply i))
          fun i η ↦ hf1 i (η i)
      have hls := lintegral_sub (μ := Measure.infinitePi μ) (f := fun _ ↦ (1 : ℝ≥0∞))
        hmeas_tprod
        (((lintegral_mono fun η ↦ (hLHS_cov η ▸ (iInf_le _ 0).trans (hle_n 0 η))).trans_lt
          (by simp)).ne)
        (Eventually.of_forall fun η ↦ by
          change ∏' i, f i (η i) ≤ 1
          rw [hLHS_cov η]
          exact (iInf_le _ 0).trans (hle_n 0 η))
      simp only [lintegral_const, measure_univ, mul_one] at hls
      exact hls.symm.trans hcomp
    have h1 : (1 - ∫⁻ η : Π i, X i, (∏' i : ι, f i (η i)) ∂Measure.infinitePi μ) +
        ∫⁻ η : Π i, X i, (∏' i : ι, f i (η i)) ∂Measure.infinitePi μ =
        (1 - ∏' i : ι, ∫⁻ q, f i q ∂μ i) + ∏' i : ι, ∫⁻ q, f i q ∂μ i := by
      rw [tsub_add_cancel_of_le hLHS_le, tsub_add_cancel_of_le hRHS_le]
    rw [hsub] at h1
    have hne_top : (1 - ∏' i : ι, ∫⁻ q, f i q ∂μ i) ≠ ⊤ :=
      (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
    exact (ENNReal.add_right_inj hne_top).mp h1

/-! ### 2. Infinite-configuration FHMA and bounded-FHMA slot laws -/

/-- Explicit product probability law of i.i.d. unit-mean exponential Rayleigh fadings and i.i.d.
uniform `Fin N` sub-band choices for the desired transmitter `x₀` and all interferers
`ω.erasePt x₀` of an arbitrary locally finite `PointConfig`. -/
@[expose] public def fhmaSlotMeasure {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    Measure (ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N)) :=
  (expMeasure 1).prod ((uniformOn univ).prod
    (Measure.infinitePi fun _ : ↥(ω.erasePt x₀).pts ↦
      (expMeasure 1).prod (uniformOn univ)))

/-- Definitional expansion of `fhmaSlotMeasure`. -/
public theorem fhmaSlotMeasure_def {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    fhmaSlotMeasure ω x₀ N =
      (expMeasure 1).prod ((uniformOn univ).prod
        (Measure.infinitePi fun _ : ↥(ω.erasePt x₀).pts ↦
          (expMeasure 1).prod (uniformOn univ))) :=
  rfl

/-- `fhmaSlotMeasure ω x₀ N` is a probability measure whenever `N ≥ 1`. -/
public instance instIsProbabilityMeasureFhmaSlotMeasure {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ)
    [NeZero N] : IsProbabilityMeasure (fhmaSlotMeasure ω x₀ N) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  rw [fhmaSlotMeasure_def]
  infer_instance

/-- Fading field on `ℝ^d` induced by an outcome of `fhmaSlotMeasure ω x₀ N`. -/
@[expose] public def fhmaSlotFadingInf {d N : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if z = x₀ then η.1 else if hz : z ∈ (ω.erasePt x₀).pts then (η.2.2 ⟨z, hz⟩).1 else 0

/-- Sub-band field on `ℝ^d` induced by an outcome of `fhmaSlotMeasure ω x₀ N`. -/
@[expose] public def fhmaSlotSubbandInf {d N : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N))
    (z : EuclideanSpace ℝ (Fin d)) : Fin N := by
  classical
  exact if z = x₀ then η.2.1 else if hz : z ∈ (ω.erasePt x₀).pts then (η.2.2 ⟨z, hz⟩).2 else η.2.1

/-- Unapplied definitional equation for `fhmaSlotFadingInf`. -/
public theorem fhmaSlotFadingInf_def {d N : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) :
    fhmaSlotFadingInf (N := N) ω x₀ = fun η z ↦ by
      classical
      exact if z = x₀ then η.1
        else if hz : z ∈ (ω.erasePt x₀).pts then (η.2.2 ⟨z, hz⟩).1 else 0 :=
  rfl

/-- Unapplied definitional equation for `fhmaSlotSubbandInf`. -/
public theorem fhmaSlotSubbandInf_def {d N : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) :
    fhmaSlotSubbandInf (N := N) ω x₀ = fun η z ↦ by
      classical
      exact if z = x₀ then η.2.1
        else if hz : z ∈ (ω.erasePt x₀).pts then (η.2.2 ⟨z, hz⟩).2 else η.2.1 :=
  rfl

private lemma fhmaSlotFadingInf_self {d N : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N)) :
    fhmaSlotFadingInf ω x₀ η x₀ = η.1 := by
  simp [fhmaSlotFadingInf]

private lemma fhmaSlotSubbandInf_self {d N : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N)) :
    fhmaSlotSubbandInf ω x₀ η x₀ = η.2.1 := by
  simp [fhmaSlotSubbandInf]

private lemma fhmaSlotFadingInf_mem {d N : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N))
    (x : (ω.erasePt x₀).pts) :
    fhmaSlotFadingInf ω x₀ η x.1 = (η.2.2 x).1 := by
  have hne : x.1 ≠ x₀ := (by simpa [PointConfig.pts_erasePt] using x.2 : x.1 ∈ ω.pts \ {x₀}).2
  dsimp only [fhmaSlotFadingInf]
  split_ifs with h1 _ <;> [exact absurd h1 hne; rfl; exact absurd x.2 ‹_›]

private lemma fhmaSlotSubbandInf_mem {d N : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N))
    (x : (ω.erasePt x₀).pts) :
    fhmaSlotSubbandInf ω x₀ η x.1 = (η.2.2 x).2 := by
  have hne : x.1 ≠ x₀ := (by simpa [PointConfig.pts_erasePt] using x.2 : x.1 ∈ ω.pts \ {x₀}).2
  dsimp only [fhmaSlotSubbandInf]
  split_ifs with h1 _ <;> [exact absurd h1 hne; rfl; exact absurd x.2 ‹_›]

/-- Single-slot `ℝ≥0∞` FHMA capture event under arbitrary path-loss profile `l` for any locally
finite point configuration `ω`. -/
@[expose] public def fhmaSlotCaptureSet {d N : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (l : EuclideanSpace ℝ (Fin d) → ℝ) (l₀ θ W N₀ : ℝ) :
    Set (ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N)) :=
  {η | ENNReal.ofReal (θ * (W * N₀ / (N : ℝ))) +
      ENNReal.ofReal θ *
        (∑' x : (ω.erasePt x₀).pts,
          if fhmaSlotSubbandInf ω x₀ η x.1 = fhmaSlotSubbandInf ω x₀ η x₀ then
            ENNReal.ofReal (fhmaSlotFadingInf ω x₀ η x.1 * l x.1) else 0) <
    ENNReal.ofReal (fhmaSlotFadingInf ω x₀ η x₀ * l₀)}

/-- Definitional expansion of `fhmaSlotCaptureSet`. -/
public theorem fhmaSlotCaptureSet_def {d N : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (l : EuclideanSpace ℝ (Fin d) → ℝ) (l₀ θ W N₀ : ℝ) :
    fhmaSlotCaptureSet (N := N) ω x₀ l l₀ θ W N₀ =
      {η | ENNReal.ofReal (θ * (W * N₀ / (N : ℝ))) +
          ENNReal.ofReal θ *
            (∑' x : (ω.erasePt x₀).pts,
              if fhmaSlotSubbandInf ω x₀ η x.1 = fhmaSlotSubbandInf ω x₀ η x₀ then
                ENNReal.ofReal (fhmaSlotFadingInf ω x₀ η x.1 * l x.1) else 0) <
        ENNReal.ofReal (fhmaSlotFadingInf ω x₀ η x₀ * l₀)} :=
  rfl

private lemma expMeasure_one_ennreal_capture_slice {l₀ : ℝ} (hl₀ : 0 < l₀) (J : ℝ≥0∞) :
    (expMeasure 1) {h₀ : ℝ | J < ENNReal.ofReal (h₀ * l₀)} =
      (ENNReal.expNeg (ENNReal.ofReal l₀⁻¹ * J) : ℝ≥0∞) := by
  by_cases hJ : J = ⊤
  · subst hJ
    have hset : {h₀ : ℝ | (⊤ : ℝ≥0∞) < ENNReal.ofReal (h₀ * l₀)} = ∅ := by
      ext h₀
      simp [not_top_lt]
    have hne : ENNReal.ofReal l₀⁻¹ ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hl₀)
    rw [hset, measure_empty, ENNReal.mul_top hne, ENNReal.expNeg_top, ENNReal.coe_zero]
  · have hnn : 0 ≤ J.toReal * l₀⁻¹ := mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr hl₀.le)
    have hnn' : 0 ≤ l₀⁻¹ * J.toReal := mul_nonneg (inv_nonneg.mpr hl₀.le) ENNReal.toReal_nonneg
    have hset : {h₀ : ℝ | J < ENNReal.ofReal (h₀ * l₀)} = Ioi (J.toReal * l₀⁻¹) := by
      ext h₀
      change J < ENNReal.ofReal (h₀ * l₀) ↔ J.toReal * l₀⁻¹ < h₀
      conv_lhs => rw [← ENNReal.ofReal_toReal hJ]
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]
      exact (div_lt_iff₀ hl₀).symm.trans (by rw [div_eq_mul_inv])
    rw [hset, TauCeti.Probability.measure_Ioi_expMeasure one_pos]
    simp only [hnn, ↓reduceIte, one_mul]
    let r : ℝ≥0 := ⟨l₀⁻¹ * J.toReal, hnn'⟩
    have hprod : ENNReal.ofReal l₀⁻¹ * J = (r : ℝ≥0∞) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hJ]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hl₀.le), ENNReal.ofReal_eq_coe_nnreal hnn']
      rfl
    have hcoe : (r : ℝ) = J.toReal * l₀⁻¹ := mul_comm l₀⁻¹ J.toReal
    rw [hprod, ENNReal.expNeg_coe, hcoe]
    rfl

private lemma measurable_tsum_countable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable fun ω : Ω ↦ ∑' i : ι, f i ω := by
  classical
  by_cases hem : IsEmpty ι
  · simp
  · have : Nonempty ι := not_isEmpty_iff.mp hem
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    let t : ℕ → Finset ι := fun n ↦ (Finset.range n).image e
    have ht_mono : Monotone t := fun m n hmn ↦
      Finset.image_subset_image (Finset.range_mono hmn)
    have ht_cov : ∀ i : ι, ∃ n : ℕ, i ∈ t n := fun i ↦ by
      obtain ⟨k, rfl⟩ := he i
      exact ⟨k + 1, Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self k))⟩
    have hEq : (fun ω : Ω ↦ ∑' i : ι, f i ω) = fun ω ↦ ⨆ n : ℕ, ∑ i ∈ t n, f i ω := by
      ext ω
      rw [tsum_eq_iSup_sum]
      refine le_antisymm (iSup_le fun s ↦ ?_)
        (iSup_le fun n ↦ le_iSup (fun s : Finset ι ↦ ∑ a ∈ s, f a ω) (t n))
      have hex : ∃ n : ℕ, s ⊆ t n := by
        induction s using Finset.induction_on with
        | empty => exact ⟨0, Finset.empty_subset _⟩
        | @insert x s hx ih =>
          obtain ⟨n₁, hn₁⟩ := ih
          obtain ⟨n₂, hn₂⟩ := ht_cov x
          exact ⟨max n₁ n₂, Finset.insert_subset_iff.mpr
            ⟨ht_mono (le_max_right _ _) hn₂, hn₁.trans (ht_mono (le_max_left _ _))⟩⟩
      obtain ⟨n, hn⟩ := hex
      exact le_iSup_of_le n (Finset.sum_le_sum_of_subset hn)
    rw [hEq]
    exact Measurable.iSup fun n ↦ Finset.measurable_sum (t n) fun i _ ↦ hf i

private lemma measurableSet_fhmaSlotCaptureSet {d N : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (l : EuclideanSpace ℝ (Fin d) → ℝ) (l₀ θ W N₀ : ℝ) :
    MeasurableSet (fhmaSlotCaptureSet (N := N) ω x₀ l l₀ θ W N₀) := by
  have : Countable (ω.erasePt x₀).pts := (countable_pts_pointConfig _).to_subtype
  have hLHS : Measurable fun η : ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N) ↦
      ENNReal.ofReal (θ * (W * N₀ / (N : ℝ))) +
        ENNReal.ofReal θ *
          (∑' x : (ω.erasePt x₀).pts,
            if fhmaSlotSubbandInf ω x₀ η x.1 = fhmaSlotSubbandInf ω x₀ η x₀ then
              ENNReal.ofReal (fhmaSlotFadingInf ω x₀ η x.1 * l x.1) else 0) := by
    refine Measurable.const_add (Measurable.const_mul ?_ (ENNReal.ofReal θ))
      (ENNReal.ofReal (θ * (W * N₀ / (N : ℝ))))
    have hterm : ∀ x : (ω.erasePt x₀).pts,
        Measurable fun η : ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N) ↦
          if fhmaSlotSubbandInf ω x₀ η x.1 = fhmaSlotSubbandInf ω x₀ η x₀ then
            ENNReal.ofReal (fhmaSlotFadingInf ω x₀ η x.1 * l x.1) else 0 := fun x ↦ by
      have hrew : (fun η : ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N) ↦
            if fhmaSlotSubbandInf ω x₀ η x.1 = fhmaSlotSubbandInf ω x₀ η x₀ then
              ENNReal.ofReal (fhmaSlotFadingInf ω x₀ η x.1 * l x.1) else 0) =
          fun η ↦ if (η.2.2 x).2 = η.2.1 then ENNReal.ofReal ((η.2.2 x).1 * l x.1) else 0 := by
        ext η
        rw [fhmaSlotSubbandInf_mem, fhmaSlotSubbandInf_self, fhmaSlotFadingInf_mem]
      rw [hrew]
      have hset : MeasurableSet
          {η : ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N) | (η.2.2 x).2 = η.2.1} :=
        measurableSet_eq_fun (measurable_snd.comp ((measurable_pi_apply x).comp
          (measurable_snd.comp measurable_snd))) (measurable_fst.comp measurable_snd)
      exact Measurable.ite hset
        (((measurable_fst.comp ((measurable_pi_apply x).comp
          (measurable_snd.comp measurable_snd))).mul_const (l x.1)).ennreal_ofReal)
        measurable_const
    exact measurable_tsum_countable hterm
  have hRHS : Measurable fun η : ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N) ↦
      ENNReal.ofReal (fhmaSlotFadingInf ω x₀ η x₀ * l₀) := by
    have hrew : (fun η : ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N) ↦
          ENNReal.ofReal (fhmaSlotFadingInf ω x₀ η x₀ * l₀)) =
        fun η ↦ ENNReal.ofReal (η.1 * l₀) := by
      ext η; rw [fhmaSlotFadingInf_self]
    rw [hrew]
    exact (measurable_fst.mul_const l₀).ennreal_ofReal
  exact measurableSet_lt hLHS hRHS

private lemma fhma_link_lintegral_expNeg (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 ≤ s) (b₀ : Fin N) :
    ∫⁻ q : ℝ × Fin N,
        (ENNReal.expNeg (if q.2 = b₀ then ENNReal.ofReal (s * q.1) else 0) : ℝ≥0∞)
        ∂((expMeasure 1).prod (uniformOn univ)) =
      ENNReal.ofReal ((1 / (N : ℝ)) * (1 / (1 + s)) + ((N : ℝ) - 1) / (N : ℝ)) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  let g : ℝ × Fin N → ℝ := fun q ↦ Real.exp (-(if q.2 = b₀ then s * q.1 else 0))
  have hg_meas : Measurable g := by
    have hset : MeasurableSet {q : ℝ × Fin N | q.2 = b₀} :=
      measurableSet_eq_fun measurable_snd measurable_const
    exact (Measurable.ite hset (measurable_const.mul measurable_fst) measurable_const).neg.exp
  have hae_pos : ∀ᵐ q : ℝ × Fin N ∂((expMeasure 1).prod (uniformOn univ)), 0 < q.1 :=
    (measurePreserving_fst (μ := expMeasure 1) (ν := uniformOn univ)).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)
  have hae_eq : (fun q : ℝ × Fin N ↦
        (ENNReal.expNeg (if q.2 = b₀ then ENNReal.ofReal (s * q.1) else 0) : ℝ≥0∞)) =ᵐ[
        (expMeasure 1).prod (uniformOn univ)]
      fun q ↦ ENNReal.ofReal (g q) := by
    filter_upwards [hae_pos] with q hq
    by_cases hb : q.2 = b₀
    · simp only [g, hb, ↓reduceIte]
      have hnn : 0 ≤ s * q.1 := mul_nonneg hs hq.le
      rw [ENNReal.ofReal_eq_coe_nnreal hnn, ENNReal.expNeg_coe]
      rfl
    · simp [g, hb]
  have hg_int : Integrable g ((expMeasure 1).prod (uniformOn univ)) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hae_pos] with q hq
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    by_cases hb : q.2 = b₀
    · simp only [hb, ↓reduceIte, neg_nonpos]; exact mul_nonneg hs hq.le
    · simp [hb]
  rw [lintegral_congr_ae hae_eq,
    ← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact congrArg ENNReal.ofReal (integral_fhma_link_laplace N b₀ hs)

private lemma fhmaSlotMeasure_capture_pathLoss_eq {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (N : ℕ) [NeZero N] {l₀ θ W N₀ : ℝ} (hl₀ : 0 < l₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (l : EuclideanSpace ℝ (Fin d) → ℝ) (hl : ∀ x, 0 ≤ l x) :
    (fhmaSlotMeasure ω x₀ N) (fhmaSlotCaptureSet ω x₀ l l₀ θ W N₀) =
      ENNReal.ofReal (Real.exp (-(θ * l₀⁻¹ * W * N₀ / (N : ℝ)))) *
        ∏' x : (ω.erasePt x₀).pts,
          ENNReal.ofReal ((1 / (N : ℝ)) * (1 / (1 + θ * l₀⁻¹ * l x.1)) +
            ((N : ℝ) - 1) / (N : ℝ)) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  have : Countable (ω.erasePt x₀).pts := (countable_pts_pointConfig _).to_subtype
  let P_inf : Measure (↥(ω.erasePt x₀).pts → ℝ × Fin N) :=
    Measure.infinitePi fun _ : ↥(ω.erasePt x₀).pts ↦ (expMeasure 1).prod (uniformOn univ)
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(θ * l₀⁻¹ * W * N₀ / (N : ℝ))))
  have hc₀ : c₀ =
      (ENNReal.expNeg (ENNReal.ofReal l₀⁻¹ * ENNReal.ofReal (θ * (W * N₀ / (N : ℝ)))) : ℝ≥0∞) := by
    have hnn : 0 ≤ l₀⁻¹ * (θ * (W * N₀ / (N : ℝ))) :=
      mul_nonneg (inv_nonneg.mpr hl₀.le) (mul_nonneg hθ (div_nonneg (mul_nonneg hW hN₀)
        (Nat.cast_nonneg N)))
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hl₀.le), ENNReal.ofReal_eq_coe_nnreal hnn,
      ENNReal.expNeg_coe]
    have heq : -(θ * l₀⁻¹ * W * N₀ / (N : ℝ)) = -(l₀⁻¹ * (θ * (W * N₀ / (N : ℝ)))) := by ring
    dsimp only [c₀]
    rw [heq]; rfl
  let fac : Fin N → (x : (ω.erasePt x₀).pts) → (ℝ × Fin N) → ℝ≥0∞ := fun b₀ x q ↦
    (ENNReal.expNeg (if q.2 = b₀ then ENNReal.ofReal (θ * l₀⁻¹ * l x.1 * q.1) else 0) : ℝ≥0∞)
  have hfac_meas : ∀ b₀ x, Measurable (fac b₀ x) := fun b₀ x ↦ by
    have hset : MeasurableSet {q : ℝ × Fin N | q.2 = b₀} :=
      measurableSet_eq_fun measurable_snd measurable_const
    exact ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp
      (Measurable.ite hset ((measurable_const.mul measurable_fst).ennreal_ofReal) measurable_const))
  have hfac_le : ∀ b₀ x q, fac b₀ x q ≤ 1 := fun _ _ _ ↦ ENNReal.coe_le_one_iff.mpr
    (ENNReal.expNeg_le_one _)
  rw [fhmaSlotMeasure_def, Measure.prod_apply_symm
    (measurableSet_fhmaSlotCaptureSet ω x₀ l l₀ θ W N₀)]
  have hslice : (fun z : Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N) ↦
        (expMeasure 1) ((fun h₀ ↦ (h₀, z)) ⁻¹' fhmaSlotCaptureSet ω x₀ l l₀ θ W N₀)) =
      fun z ↦ c₀ * ∏' x : (ω.erasePt x₀).pts, fac z.1 x (z.2 x) := by
    ext z
    let J : ℝ≥0∞ := ENNReal.ofReal (θ * (W * N₀ / (N : ℝ))) +
      ENNReal.ofReal θ * ∑' x : (ω.erasePt x₀).pts,
        if (z.2 x).2 = z.1 then ENNReal.ofReal ((z.2 x).1 * l x.1) else 0
    have hset : ((fun h₀ ↦ (h₀, z)) ⁻¹' fhmaSlotCaptureSet ω x₀ l l₀ θ W N₀) =
        {h₀ : ℝ | J < ENNReal.ofReal (h₀ * l₀)} := by
      ext h₀
      change ENNReal.ofReal (θ * (W * N₀ / (N : ℝ))) +
          ENNReal.ofReal θ *
            (∑' x : (ω.erasePt x₀).pts,
              if fhmaSlotSubbandInf ω x₀ (h₀, z) x.1 = fhmaSlotSubbandInf ω x₀ (h₀, z) x₀ then
                ENNReal.ofReal (fhmaSlotFadingInf ω x₀ (h₀, z) x.1 * l x.1) else 0) <
          ENNReal.ofReal (fhmaSlotFadingInf ω x₀ (h₀, z) x₀ * l₀) ↔
        J < ENNReal.ofReal (h₀ * l₀)
      rw [fhmaSlotFadingInf_self, fhmaSlotSubbandInf_self]
      have htsum : (∑' x : (ω.erasePt x₀).pts,
            if fhmaSlotSubbandInf ω x₀ (h₀, z) x.1 = z.1 then
              ENNReal.ofReal (fhmaSlotFadingInf ω x₀ (h₀, z) x.1 * l x.1) else 0) =
          ∑' x : (ω.erasePt x₀).pts,
            if (z.2 x).2 = z.1 then ENNReal.ofReal ((z.2 x).1 * l x.1) else 0 := by
        refine tsum_congr fun x ↦ ?_
        rw [fhmaSlotSubbandInf_mem, fhmaSlotFadingInf_mem]
      rw [htsum]
    rw [hset, expMeasure_one_ennreal_capture_slice hl₀ J]
    have harg : ENNReal.ofReal l₀⁻¹ * J =
        ENNReal.ofReal l₀⁻¹ * ENNReal.ofReal (θ * (W * N₀ / (N : ℝ))) +
          ∑' x : (ω.erasePt x₀).pts,
            if (z.2 x).2 = z.1 then ENNReal.ofReal (θ * l₀⁻¹ * l x.1 * (z.2 x).1) else 0 := by
      dsimp only [J]
      rw [mul_add, ← mul_assoc, ← ENNReal.tsum_mul_left]
      congr 1
      refine tsum_congr fun x ↦ ?_
      by_cases hb : (z.2 x).2 = z.1
      · simp only [hb, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hl₀.le),
          ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hl₀.le) hθ)]
        congr 1; ring
      · simp [hb]
    rw [harg, ENNReal.expNeg_add, ENNReal.coe_mul, hc₀, ENNReal.coe_expNeg_tsum]
  rw [hslice]
  have hmeas_z : Measurable fun z : Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N) ↦
      c₀ * ∏' x : (ω.erasePt x₀).pts, fac z.1 x (z.2 x) := by
    refine Measurable.const_mul (measurable_tprod_infinitePi (fun x ↦ ?_)
      (fun x (z : Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N)) ↦ hfac_le z.1 x (z.2 x))) c₀
    have hset : MeasurableSet
        {z : Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N) | (z.2 x).2 = z.1} :=
      measurableSet_eq_fun (measurable_snd.comp ((measurable_pi_apply x).comp measurable_snd))
        measurable_fst
    exact ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp
      (Measurable.ite hset ((measurable_const.mul (measurable_fst.comp
        ((measurable_pi_apply x).comp measurable_snd))).ennreal_ofReal) measurable_const))
  change ∫⁻ z : Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N),
      c₀ * ∏' x : (ω.erasePt x₀).pts, fac z.1 x (z.2 x) ∂((uniformOn univ).prod P_inf) = _
  rw [lintegral_prod _ hmeas_z.aemeasurable]
  have hinner : ∀ b₀ : Fin N, ∫⁻ η_inf : (↥(ω.erasePt x₀).pts → ℝ × Fin N),
        (c₀ * ∏' x : (ω.erasePt x₀).pts, fac b₀ x (η_inf x)) ∂P_inf =
      c₀ * ∏' x : (ω.erasePt x₀).pts,
        ENNReal.ofReal ((1 / (N : ℝ)) * (1 / (1 + θ * l₀⁻¹ * l x.1)) +
          ((N : ℝ) - 1) / (N : ℝ)) := fun b₀ ↦ by
    have hmeas_b : Measurable fun η_inf : (↥(ω.erasePt x₀).pts → ℝ × Fin N) ↦
        ∏' x : (ω.erasePt x₀).pts, fac b₀ x (η_inf x) :=
      measurable_tprod_infinitePi (fun x ↦ (hfac_meas b₀ x).comp (measurable_pi_apply x))
        (fun x η_inf ↦ hfac_le b₀ x (η_inf x))
    rw [lintegral_const_mul _ hmeas_b]
    congr 1
    rw [lintegral_infinitePi_tprod_of_le_one _ (hfac_meas b₀) (hfac_le b₀)]
    refine tprod_congr fun x ↦ ?_
    exact fhma_link_lintegral_expNeg N
      (mul_nonneg (mul_nonneg hθ (inv_nonneg.mpr hl₀.le)) (hl x.1)) b₀
  simp_rw [hinner]
  rw [lintegral_const, measure_univ, mul_one]

/-- Exact infinite-configuration FHMA slot capture probability coincides with
`fhmaCondSuccessProb` for every locally finite configuration `ω` with `0 ∉ (ω.erasePt x₀).pts`
(Eq. 6). -/
public theorem fhmaSlotMeasure_capture_eq_fhmaCondSuccessProb {d N : ℕ} [NeZero N]
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) {x₀ : EuclideanSpace ℝ (Fin d)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ (ω.erasePt x₀).pts)
    {α r₀ θ W N₀ : ℝ} (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    (fhmaSlotMeasure ω x₀ N)
        (fhmaSlotCaptureSet ω x₀ (fun x ↦ ‖x‖ ^ (-α)) (r₀ ^ (-α)) θ W N₀) =
      fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω := by
  have hrp : 0 < r₀ ^ (-α) := Real.rpow_pos_of_pos hr₀ _
  have hinv : (r₀ ^ (-α))⁻¹ = r₀ ^ α := by rw [← Real.rpow_neg hr₀.le, neg_neg]
  rw [fhmaSlotMeasure_capture_pathLoss_eq ω x₀ N hrp hθ hW hN₀
    (fun x ↦ ‖x‖ ^ (-α)) (fun x ↦ Real.rpow_nonneg (norm_nonneg x) _), fhmaCondSuccessProb_def]
  simp only [hinv]
  congr 1
  refine tprod_congr fun x ↦ ?_
  have hne : x.1 ≠ 0 := fun hx ↦ h0 (hx ▸ x.2)
  rw [fhmaInterfererFactor_eq_of_ne_zero N hr₀ hθ hne]

/-- Real-valued infinite-configuration FHMA slot capture probability coincides with
`(fhmaCondSuccessProb ...).toReal` whenever `0 ∉ (ω.erasePt x₀).pts`. -/
public theorem fhmaSlotMeasure_real_capture_eq_fhmaCondSuccessProb {d N : ℕ} [NeZero N]
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) {x₀ : EuclideanSpace ℝ (Fin d)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ (ω.erasePt x₀).pts)
    {α r₀ θ W N₀ : ℝ} (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    (fhmaSlotMeasure ω x₀ N).real
        (fhmaSlotCaptureSet ω x₀ (fun x ↦ ‖x‖ ^ (-α)) (r₀ ^ (-α)) θ W N₀) =
      (fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω).toReal := by
  rw [Measure.real_def, fhmaSlotMeasure_capture_eq_fhmaCondSuccessProb ω h0 hr₀ hθ hW hN₀]

/-- Exact infinite-configuration bounded-path-loss FHMA slot capture probability coincides with
`boundedFhmaCondSuccessProb` for every locally finite configuration `ω` (Section III-E). -/
public theorem boundedFhmaSlotMeasure_capture_eq_boundedFhmaCondSuccessProb {d N : ℕ} [NeZero N]
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    {α ε r₀ θ W N₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    (fhmaSlotMeasure ω x₀ N)
        (fhmaSlotCaptureSet ω x₀ (fun x ↦ (‖x‖ ^ α + ε)⁻¹) (r₀ ^ α + ε)⁻¹ θ W N₀) =
      boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω := by
  have hl₀ : 0 < (r₀ ^ α + ε)⁻¹ := inv_pos.mpr (by positivity [Real.rpow_nonneg hr₀ α])
  have hinv : ((r₀ ^ α + ε)⁻¹)⁻¹ = r₀ ^ α + ε := inv_inv _
  rw [fhmaSlotMeasure_capture_pathLoss_eq ω x₀ N hl₀ hθ hW hN₀
    (fun x ↦ (‖x‖ ^ α + ε)⁻¹)
    (fun x ↦ inv_nonneg.mpr (by positivity [Real.rpow_nonneg (norm_nonneg x) α])),
    boundedFhmaCondSuccessProb_def]
  simp only [hinv]
  congr 1
  refine tprod_congr fun x ↦ ?_
  rw [boundedFhmaInterfererFactor_def]
  have hden1 : 0 < (‖x.1‖ ^ α + ε) + θ * (r₀ ^ α + ε) :=
    add_pos_of_pos_of_nonneg (by positivity [Real.rpow_nonneg (norm_nonneg x.1) α])
      (mul_nonneg hθ (by positivity [Real.rpow_nonneg hr₀ α]))
  have hden2 : 0 < ‖x.1‖ ^ α + ε := by positivity [Real.rpow_nonneg (norm_nonneg x.1) α]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hden3 : 0 < 1 + θ * (r₀ ^ α + ε) * (‖x.1‖ ^ α + ε)⁻¹ := by
    have : 0 ≤ θ * (r₀ ^ α + ε) * (‖x.1‖ ^ α + ε)⁻¹ :=
      mul_nonneg (mul_nonneg hθ (by positivity [Real.rpow_nonneg hr₀ α])) (inv_nonneg.mpr hden2.le)
    linarith
  congr 1
  field_simp [hden1.ne', hden2.ne', hden3.ne', hN0]
  ring

/-- Real-valued infinite-configuration bounded-path-loss FHMA slot capture probability coincides
with `(boundedFhmaCondSuccessProb ...).toReal`. -/
public theorem boundedFhmaSlotMeasure_real_capture_eq_boundedFhmaCondSuccessProb {d N : ℕ}
    [NeZero N] (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    {α ε r₀ θ W N₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    (fhmaSlotMeasure ω x₀ N).real
        (fhmaSlotCaptureSet ω x₀ (fun x ↦ (‖x‖ ^ α + ε)⁻¹) (r₀ ^ α + ε)⁻¹ θ W N₀) =
      (boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω).toReal := by
  rw [Measure.real_def,
    boundedFhmaSlotMeasure_capture_eq_boundedFhmaCondSuccessProb ω x₀ hε hr₀ hθ hW hN₀]

/-! ### 3. Infinite-configuration ALOHA slot law -/

/-- Explicit product probability law of i.i.d. unit-mean exponential fadings and i.i.d.
Bernoulli `p` transmission indicators for the desired transmitter `x₀` and all interferers
`ω.erasePt x₀` of an arbitrary locally finite `PointConfig`. -/
@[expose] public def alohaSlotMeasure {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (p : unitInterval) : Measure (ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool)) :=
  (expMeasure 1).prod ((bernoulliMeasure true false p).prod
    (Measure.infinitePi fun _ : ↥(ω.erasePt x₀).pts ↦
      (expMeasure 1).prod (bernoulliMeasure true false p)))

/-- Definitional expansion of `alohaSlotMeasure`. -/
public theorem alohaSlotMeasure_def {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (p : unitInterval) :
    alohaSlotMeasure ω x₀ p =
      (expMeasure 1).prod ((bernoulliMeasure true false p).prod
        (Measure.infinitePi fun _ : ↥(ω.erasePt x₀).pts ↦
          (expMeasure 1).prod (bernoulliMeasure true false p))) :=
  rfl

/-- `alohaSlotMeasure ω x₀ p` is a probability measure. -/
public instance instIsProbabilityMeasureAlohaSlotMeasure {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (p : unitInterval) : IsProbabilityMeasure (alohaSlotMeasure ω x₀ p) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  rw [alohaSlotMeasure_def]
  infer_instance

/-- Fading field on `ℝ^d` induced by an outcome of `alohaSlotMeasure ω x₀ p`. -/
@[expose] public def alohaSlotFadingInf {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if z = x₀ then η.1 else if hz : z ∈ (ω.erasePt x₀).pts then (η.2.2 ⟨z, hz⟩).1 else 0

/-- Active-transmission indicator on `ℝ^d` induced by an outcome of `alohaSlotMeasure ω x₀ p`. -/
@[expose] public def alohaSlotActiveInf {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool))
    (z : EuclideanSpace ℝ (Fin d)) : Bool := by
  classical
  exact if z = x₀ then η.2.1 else if hz : z ∈ (ω.erasePt x₀).pts then (η.2.2 ⟨z, hz⟩).2 else false

/-- Unapplied definitional equation for `alohaSlotFadingInf`. -/
public theorem alohaSlotFadingInf_def {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) :
    alohaSlotFadingInf ω x₀ = fun η z ↦ by
      classical
      exact if z = x₀ then η.1
        else if hz : z ∈ (ω.erasePt x₀).pts then (η.2.2 ⟨z, hz⟩).1 else 0 :=
  rfl

/-- Unapplied definitional equation for `alohaSlotActiveInf`. -/
public theorem alohaSlotActiveInf_def {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) :
    alohaSlotActiveInf ω x₀ = fun η z ↦ by
      classical
      exact if z = x₀ then η.2.1
        else if hz : z ∈ (ω.erasePt x₀).pts then (η.2.2 ⟨z, hz⟩).2 else false :=
  rfl

private lemma alohaSlotFadingInf_self {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool)) :
    alohaSlotFadingInf ω x₀ η x₀ = η.1 := by
  simp [alohaSlotFadingInf]

private lemma alohaSlotActiveInf_self {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool)) :
    alohaSlotActiveInf ω x₀ η x₀ = η.2.1 := by
  simp [alohaSlotActiveInf]

private lemma alohaSlotFadingInf_mem {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool)) (x : (ω.erasePt x₀).pts) :
    alohaSlotFadingInf ω x₀ η x.1 = (η.2.2 x).1 := by
  have hne : x.1 ≠ x₀ := (by simpa [PointConfig.pts_erasePt] using x.2 : x.1 ∈ ω.pts \ {x₀}).2
  dsimp only [alohaSlotFadingInf]
  split_ifs with h1 _ <;> [exact absurd h1 hne; rfl; exact absurd x.2 ‹_›]

private lemma alohaSlotActiveInf_mem {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool)) (x : (ω.erasePt x₀).pts) :
    alohaSlotActiveInf ω x₀ η x.1 = (η.2.2 x).2 := by
  have hne : x.1 ≠ x₀ := (by simpa [PointConfig.pts_erasePt] using x.2 : x.1 ∈ ω.pts \ {x₀}).2
  dsimp only [alohaSlotActiveInf]
  split_ifs with h1 _ <;> [exact absurd h1 hne; rfl; exact absurd x.2 ‹_›]

/-- Single-slot `ℝ≥0∞` ALOHA capture event (`tx_x₀` and `SINR > θ`) for any locally finite point
configuration `ω`. -/
@[expose] public def alohaSlotCaptureSet {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (α r₀ θ W N₀ : ℝ) : Set (ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool)) :=
  {η | alohaSlotActiveInf ω x₀ η x₀ = true ∧
    ENNReal.ofReal (θ * (W * N₀)) +
      ENNReal.ofReal θ *
        (∑' x : (ω.erasePt x₀).pts,
          if alohaSlotActiveInf ω x₀ η x.1 then
            ENNReal.ofReal (alohaSlotFadingInf ω x₀ η x.1 * ‖x.1‖ ^ (-α)) else 0) <
    ENNReal.ofReal (alohaSlotFadingInf ω x₀ η x₀ * r₀ ^ (-α))}

/-- Definitional expansion of `alohaSlotCaptureSet`. -/
public theorem alohaSlotCaptureSet_def {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (α r₀ θ W N₀ : ℝ) :
    alohaSlotCaptureSet ω x₀ α r₀ θ W N₀ =
      {η | alohaSlotActiveInf ω x₀ η x₀ = true ∧
        ENNReal.ofReal (θ * (W * N₀)) +
          ENNReal.ofReal θ *
            (∑' x : (ω.erasePt x₀).pts,
              if alohaSlotActiveInf ω x₀ η x.1 then
                ENNReal.ofReal (alohaSlotFadingInf ω x₀ η x.1 * ‖x.1‖ ^ (-α)) else 0) <
        ENNReal.ofReal (alohaSlotFadingInf ω x₀ η x₀ * r₀ ^ (-α))} :=
  rfl

private lemma measurableSet_alohaSlotCaptureSet {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (α r₀ θ W N₀ : ℝ) :
    MeasurableSet (alohaSlotCaptureSet ω x₀ α r₀ θ W N₀) := by
  have : Countable (ω.erasePt x₀).pts := (countable_pts_pointConfig _).to_subtype
  have htx : MeasurableSet
      {η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool) | alohaSlotActiveInf ω x₀ η x₀ = true} := by
    have hrew : {η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool) |
          alohaSlotActiveInf ω x₀ η x₀ = true} = {η | η.2.1 = true} := by
      ext η; simp [alohaSlotActiveInf_self]
    rw [hrew]
    exact measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
  have hLHS : Measurable fun η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool) ↦
      ENNReal.ofReal (θ * (W * N₀)) +
        ENNReal.ofReal θ *
          (∑' x : (ω.erasePt x₀).pts,
            if alohaSlotActiveInf ω x₀ η x.1 then
              ENNReal.ofReal (alohaSlotFadingInf ω x₀ η x.1 * ‖x.1‖ ^ (-α)) else 0) := by
    refine Measurable.const_add (Measurable.const_mul ?_ (ENNReal.ofReal θ))
      (ENNReal.ofReal (θ * (W * N₀)))
    have hterm : ∀ x : (ω.erasePt x₀).pts,
        Measurable fun η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool) ↦
          if alohaSlotActiveInf ω x₀ η x.1 then
            ENNReal.ofReal (alohaSlotFadingInf ω x₀ η x.1 * ‖x.1‖ ^ (-α)) else 0 := fun x ↦ by
      have hrew : (fun η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool) ↦
            if alohaSlotActiveInf ω x₀ η x.1 then
              ENNReal.ofReal (alohaSlotFadingInf ω x₀ η x.1 * ‖x.1‖ ^ (-α)) else 0) =
          fun η ↦ if (η.2.2 x).2 then ENNReal.ofReal ((η.2.2 x).1 * ‖x.1‖ ^ (-α)) else 0 := by
        ext η
        rw [alohaSlotActiveInf_mem, alohaSlotFadingInf_mem]
      rw [hrew]
      have hset : MeasurableSet
          {η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool) | (η.2.2 x).2 = true} :=
        measurableSet_eq_fun (measurable_snd.comp ((measurable_pi_apply x).comp
          (measurable_snd.comp measurable_snd))) measurable_const
      exact Measurable.ite hset
        (((measurable_fst.comp ((measurable_pi_apply x).comp
          (measurable_snd.comp measurable_snd))).mul_const (‖x.1‖ ^ (-α))).ennreal_ofReal)
        measurable_const
    exact measurable_tsum_countable hterm
  have hRHS : Measurable fun η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool) ↦
      ENNReal.ofReal (alohaSlotFadingInf ω x₀ η x₀ * r₀ ^ (-α)) := by
    have hrew : (fun η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool) ↦
          ENNReal.ofReal (alohaSlotFadingInf ω x₀ η x₀ * r₀ ^ (-α))) =
        fun η ↦ ENNReal.ofReal (η.1 * r₀ ^ (-α)) := by
      ext η; rw [alohaSlotFadingInf_self]
    rw [hrew]
    exact (measurable_fst.mul_const (r₀ ^ (-α))).ennreal_ofReal
  exact htx.inter (measurableSet_lt hLHS hRHS)

private lemma aloha_link_lintegral_expNeg (p : unitInterval) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ q : ℝ × Bool,
        (ENNReal.expNeg (if q.2 then ENNReal.ofReal (s * q.1) else 0) : ℝ≥0∞)
        ∂((expMeasure 1).prod (bernoulliMeasure true false p)) =
      ENNReal.ofReal ((p : ℝ) / (1 + s) + 1 - (p : ℝ)) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  let g : ℝ × Bool → ℝ := fun q ↦ Real.exp (-(if q.2 then s * q.1 else 0))
  have hg_meas : Measurable g := by
    have hset : MeasurableSet {q : ℝ × Bool | q.2 = true} :=
      measurableSet_eq_fun measurable_snd measurable_const
    exact (Measurable.ite hset (measurable_const.mul measurable_fst) measurable_const).neg.exp
  have hae_pos : ∀ᵐ q : ℝ × Bool ∂((expMeasure 1).prod (bernoulliMeasure true false p)), 0 < q.1 :=
    (measurePreserving_fst (μ := expMeasure 1)
      (ν := bernoulliMeasure true false p)).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)
  have hae_eq : (fun q : ℝ × Bool ↦
        (ENNReal.expNeg (if q.2 then ENNReal.ofReal (s * q.1) else 0) : ℝ≥0∞)) =ᵐ[
        (expMeasure 1).prod (bernoulliMeasure true false p)]
      fun q ↦ ENNReal.ofReal (g q) := by
    filter_upwards [hae_pos] with q hq
    cases hb : q.2
    · simp [g, hb]
    · simp only [g, hb, ↓reduceIte]
      have hnn : 0 ≤ s * q.1 := mul_nonneg hs hq.le
      rw [ENNReal.ofReal_eq_coe_nnreal hnn, ENNReal.expNeg_coe]
      rfl
  have hg_int : Integrable g ((expMeasure 1).prod (bernoulliMeasure true false p)) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hae_pos] with q hq
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    cases hb : q.2
    · simp
    · simp only [↓reduceIte, neg_nonpos]; exact mul_nonneg hs hq.le
  rw [lintegral_congr_ae hae_eq,
    ← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact congrArg ENNReal.ofReal (integral_aloha_link_laplace p hs)

/-- Exact infinite-configuration ALOHA slot capture probability coincides with
`alohaCondSuccessProb` for every locally finite configuration `ω` with `0 ∉ (ω.erasePt x₀).pts`
(Eq. 15). -/
public theorem alohaSlotMeasure_capture_eq_alohaCondSuccessProb {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) {x₀ : EuclideanSpace ℝ (Fin d)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ (ω.erasePt x₀).pts) (p : unitInterval)
    {α r₀ θ W N₀ : ℝ} (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    (alohaSlotMeasure ω x₀ p) (alohaSlotCaptureSet ω x₀ α r₀ θ W N₀) =
      alohaCondSuccessProb d α r₀ θ W N₀ (p : ℝ) x₀ ω := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  have : Countable (ω.erasePt x₀).pts := (countable_pts_pointConfig _).to_subtype
  have hrp : 0 < r₀ ^ (-α) := Real.rpow_pos_of_pos hr₀ _
  have hinv : (r₀ ^ (-α))⁻¹ = r₀ ^ α := by rw [← Real.rpow_neg hr₀.le, neg_neg]
  let P_inf : Measure (↥(ω.erasePt x₀).pts → ℝ × Bool) :=
    Measure.infinitePi fun _ : ↥(ω.erasePt x₀).pts ↦
      (expMeasure 1).prod (bernoulliMeasure true false p)
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(θ * r₀ ^ α * W * N₀)))
  have hc₀ : c₀ =
      (ENNReal.expNeg (ENNReal.ofReal (r₀ ^ (-α))⁻¹ * ENNReal.ofReal (θ * (W * N₀))) : ℝ≥0∞) := by
    have hnn : 0 ≤ r₀ ^ α * (θ * (W * N₀)) :=
      mul_nonneg (Real.rpow_nonneg hr₀.le α) (mul_nonneg hθ (mul_nonneg hW hN₀))
    rw [hinv, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr₀.le α), ENNReal.ofReal_eq_coe_nnreal hnn,
      ENNReal.expNeg_coe]
    have heq : -(θ * r₀ ^ α * W * N₀) = -(r₀ ^ α * (θ * (W * N₀))) := by ring
    dsimp only [c₀]
    rw [heq]; rfl
  let fac : (x : (ω.erasePt x₀).pts) → (ℝ × Bool) → ℝ≥0∞ := fun x q ↦
    (ENNReal.expNeg (if q.2 then ENNReal.ofReal (θ * r₀ ^ α * ‖x.1‖ ^ (-α) * q.1) else 0) :
      ℝ≥0∞)
  have hfac_meas : ∀ x, Measurable (fac x) := fun x ↦ by
    have hset : MeasurableSet {q : ℝ × Bool | q.2 = true} :=
      measurableSet_eq_fun measurable_snd measurable_const
    exact ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp
      (Measurable.ite hset ((measurable_const.mul measurable_fst).ennreal_ofReal) measurable_const))
  have hfac_le : ∀ x q, fac x q ≤ 1 := fun _ _ ↦ ENNReal.coe_le_one_iff.mpr
    (ENNReal.expNeg_le_one _)
  rw [alohaSlotMeasure_def, Measure.prod_apply_symm
    (measurableSet_alohaSlotCaptureSet ω x₀ α r₀ θ W N₀)]
  have hslice : (fun z : Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool) ↦
        (expMeasure 1) ((fun h₀ ↦ (h₀, z)) ⁻¹' alohaSlotCaptureSet ω x₀ α r₀ θ W N₀)) =
      fun z ↦ (if z.1 then c₀ else 0) * ∏' x : (ω.erasePt x₀).pts, fac x (z.2 x) := by
    ext z
    cases hz1 : z.1
    · have hemp : ((fun h₀ ↦ (h₀, z)) ⁻¹' alohaSlotCaptureSet ω x₀ α r₀ θ W N₀) = ∅ := by
        ext h₀
        change (alohaSlotActiveInf ω x₀ (h₀, z) x₀ = true ∧ _) ↔ False
        simp [alohaSlotActiveInf_self, hz1]
      simp [hemp]
    · let J : ℝ≥0∞ := ENNReal.ofReal (θ * (W * N₀)) +
        ENNReal.ofReal θ * ∑' x : (ω.erasePt x₀).pts,
          if (z.2 x).2 then ENNReal.ofReal ((z.2 x).1 * ‖x.1‖ ^ (-α)) else 0
      have hset : ((fun h₀ ↦ (h₀, z)) ⁻¹' alohaSlotCaptureSet ω x₀ α r₀ θ W N₀) =
          {h₀ : ℝ | J < ENNReal.ofReal (h₀ * r₀ ^ (-α))} := by
        ext h₀
        change (alohaSlotActiveInf ω x₀ (h₀, z) x₀ = true ∧
            ENNReal.ofReal (θ * (W * N₀)) + ENNReal.ofReal θ *
              (∑' x : (ω.erasePt x₀).pts,
                if alohaSlotActiveInf ω x₀ (h₀, z) x.1 then
                  ENNReal.ofReal (alohaSlotFadingInf ω x₀ (h₀, z) x.1 * ‖x.1‖ ^ (-α)) else 0) <
              ENNReal.ofReal (alohaSlotFadingInf ω x₀ (h₀, z) x₀ * r₀ ^ (-α))) ↔
          J < ENNReal.ofReal (h₀ * r₀ ^ (-α))
        rw [alohaSlotActiveInf_self, alohaSlotFadingInf_self, hz1]
        have htsum : (∑' x : (ω.erasePt x₀).pts,
              if alohaSlotActiveInf ω x₀ (h₀, z) x.1 then
                ENNReal.ofReal (alohaSlotFadingInf ω x₀ (h₀, z) x.1 * ‖x.1‖ ^ (-α)) else 0) =
            ∑' x : (ω.erasePt x₀).pts,
              if (z.2 x).2 then ENNReal.ofReal ((z.2 x).1 * ‖x.1‖ ^ (-α)) else 0 := by
          refine tsum_congr fun x ↦ ?_
          rw [alohaSlotActiveInf_mem, alohaSlotFadingInf_mem]
        rw [htsum]
        simp [J]
      rw [hset, expMeasure_one_ennreal_capture_slice hrp J]
      have harg : ENNReal.ofReal (r₀ ^ (-α))⁻¹ * J =
          ENNReal.ofReal (r₀ ^ (-α))⁻¹ * ENNReal.ofReal (θ * (W * N₀)) +
            ∑' x : (ω.erasePt x₀).pts,
              if (z.2 x).2 then ENNReal.ofReal (θ * r₀ ^ α * ‖x.1‖ ^ (-α) * (z.2 x).1) else 0 := by
        dsimp only [J]
        rw [mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        have hts :
            (∑' x : (ω.erasePt x₀).pts,
              ENNReal.ofReal (r₀ ^ (-α))⁻¹ * (ENNReal.ofReal θ *
                if (z.2 x).2 then ENNReal.ofReal ((z.2 x).1 * ‖x.1‖ ^ (-α)) else 0)) =
            ∑' x : (ω.erasePt x₀).pts,
              if (z.2 x).2 then ENNReal.ofReal (θ * r₀ ^ α * ‖x.1‖ ^ (-α) * (z.2 x).1) else 0 := by
          refine tsum_congr fun x ↦ ?_
          cases hb : (z.2 x).2
          · simp
          · simp only [↓reduceIte, hinv]
            rw [← ENNReal.ofReal_mul hθ, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr₀.le α)]
            congr 1; ring
        rw [hts]
      rw [harg, ENNReal.expNeg_add, ENNReal.coe_mul, hc₀, ENNReal.coe_expNeg_tsum]
      rfl
  rw [hslice]
  have hmeas_z : Measurable fun z : Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool) ↦
      (if z.1 then c₀ else 0) * ∏' x : (ω.erasePt x₀).pts, fac x (z.2 x) := by
    refine Measurable.mul
      (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
        measurable_const)
      (measurable_tprod_infinitePi (fun x ↦ ?_)
        (fun x (z : Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool)) ↦ hfac_le x (z.2 x)))
    have hset : MeasurableSet
        {z : Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool) | (z.2 x).2 = true} :=
      measurableSet_eq_fun (measurable_snd.comp ((measurable_pi_apply x).comp measurable_snd))
        measurable_const
    exact ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp
      (Measurable.ite hset ((measurable_const.mul (measurable_fst.comp
        ((measurable_pi_apply x).comp measurable_snd))).ennreal_ofReal) measurable_const))
  change ∫⁻ z : Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool),
      (if z.1 then c₀ else 0) * ∏' x : (ω.erasePt x₀).pts, fac x (z.2 x)
        ∂((bernoulliMeasure true false p).prod P_inf) = _
  rw [lintegral_prod _ hmeas_z.aemeasurable]
  let P_prod : ℝ≥0∞ := ∏' x : (ω.erasePt x₀).pts,
    ENNReal.ofReal ((p : ℝ) / (1 + θ * r₀ ^ α * ‖x.1‖ ^ (-α)) + 1 - (p : ℝ))
  have hinner : ∀ b₀ : Bool, ∫⁻ η_inf : (↥(ω.erasePt x₀).pts → ℝ × Bool),
        ((if b₀ then c₀ else 0) * ∏' x : (ω.erasePt x₀).pts, fac x (η_inf x)) ∂P_inf =
      (if b₀ then c₀ * P_prod else 0) := fun b₀ ↦ by
    have hmeas_b : Measurable fun η_inf : (↥(ω.erasePt x₀).pts → ℝ × Bool) ↦
        ∏' x : (ω.erasePt x₀).pts, fac x (η_inf x) :=
      measurable_tprod_infinitePi (fun x ↦ (hfac_meas x).comp (measurable_pi_apply x))
        (fun x η_inf ↦ hfac_le x (η_inf x))
    rw [lintegral_const_mul _ hmeas_b]
    cases b₀
    · simp
    · simp only [↓reduceIte]
      congr 1
      rw [lintegral_infinitePi_tprod_of_le_one _ hfac_meas hfac_le]
      refine tprod_congr fun x ↦ ?_
      exact aloha_link_lintegral_expNeg p
        (mul_nonneg (mul_nonneg hθ (Real.rpow_nonneg hr₀.le α))
          (Real.rpow_nonneg (norm_nonneg _) _))
  simp_rw [hinner]
  have hc₀_le : c₀ ≤ 1 := ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by
    have : 0 ≤ θ * r₀ ^ α * W * N₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg hθ (Real.rpow_nonneg hr₀.le α)) hW) hN₀
    linarith))
  have hP_le : P_prod ≤ 1 := by
    have hfa : ∀ x : (ω.erasePt x₀).pts,
        ENNReal.ofReal ((p : ℝ) / (1 + θ * r₀ ^ α * ‖x.1‖ ^ (-α)) + 1 - (p : ℝ)) ≤ 1 := fun x ↦ by
      refine ENNReal.ofReal_le_one.mpr ?_
      have hs : 0 ≤ θ * r₀ ^ α * ‖x.1‖ ^ (-α) :=
        mul_nonneg (mul_nonneg hθ (Real.rpow_nonneg hr₀.le α)) (Real.rpow_nonneg (norm_nonneg _) _)
      have hdiv : (p : ℝ) / (1 + θ * r₀ ^ α * ‖x.1‖ ^ (-α)) ≤ (p : ℝ) :=
        div_le_self p.2.1 (by linarith)
      linarith
    dsimp only [P_prod]
    rw [tprod_ennreal_eq_iInf_finset hfa]
    exact (iInf_le _ ∅).trans (by simp)
  have hA_le : c₀ * P_prod ≤ 1 := mul_le_one' hc₀_le hP_le
  have hA_top : c₀ * P_prod ≠ ⊤ := (hA_le.trans_lt ENNReal.one_lt_top).ne
  have houter : ∫⁻ b₀ : Bool, (if b₀ then c₀ * P_prod else 0) ∂(bernoulliMeasure true false p) =
      ENNReal.ofReal (p : ℝ) * (c₀ * P_prod) := by
    let ψ : Bool → ℝ := fun b₀ ↦ if b₀ then (c₀ * P_prod).toReal else 0
    have hrew : (fun b₀ : Bool ↦ if b₀ then c₀ * P_prod else 0) =
        fun b₀ ↦ ENNReal.ofReal (ψ b₀) := by
      ext b₀; cases b₀ <;> simp only [ψ, Bool.false_eq_true, ↓reduceIte,
        ENNReal.ofReal_toReal hA_top, ENNReal.ofReal_zero]
    rw [hrew, ← ofReal_integral_eq_lintegral_ofReal (integrable_bernoulliMeasure true false p ψ)
        (Eventually.of_forall fun b₀ ↦ by dsimp only [ψ]; split_ifs <;> positivity),
      integral_bernoulliMeasure]
    simp only [ψ, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_zero, add_zero,
      ENNReal.ofReal_mul p.2.1, ENNReal.ofReal_toReal hA_top]
  rw [houter, alohaCondSuccessProb_def, ← mul_assoc, ← ENNReal.ofReal_mul p.2.1]
  congr 1
  dsimp only [P_prod]
  refine tprod_congr fun x ↦ ?_
  have hne : x.1 ≠ 0 := fun hx ↦ h0 (hx ▸ x.2)
  rw [alohaInterfererFactor_eq_of_ne_zero hr₀ hθ hne]

/-- Real-valued infinite-configuration ALOHA slot capture probability coincides with
`(alohaCondSuccessProb ...).toReal` whenever `0 ∉ (ω.erasePt x₀).pts`. -/
public theorem alohaSlotMeasure_real_capture_eq_alohaCondSuccessProb {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) {x₀ : EuclideanSpace ℝ (Fin d)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ (ω.erasePt x₀).pts) (p : unitInterval)
    {α r₀ θ W N₀ : ℝ} (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    (alohaSlotMeasure ω x₀ p).real (alohaSlotCaptureSet ω x₀ α r₀ θ W N₀) =
      (alohaCondSuccessProb d α r₀ θ W N₀ (p : ℝ) x₀ ω).toReal := by
  rw [Measure.real_def, alohaSlotMeasure_capture_eq_alohaCondSuccessProb ω h0 p hr₀ hθ hW hN₀]

/-! ### 4. Almost-sure PPP summability, `{θ < SINR}` bridges, and `LocalDelayMeasure` mixtures -/

private lemma summable_of_tsum_ofReal_lt_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hlt : (∑' i : ι, ENNReal.ofReal (f i)) < ∞) : Summable f := by
  have hcoe : (fun i : ι ↦ ((Real.toNNReal (f i) : ℝ≥0) : ℝ≥0∞)) = fun i ↦ ENNReal.ofReal (f i) :=
    funext fun i ↦ by
      rw [Real.toNNReal_of_nonneg (hf i)]; exact (ENNReal.ofReal_eq_coe_nnreal _).symm
  rw [← hcoe] at hlt
  exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hlt.ne)).congr
    fun i ↦ Real.coe_toNNReal (f i) (hf i)

/-- Almost surely under the Palm Poisson law (`d ≥ 1`, `d < α`), the interferer path-loss series
`∑_{x ∈ Φ \ {x₀}} ‖x‖^{-α}` is summable. -/
public theorem ae_summable_norm_neg_rpow_palmPoissonConfigMeasure {d : ℕ} [NeZero d]
    (lam : ℝ≥0) {α : ℝ} (hdα : (d : ℝ) < α) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      Summable (fun x : (ω.erasePt x₀).pts ↦ ‖x.1‖ ^ (-α)) := by
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ if 1 ≤ ‖x‖ then ENNReal.ofReal (‖x‖ ^ (-α)) else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_le measurable_const continuous_norm.measurable)
      ((continuous_norm.measurable.pow_const (-α)).ennreal_ofReal) measurable_const
  let φ : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun η ↦ ∫⁻ x, g x ∂η.toMeasure
  have hφ_meas : Measurable φ :=
    (Measure.measurable_lintegral hg_meas).comp PointConfig.measurable_toMeasure
  obtain ⟨hint_add, _⟩ := integral_inv_norm_rpow_add d hdα one_pos
  have hvol_lt : (∫⁻ x, g x ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) < ∞ := by
    refine (lintegral_mono fun x ↦ ?_).trans_lt (hint_add.const_mul 2).2
    have hpos_den : 0 < 1 * ‖x‖ ^ α + 1 := by positivity
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    dsimp only [g]
    split_ifs with hx
    · refine ENNReal.ofReal_le_ofReal ?_
      have hxp : 0 < ‖x‖ ^ α := zero_lt_one.trans_le (Real.one_le_rpow hx hα.le)
      rw [Real.rpow_neg (norm_nonneg x), inv_le_iff_one_le_mul₀ hxp]
      calc (1 : ℝ) = (1 * ‖x‖ ^ α + 1) * (1 * ‖x‖ ^ α + 1)⁻¹ :=
            (mul_inv_cancel₀ hpos_den.ne').symm
        _ ≤ (2 * ‖x‖ ^ α) * (1 * ‖x‖ ^ α + 1)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith [Real.one_le_rpow hx hα.le])
              (inv_nonneg.mpr hpos_den.le)
        _ = 2 * (1 * ‖x‖ ^ α + 1)⁻¹ * ‖x‖ ^ α := by ring
    · exact zero_le
  have hφ_lt : ∫⁻ η, φ η ∂poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d))) <
      ∞ := by
    dsimp only [φ]
    rw [(isPoissonRandomMeasure_toMeasure_poissonConfigMeasure lam _).lintegral_lintegral_eq
      hg_meas, lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hvol_lt
  have hae_poi := ae_lt_top hφ_meas hφ_lt.ne
  have herase : Measurable (PointConfig.erasePt x₀ :
      PointConfig (EuclideanSpace ℝ (Fin d)) → PointConfig (EuclideanSpace ℝ (Fin d))) :=
    measurable_erasePt_pair.comp (measurable_const.prodMk measurable_id)
  have hae_palm : ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀, φ (ω.erasePt x₀) < ∞ := by
    rw [← map_erasePt_palmPoissonConfigMeasure d lam x₀] at hae_poi
    exact (ae_map_iff herase.aemeasurable (measurableSet_lt hφ_meas measurable_const)).mp hae_poi
  filter_upwards [hae_palm] with ω hω
  dsimp only [φ] at hω
  rw [PointConfig.lintegral_toMeasure (ω.erasePt x₀) hg_meas] at hω
  have hS₁_fin : {x : (ω.erasePt x₀).pts | ‖x.1‖ < 1}.Finite := by
    have hbnd := (ω.erasePt x₀).finite_inter
      (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1))
    refine Set.Finite.of_finite_image (hbnd.subset ?_) Subtype.coe_injective.injOn
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x.2, by simpa [Metric.mem_ball, dist_zero_right] using hx⟩
  let h₁ : (ω.erasePt x₀).pts → ℝ≥0∞ :=
    fun x ↦ if ‖x.1‖ < 1 then ENNReal.ofReal (‖x.1‖ ^ (-α)) else 0
  have hh₁_lt : (∑' x : (ω.erasePt x₀).pts, h₁ x) < ∞ := by
    dsimp only [h₁]
    rw [tsum_eq_sum (s := hS₁_fin.toFinset) fun x hx ↦ by
      split_ifs with hlt <;> [exact (hx (hS₁_fin.mem_toFinset.mpr hlt)).elim; rfl]]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by split_ifs <;> simp
  have hle : (∑' x : (ω.erasePt x₀).pts, ENNReal.ofReal (‖x.1‖ ^ (-α))) ≤
      (∑' x : (ω.erasePt x₀).pts, g x.1) + ∑' x : (ω.erasePt x₀).pts, h₁ x := by
    rw [← tsum_add]
    refine tsum_le_tsum fun x ↦ ?_
    dsimp only [g, h₁]; rcases lt_or_ge ‖x.1‖ 1 with hx | hx
    · simp [hx, not_le.mpr hx]
    · simp [hx, not_lt.mpr hx]
  exact summable_of_tsum_ofReal_lt_top (fun x ↦ Real.rpow_nonneg (norm_nonneg x.1) _)
    (hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hω, hh₁_lt⟩))

private lemma lintegral_ofReal_expMeasure_one :
    ∫⁻ h : ℝ, ENNReal.ofReal h ∂expMeasure 1 = 1 := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  have hint : Integrable (fun x : ℝ ↦ x) (expMeasure 1) :=
    (TauCeti.Probability.memLp_id_expMeasure zero_lt_one).integrable one_le_two
  have hnn : 0 ≤ᵐ[expMeasure 1] (fun x : ℝ ↦ x) :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ h ↦ h.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    TauCeti.Probability.integral_id_expMeasure zero_lt_one]
  norm_num

private lemma fhmaSlotMeasure_mp_coord_fst {d N : ℕ} [NeZero N]
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (x : (ω.erasePt x₀).pts) :
    MeasurePreserving (fun η : ℝ × Fin N × (↥(ω.erasePt x₀).pts → ℝ × Fin N) ↦ (η.2.2 x).1)
      (fhmaSlotMeasure ω x₀ N) (expMeasure 1) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  exact (measurePreserving_fst (μ := expMeasure 1) (ν := uniformOn univ)).comp
    ((measurePreserving_eval_infinitePi
        (fun _ : ↥(ω.erasePt x₀).pts ↦ (expMeasure 1).prod (uniformOn univ)) x).comp
      ((measurePreserving_snd (μ := uniformOn (univ : Set (Fin N)))
          (ν := Measure.infinitePi fun _ : ↥(ω.erasePt x₀).pts ↦
            (expMeasure 1).prod (uniformOn univ))).comp
        (measurePreserving_snd (μ := expMeasure 1))))

private lemma alohaSlotMeasure_mp_coord_fst {d : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (p : unitInterval) (x : (ω.erasePt x₀).pts) :
    MeasurePreserving (fun η : ℝ × Bool × (↥(ω.erasePt x₀).pts → ℝ × Bool) ↦ (η.2.2 x).1)
      (alohaSlotMeasure ω x₀ p) (expMeasure 1) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  exact (measurePreserving_fst (μ := expMeasure 1) (ν := bernoulliMeasure true false p)).comp
    ((measurePreserving_eval_infinitePi
        (fun _ : ↥(ω.erasePt x₀).pts ↦
          (expMeasure 1).prod (bernoulliMeasure true false p)) x).comp
      ((measurePreserving_snd (μ := bernoulliMeasure true false p)
          (ν := Measure.infinitePi fun _ : ↥(ω.erasePt x₀).pts ↦
            (expMeasure 1).prod (bernoulliMeasure true false p))).comp
        (measurePreserving_snd (μ := expMeasure 1))))

private lemma slotMeasure_ae_summable_of_mp {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {coord : Ω → ι → ℝ}
    (hmp : ∀ i : ι, MeasurePreserving (fun η ↦ coord η i) μ (expMeasure 1))
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsumm : Summable w) :
    ∀ᵐ η ∂μ, (∀ i : ι, 0 < coord η i) ∧ Summable (fun i : ι ↦ coord η i * w i) := by
  have hpos_all : ∀ᵐ η ∂μ, ∀ i : ι, 0 < coord η i :=
    ae_all_iff.mpr fun i ↦
      (hmp i).quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure 1)
  have hterm : ∀ i : ι, Measurable fun η : Ω ↦ ENNReal.ofReal (coord η i * w i) := fun i ↦
    ((hmp i).measurable.mul_const (w i)).ennreal_ofReal
  have hlint : ∫⁻ η, (∑' i : ι, ENNReal.ofReal (coord η i * w i)) ∂μ < ∞ := by
    rw [lintegral_tsum fun i ↦ (hterm i).aemeasurable]
    have hcoord : ∀ i : ι, ∫⁻ η, ENNReal.ofReal (coord η i * w i) ∂μ = ENNReal.ofReal (w i) :=
      fun i ↦ by
        have hmap := lintegral_map (μ := μ) (f := fun r : ℝ ↦ ENNReal.ofReal (w i * r))
          ((measurable_const.mul measurable_id).ennreal_ofReal) (hmp i).measurable
        rw [(hmp i).map_eq] at hmap
        simp_rw [mul_comm (coord _ i) (w i)]
        rw [← hmap]
        simp_rw [ENNReal.ofReal_mul (hw i)]
        rw [lintegral_const_mul _ (by fun_prop : Measurable fun a : ℝ ↦ ENNReal.ofReal a),
          lintegral_ofReal_expMeasure_one, mul_one]
    simp_rw [hcoord]
    exact hsumm.tsum_ofReal_lt_top
  filter_upwards [hpos_all, ae_lt_top (measurable_tsum_countable hterm) hlint.ne] with η hpos hlt
  exact ⟨hpos, summable_of_tsum_ofReal_lt_top (fun i ↦ mul_nonneg (hpos i).le (hw i)) hlt⟩

private lemma ofReal_lt_ofReal_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a < ENNReal.ofReal b ↔ a < b :=
  ⟨fun h ↦ (ENNReal.ofReal_lt_ofReal_iff
      (ENNReal.ofReal_pos.mp (zero_le.trans_lt h))).mp h,
   fun h ↦ (ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt h)).mpr h⟩

private lemma sinr_ite_gt_ennreal_iff {ι : Type*} (h₀ l₀ θ noise : ℝ) (hθ : 0 ≤ θ)
    (hnoise : 0 < noise) (act : ι → Bool) {coord w : ι → ℝ} (hc : ∀ i, 0 < coord i)
    (hw : ∀ i, 0 ≤ w i) (hsum : Summable (fun i ↦ coord i * w i)) :
    (θ < h₀ * l₀ / (noise + ∑' i, if act i then coord i * w i else 0)) ↔
      ENNReal.ofReal (θ * noise) +
        ENNReal.ofReal θ * (∑' i, if act i then ENNReal.ofReal (coord i * w i) else 0) <
        ENNReal.ofReal (h₀ * l₀) := by
  have ht_nn : ∀ i, 0 ≤ if act i then coord i * w i else 0 := fun i ↦ by
    split_ifs <;> [exact mul_nonneg (hc i).le (hw i); exact le_rfl]
  have ht_sum : Summable (fun i ↦ if act i then coord i * w i else 0) :=
    Summable.of_nonneg_of_le ht_nn
      (fun i ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg (hc i).le (hw i)]) hsum
  have hI_nn : 0 ≤ ∑' i, if act i then coord i * w i else 0 := tsum_nonneg ht_nn
  have hden : 0 < noise + ∑' i, if act i then coord i * w i else 0 :=
    add_pos_of_pos_of_nonneg hnoise hI_nn
  have hts : ENNReal.ofReal (∑' i, if act i then coord i * w i else 0) =
      ∑' i, if act i then ENNReal.ofReal (coord i * w i) else 0 :=
    (ENNReal.ofReal_tsum_of_nonneg ht_nn ht_sum).trans
      (tsum_congr fun i ↦ by split_ifs <;> simp)
  rw [lt_div_iff₀ hden, ← ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hθ hden.le),
    mul_add, ENNReal.ofReal_add (mul_nonneg hθ hnoise.le) (mul_nonneg hθ hI_nn)]
  simp_rw [ENNReal.ofReal_mul hθ]
  rw [hts]

/-- Almost surely under the Palm Poisson law (`d ≥ 1`, `d < α`, `N ≥ 1`, `W > 0`, `N₀ > 0`),
the real-valued infinite-configuration FHMA slot SINR probability
`ℙ(θ < fhmaSINR | Φ = ω)` coincides with `(fhmaCondSuccessProb ... ω).toReal`. -/
public theorem fhmaSlotMeasure_real_sinr_gt_ae_palm (d N : ℕ) [NeZero d] [NeZero N] (lam : ℝ≥0)
    {α r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 < W)
    (hN₀ : 0 < N₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      (fhmaSlotMeasure ω x₀ N).real
          {η | θ < fhmaSINR α r₀ W N₀ x₀ ω N
            (fhmaSlotFadingInf ω x₀ η) (fhmaSlotSubbandInf ω x₀ η)} =
        (fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω).toReal := by
  have hnoise : 0 < W * N₀ / (N : ℝ) :=
    div_pos (mul_pos hW hN₀) (Nat.cast_pos.mpr (NeZero.pos N))
  filter_upwards [ae_zero_notMem_erasePt_palmPoissonConfigMeasure d lam x₀,
    ae_summable_norm_neg_rpow_palmPoissonConfigMeasure lam hdα x₀] with ω h0 hsumm
  have : Countable (ω.erasePt x₀).pts := (countable_pts_pointConfig (ω.erasePt x₀)).to_subtype
  have hae_set : {η | θ < fhmaSINR α r₀ W N₀ x₀ ω N
        (fhmaSlotFadingInf ω x₀ η) (fhmaSlotSubbandInf ω x₀ η)} =ᵐ[fhmaSlotMeasure ω x₀ N]
      fhmaSlotCaptureSet ω x₀ (fun x ↦ ‖x‖ ^ (-α)) (r₀ ^ (-α)) θ W N₀ := by
    filter_upwards [slotMeasure_ae_summable_of_mp (fhmaSlotMeasure_mp_coord_fst ω x₀)
      (fun x ↦ Real.rpow_nonneg (norm_nonneg x.1) (-α)) hsumm] with η ⟨hpos, hsum_η⟩
    have hiff := sinr_ite_gt_ennreal_iff (fhmaSlotFadingInf ω x₀ η x₀) (r₀ ^ (-α)) θ
      (W * N₀ / (N : ℝ)) hθ hnoise
      (fun x : (ω.erasePt x₀).pts ↦
        decide (fhmaSlotSubbandInf ω x₀ η x.1 = fhmaSlotSubbandInf ω x₀ η x₀))
      hpos (fun x ↦ Real.rpow_nonneg (norm_nonneg x.1) (-α)) hsum_η
    simp only [decide_eq_true_eq, ← fhmaSlotFadingInf_mem ω x₀ η] at hiff
    simpa [fhmaSINR_apply, fhmaSlotCaptureSet_def] using propext hiff
  rw [measureReal_congr hae_set]
  exact fhmaSlotMeasure_real_capture_eq_fhmaCondSuccessProb ω h0 hr₀ hθ hW.le hN₀.le

/-- Almost surely under the Palm Poisson law (`d ≥ 1`, `d < α`, `N ≥ 1`, `ε > 0`, `W > 0`,
`N₀ > 0`), the real-valued infinite-configuration bounded-path-loss FHMA slot SINR probability
`ℙ(θ < boundedFhmaSINR | Φ = ω)` coincides with `(boundedFhmaCondSuccessProb ... ω).toReal`. -/
public theorem boundedFhmaSlotMeasure_real_sinr_gt_ae_palm (d N : ℕ) [NeZero d] [NeZero N]
    (lam : ℝ≥0) {α ε r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hε : 0 < ε) (hr₀ : 0 ≤ r₀)
    (hθ : 0 ≤ θ) (hW : 0 < W) (hN₀ : 0 < N₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      (fhmaSlotMeasure ω x₀ N).real
          {η | θ < boundedFhmaSINR α ε r₀ W N₀ x₀ ω N
            (fhmaSlotFadingInf ω x₀ η) (fhmaSlotSubbandInf ω x₀ η)} =
        (boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω).toReal := by
  have hnoise : 0 < W * N₀ / (N : ℝ) :=
    div_pos (mul_pos hW hN₀) (Nat.cast_pos.mpr (NeZero.pos N))
  filter_upwards [ae_zero_notMem_erasePt_palmPoissonConfigMeasure d lam x₀,
    ae_summable_norm_neg_rpow_palmPoissonConfigMeasure lam hdα x₀] with ω h0 hsumm
  have : Countable (ω.erasePt x₀).pts := (countable_pts_pointConfig (ω.erasePt x₀)).to_subtype
  have hl_nn : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ (‖x‖ ^ α + ε)⁻¹ := fun x ↦
    inv_nonneg.mpr (add_pos_of_nonneg_of_pos (Real.rpow_nonneg (norm_nonneg x) α) hε).le
  have hsumm_bdd : Summable (fun x : (ω.erasePt x₀).pts ↦ (‖x.1‖ ^ α + ε)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun x ↦ hl_nn x.1) (fun x ↦ ?_) hsumm
    rw [Real.rpow_neg (norm_nonneg x.1)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr fun hx ↦ h0 (hx ▸ x.2)) α) (by linarith)
  have hae_set : {η | θ < boundedFhmaSINR α ε r₀ W N₀ x₀ ω N
        (fhmaSlotFadingInf ω x₀ η) (fhmaSlotSubbandInf ω x₀ η)} =ᵐ[fhmaSlotMeasure ω x₀ N]
      fhmaSlotCaptureSet ω x₀ (fun x ↦ (‖x‖ ^ α + ε)⁻¹) (r₀ ^ α + ε)⁻¹ θ W N₀ := by
    filter_upwards [slotMeasure_ae_summable_of_mp (fhmaSlotMeasure_mp_coord_fst ω x₀)
      (fun x ↦ hl_nn x.1) hsumm_bdd] with η ⟨hpos, hsum_η⟩
    have hiff := sinr_ite_gt_ennreal_iff (fhmaSlotFadingInf ω x₀ η x₀) (r₀ ^ α + ε)⁻¹ θ
      (W * N₀ / (N : ℝ)) hθ hnoise
      (fun x : (ω.erasePt x₀).pts ↦
        decide (fhmaSlotSubbandInf ω x₀ η x.1 = fhmaSlotSubbandInf ω x₀ η x₀))
      hpos (fun x ↦ hl_nn x.1) hsum_η
    simp only [decide_eq_true_eq, ← fhmaSlotFadingInf_mem ω x₀ η] at hiff
    simpa [boundedFhmaSINR_apply, fhmaSlotCaptureSet_def] using propext hiff
  rw [measureReal_congr hae_set]
  exact boundedFhmaSlotMeasure_real_capture_eq_boundedFhmaCondSuccessProb
    ω x₀ hε hr₀ hθ hW.le hN₀.le

/-- Almost surely under the Palm Poisson law (`d ≥ 1`, `d < α`, `W > 0`, `N₀ > 0`), the
real-valued infinite-configuration ALOHA slot capture probability `ℙ(tx_{x₀} ∧ θ < alohaSINR)`
coincides with `(alohaCondSuccessProb ... ω).toReal`. -/
public theorem alohaSlotMeasure_real_sinr_gt_ae_palm (d : ℕ) [NeZero d] (lam : ℝ≥0)
    (p : unitInterval) {α r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ)
    (hW : 0 < W) (hN₀ : 0 < N₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      (alohaSlotMeasure ω x₀ p).real
          {η | alohaSlotActiveInf ω x₀ η x₀ = true ∧
            θ < alohaSINR α r₀ W N₀ x₀ ω
              (alohaSlotFadingInf ω x₀ η) (alohaSlotActiveInf ω x₀ η)} =
        (alohaCondSuccessProb d α r₀ θ W N₀ (p : ℝ) x₀ ω).toReal := by
  have hnoise : 0 < W * N₀ := mul_pos hW hN₀
  filter_upwards [ae_zero_notMem_erasePt_palmPoissonConfigMeasure d lam x₀,
    ae_summable_norm_neg_rpow_palmPoissonConfigMeasure lam hdα x₀] with ω h0 hsumm
  have : Countable (ω.erasePt x₀).pts := (countable_pts_pointConfig (ω.erasePt x₀)).to_subtype
  have hae_set : {η | alohaSlotActiveInf ω x₀ η x₀ = true ∧
        θ < alohaSINR α r₀ W N₀ x₀ ω
          (alohaSlotFadingInf ω x₀ η) (alohaSlotActiveInf ω x₀ η)} =ᵐ[alohaSlotMeasure ω x₀ p]
      alohaSlotCaptureSet ω x₀ α r₀ θ W N₀ := by
    filter_upwards [slotMeasure_ae_summable_of_mp (alohaSlotMeasure_mp_coord_fst ω x₀ p)
      (fun x ↦ Real.rpow_nonneg (norm_nonneg x.1) (-α)) hsumm] with η ⟨hpos, hsum_η⟩
    have hiff := sinr_ite_gt_ennreal_iff (alohaSlotFadingInf ω x₀ η x₀) (r₀ ^ (-α)) θ
      (W * N₀) hθ hnoise (fun x : (ω.erasePt x₀).pts ↦ alohaSlotActiveInf ω x₀ η x.1)
      hpos (fun x ↦ Real.rpow_nonneg (norm_nonneg x.1) (-α)) hsum_η
    simp only [← alohaSlotFadingInf_mem ω x₀ η] at hiff
    simpa [alohaSINR_apply, alohaSlotCaptureSet_def] using propext (and_congr_right fun _ ↦ hiff)
  rw [measureReal_congr hae_set]
  exact alohaSlotMeasure_real_capture_eq_alohaCondSuccessProb ω h0 p hr₀ hθ hW.le hN₀.le

private lemma clampUnitInterval_eq_of_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} {x : ℝ≥0∞}
    (heq : μ.real s = x.toReal) :
    clampUnitInterval x =
      ⟨μ.real s, measureReal_nonneg,
        (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ⟩ := by
  ext; change min x.toReal 1 = μ.real s
  rw [← heq, min_eq_left ((measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ)]

/-- Identification of `fhmaLocalDelayMeasure` as the `dtsSumKernel N` mixture over the explicit
infinite-configuration FHMA slot capture probability `fhmaSlotCaptureSet`. -/
public theorem fhmaLocalDelayMeasure_eq_slotCapture_mixture {d N : ℕ} [NeZero d] [NeZero N]
    (lam : ℝ≥0) {α r₀ θ W N₀ : ℝ} (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀ =
      dtsSumKernel N ∘ₘ
        ((palmPoissonConfigMeasure d lam x₀).map
          (fun ω ↦ clampUnitInterval
            ((fhmaSlotMeasure ω x₀ N)
              (fhmaSlotCaptureSet ω x₀ (fun x ↦ ‖x‖ ^ (-α)) (r₀ ^ (-α)) θ W N₀)))) := by
  rw [fhmaLocalDelayMeasure_def]; congr 1; refine Measure.map_congr ?_
  filter_upwards [ae_zero_notMem_erasePt_palmPoissonConfigMeasure d lam x₀] with ω h0
  rw [fhmaSlotMeasure_capture_eq_fhmaCondSuccessProb ω h0 hr₀ hθ hW hN₀]

/-- Identification of `alohaLocalDelayMeasure` as the `dtsKernel` mixture over the explicit
infinite-configuration ALOHA slot capture probability `alohaSlotCaptureSet`. -/
public theorem alohaLocalDelayMeasure_eq_slotCapture_mixture {d : ℕ} [NeZero d] (lam : ℝ≥0)
    (p : unitInterval) {α r₀ θ W N₀ : ℝ} (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    alohaLocalDelayMeasure d lam α r₀ θ W N₀ (p : ℝ) x₀ =
      dtsKernel ∘ₘ
        ((palmPoissonConfigMeasure d lam x₀).map
          (fun ω ↦ clampUnitInterval
            ((alohaSlotMeasure ω x₀ p) (alohaSlotCaptureSet ω x₀ α r₀ θ W N₀)))) := by
  rw [alohaLocalDelayMeasure_def]; congr 1; refine Measure.map_congr ?_
  filter_upwards [ae_zero_notMem_erasePt_palmPoissonConfigMeasure d lam x₀] with ω h0
  rw [alohaSlotMeasure_capture_eq_alohaCondSuccessProb ω h0 p hr₀ hθ hW hN₀]

/-- Identification of `boundedFhmaLocalDelayMeasure` as the `dtsSumKernel N` mixture over the
explicit infinite-configuration bounded-path-loss FHMA slot capture probability. -/
public theorem boundedFhmaLocalDelayMeasure_eq_slotCapture_mixture {d N : ℕ} [NeZero N]
    (lam : ℝ≥0) {α ε r₀ θ W N₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W)
    (hN₀ : 0 ≤ N₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    boundedFhmaLocalDelayMeasure d N lam α ε r₀ θ W N₀ x₀ =
      dtsSumKernel N ∘ₘ
        ((palmPoissonConfigMeasure d lam x₀).map
          (fun ω ↦ clampUnitInterval
            ((fhmaSlotMeasure ω x₀ N)
              (fhmaSlotCaptureSet ω x₀ (fun x ↦ (‖x‖ ^ α + ε)⁻¹) (r₀ ^ α + ε)⁻¹ θ W N₀)))) := by
  simp_rw [boundedFhmaLocalDelayMeasure_def,
    boundedFhmaSlotMeasure_capture_eq_boundedFhmaCondSuccessProb _ _ hε hr₀ hθ hW hN₀]

/-- Identification of `fhmaLocalDelayMeasure` as the `dtsSumKernel N` mixture over the explicit
infinite-configuration Rayleigh-MAC SINR exceedance probability `ℙ(θ < fhmaSINR | Φ = ω)`. -/
public theorem fhmaLocalDelayMeasure_eq_sinr_mixture {d N : ℕ} [NeZero d] [NeZero N] (lam : ℝ≥0)
    {α r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 < W)
    (hN₀ : 0 < N₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀ =
      dtsSumKernel N ∘ₘ
        ((palmPoissonConfigMeasure d lam x₀).map (fun ω ↦
          ⟨(fhmaSlotMeasure ω x₀ N).real
              {η | θ < fhmaSINR α r₀ W N₀ x₀ ω N
                (fhmaSlotFadingInf ω x₀ η) (fhmaSlotSubbandInf ω x₀ η)},
            measureReal_nonneg,
            (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)) := by
  rw [fhmaLocalDelayMeasure_def]; congr 1; refine Measure.map_congr ?_
  filter_upwards [fhmaSlotMeasure_real_sinr_gt_ae_palm d N lam hdα hr₀ hθ hW hN₀ x₀] with ω hω
  exact clampUnitInterval_eq_of_measureReal hω

/-- Identification of `alohaLocalDelayMeasure` as the `dtsKernel` mixture over the explicit
infinite-configuration ALOHA capture probability `ℙ(tx_{x₀} ∧ θ < alohaSINR | Φ = ω)`. -/
public theorem alohaLocalDelayMeasure_eq_sinr_mixture {d : ℕ} [NeZero d] (lam : ℝ≥0)
    (p : unitInterval) {α r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ)
    (hW : 0 < W) (hN₀ : 0 < N₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    alohaLocalDelayMeasure d lam α r₀ θ W N₀ (p : ℝ) x₀ =
      dtsKernel ∘ₘ
        ((palmPoissonConfigMeasure d lam x₀).map (fun ω ↦
          ⟨(alohaSlotMeasure ω x₀ p).real
              {η | alohaSlotActiveInf ω x₀ η x₀ = true ∧
                θ < alohaSINR α r₀ W N₀ x₀ ω
                  (alohaSlotFadingInf ω x₀ η) (alohaSlotActiveInf ω x₀ η)},
            measureReal_nonneg,
            (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)) := by
  rw [alohaLocalDelayMeasure_def]; congr 1; refine Measure.map_congr ?_
  filter_upwards [alohaSlotMeasure_real_sinr_gt_ae_palm d lam p hdα hr₀ hθ hW hN₀ x₀] with ω hω
  exact clampUnitInterval_eq_of_measureReal hω

/-- Identification of `boundedFhmaLocalDelayMeasure` as the `dtsSumKernel N` mixture over the
explicit infinite-configuration bounded-path-loss SINR exceedance probability
`ℙ(θ < boundedFhmaSINR | Φ = ω)`. -/
public theorem boundedFhmaLocalDelayMeasure_eq_sinr_mixture {d N : ℕ} [NeZero d] [NeZero N]
    (lam : ℝ≥0) {α ε r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hε : 0 < ε) (hr₀ : 0 ≤ r₀)
    (hθ : 0 ≤ θ) (hW : 0 < W) (hN₀ : 0 < N₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    boundedFhmaLocalDelayMeasure d N lam α ε r₀ θ W N₀ x₀ =
      dtsSumKernel N ∘ₘ
        ((palmPoissonConfigMeasure d lam x₀).map (fun ω ↦
          ⟨(fhmaSlotMeasure ω x₀ N).real
              {η | θ < boundedFhmaSINR α ε r₀ W N₀ x₀ ω N
                (fhmaSlotFadingInf ω x₀ η) (fhmaSlotSubbandInf ω x₀ η)},
            measureReal_nonneg,
            (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)) := by
  rw [boundedFhmaLocalDelayMeasure_def]; congr 1; refine Measure.map_congr ?_
  filter_upwards
    [boundedFhmaSlotMeasure_real_sinr_gt_ae_palm d N lam hdα hε hr₀ hθ hW hN₀ x₀] with ω hω
  exact clampUnitInterval_eq_of_measureReal hω

end Papers.arxiv_1304_1851
