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
public import PaperLib.Probability.StochasticGeometry.GeneratingFunctional
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Mean and Variance of Local Delay for FHMA and Slotted ALOHA

Formalizes Section III (`paper.tex:260–607`) under standard Lean axioms:

- **Section III-A-1 (FHMA mean local delay)**: Theorem 1 (`fhma_mean_local_delay`, Eq. 5),
  infinite delay at `N = 1` (`lintegral_inv_fhmaCondSuccessProb_one_eq_top`,
  `fhma_mean_local_delay_one_eq_top`), static sub-band divergence
  (`static_fhma_mean_local_delay_eq_top`), and large-`N` asymptotic expansion
  (`fhmaMeanDelay_asymptotic`).
- **Section III-A-2 (FHMA local delay variance)**: Theorem 2 (`fhma_local_delay_variance`, Eq. 11).
- **Section III-B (ALOHA mean and variance)**: Theorem 3 (`aloha_mean_local_delay`, Eq. 14),
  infinite delay at `p = 1` (`aloha_mean_local_delay_one_eq_top`), and Theorem 4
  (`aloha_local_delay_variance`, Eq. 17).
- **Section III-C (Comparison and asymptotic scaling)**: noiseless mean coincidence
  (`alohaMeanDelay_one_div_eq_fhmaMeanDelay`), strict variance dominance
  (`alohaDelayVariance_one_div_sub_fhmaDelayVariance_noiseless`,
  `fhmaDelayVariance_lt_alohaDelayVariance_one_div`), and Proposition 1 scaling
  (`fhmaDelayVariance_asymptotic`, `fhmaDelayVariance_isTheta_one`,
  `alohaDelayVariance_one_div_isTheta_sq`, Eqs. 20–21).
-/

noncomputable section

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1304_1851

/-! ### 1. Reciprocal-moment bridges via Slivnyak reduction and the Poisson PGFL -/

private lemma measurable_erasePt_const {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable (PointConfig.erasePt x₀) :=
  measurable_erasePt_pair.comp (measurable_const.prodMk measurable_id)

private lemma ae_erasePt_tprodPts_ofReal_ne_zero {d : ℕ} [NeZero d] (lam : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable u) (hu_pos : ∀ x, 0 < u x) (hu_le : ∀ x, u x ≤ 1)
    (hu_int : Integrable (fun x ↦ (u x)⁻¹ - 1)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      (ω.erasePt x₀).tprodPts (fun x ↦ ENNReal.ofReal (u x)) ≠ 0 := by
  have := nontrivial_euclideanSpace_of_neZero d
  have hm_prod := measurable_tprodPts_of_le_one hu_meas.ennreal_ofReal
    (fun x ↦ ENNReal.ofReal_le_one.mpr (hu_le x))
  have hset : MeasurableSet {η : PointConfig (EuclideanSpace ℝ (Fin d)) |
      η.tprodPts (fun x ↦ ENNReal.ofReal (u x)) = 0} :=
    hm_prod (measurableSet_singleton 0)
  have hae_poi := ae_tprodPts_ofReal_ne_zero_poissonConfigMeasure lam
    (volume : Measure (EuclideanSpace ℝ (Fin d))) hu_meas hu_pos hu_le hu_int
  rw [ae_iff]
  simp_rw [Classical.not_not]
  change palmPoissonConfigMeasure d lam x₀
    (PointConfig.erasePt x₀ ⁻¹' {η | η.tprodPts (fun x ↦ ENNReal.ofReal (u x)) = 0}) = 0
  rw [← Measure.map_apply (measurable_erasePt_const x₀) hset,
    map_erasePt_palmPoissonConfigMeasure]
  simpa only [Classical.not_not] using ae_iff.mp hae_poi

private lemma palm_erasePt_ofReal_mul_integral {d : ℕ} [NeZero d] (lam : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) {F : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hm_F : Measurable F)
    (hint_poi : Integrable (fun η ↦ (F η).toReal)
      (poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    {E c : ℝ} (hc : 0 ≤ c)
    (hval_poi : ∫ η, (F η).toReal
      ∂poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d))) = E) :
    Integrable (fun ω ↦ (ENNReal.ofReal c * F (ω.erasePt x₀)).toReal)
        (palmPoissonConfigMeasure d lam x₀) ∧
      ∫ ω, (ENNReal.ofReal c * F (ω.erasePt x₀)).toReal
        ∂palmPoissonConfigMeasure d lam x₀ = c * E := by
  have hint_erase : Integrable (fun ω ↦ (F (ω.erasePt x₀)).toReal)
      (palmPoissonConfigMeasure d lam x₀) := by
    refine (integrable_map_measure hm_F.ennreal_toReal.aestronglyMeasurable
      (measurable_erasePt_const x₀).aemeasurable).mp ?_
    rw [map_erasePt_palmPoissonConfigMeasure]
    exact hint_poi
  have heq : (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      (ENNReal.ofReal c * F (ω.erasePt x₀)).toReal) =
      fun ω ↦ c * (F (ω.erasePt x₀)).toReal := funext fun ω ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  have hmap : ∫ ω, (F (ω.erasePt x₀)).toReal ∂palmPoissonConfigMeasure d lam x₀ =
      ∫ η, (F η).toReal
        ∂Measure.map (PointConfig.erasePt x₀) (palmPoissonConfigMeasure d lam x₀) :=
    (integral_map (measurable_erasePt_const x₀).aemeasurable
      hm_F.ennreal_toReal.aestronglyMeasurable).symm
  refine ⟨heq ▸ hint_erase.const_mul c, ?_⟩
  rw [heq, integral_const_mul, hmap, map_erasePt_palmPoissonConfigMeasure, hval_poi]

private lemma integral_const_inv_palm {d : ℕ} (lam : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) {Q : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    {c : ℝ} (hc : 0 < c)
    (hae : ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀, Q ω = ENNReal.ofReal c) :
    (∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀, Q ω ≠ 0) ∧
      Integrable (fun ω ↦ ((Q ω)⁻¹).toReal) (palmPoissonConfigMeasure d lam x₀) ∧
      Integrable (fun ω ↦ ((Q ω)⁻¹ ^ 2).toReal) (palmPoissonConfigMeasure d lam x₀) ∧
      ∫ ω, ((Q ω)⁻¹).toReal ∂palmPoissonConfigMeasure d lam x₀ = c⁻¹ ∧
      ∫ ω, ((Q ω)⁻¹ ^ 2).toReal ∂palmPoissonConfigMeasure d lam x₀ = (c⁻¹) ^ 2 := by
  have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hne : ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀, Q ω ≠ 0 := by
    filter_upwards [hae] with ω hω; rw [hω]; exact hc_ne0
  have hc1 : (fun ω ↦ ((Q ω)⁻¹).toReal) =ᵐ[palmPoissonConfigMeasure d lam x₀] fun _ ↦ c⁻¹ := by
    filter_upwards [hae] with ω hω; rw [hω, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc.le]
  have hc2 :
      (fun ω ↦ ((Q ω)⁻¹ ^ 2).toReal) =ᵐ[palmPoissonConfigMeasure d lam x₀] fun _ ↦ (c⁻¹) ^ 2 := by
    filter_upwards [hae] with ω hω
    rw [hω, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc.le]
  refine ⟨hne, (integrable_const c⁻¹).congr hc1.symm,
    (integrable_const ((c⁻¹) ^ 2)).congr hc2.symm, ?_, ?_⟩
  · rw [integral_congr_ae hc1, integral_const, probReal_univ, one_smul]
  · rw [integral_congr_ae hc2, integral_const, probReal_univ, one_smul]

private lemma integrable_and_integral_inv_tprodPts_palm {d : ℕ} [NeZero d] (lam : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable u) (hu_pos : ∀ x, 0 < u x) (hu_le : ∀ x, u x ≤ 1)
    (hu_int : Integrable (fun x ↦ (u x)⁻¹ - 1)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) {c : ℝ} (hc : 0 < c) :
    let Q : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
      fun ω ↦ ENNReal.ofReal c * ∏' x : (ω.erasePt x₀).pts, ENNReal.ofReal (u x.1)
    (∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀, Q ω ≠ 0) ∧
      Integrable (fun ω ↦ ((Q ω)⁻¹).toReal) (palmPoissonConfigMeasure d lam x₀) ∧
      ∫ ω, ((Q ω)⁻¹).toReal ∂palmPoissonConfigMeasure d lam x₀ =
        c⁻¹ * Real.exp ((lam : ℝ) * ∫ x, ((u x)⁻¹ - 1) ∂volume) := by
  intro Q
  have := nontrivial_euclideanSpace_of_neZero d
  have hle' : ∀ x, ENNReal.ofReal (u x) ≤ 1 := fun x ↦ ENNReal.ofReal_le_one.mpr (hu_le x)
  have hm_prod := measurable_tprodPts_of_le_one hu_meas.ennreal_ofReal hle'
  have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hc_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hQ_eq : ∀ ω, Q ω = ENNReal.ofReal c *
      (ω.erasePt x₀).tprodPts (fun x ↦ ENNReal.ofReal (u x)) :=
    fun ω ↦ by dsimp only [Q]; rw [PointConfig.tprodPts_apply]
  have hQ_inv : ∀ ω, (Q ω)⁻¹ = ENNReal.ofReal c⁻¹ *
      ((ω.erasePt x₀).tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹ := fun ω ↦ by
    rw [hQ_eq, ENNReal.mul_inv (Or.inl hc_ne0) (Or.inl hc_top), ENNReal.ofReal_inv_of_pos hc]
  have hae_Q : ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀, Q ω ≠ 0 := by
    filter_upwards [ae_erasePt_tprodPts_ofReal_ne_zero lam x₀ hu_meas hu_pos hu_le hu_int] with
      ω hω
    rw [hQ_eq]; exact mul_ne_zero hc_ne0 hω
  obtain ⟨hint, hval⟩ := palm_erasePt_ofReal_mul_integral lam x₀ hm_prod.inv
    (integrable_inv_tprodPts_poissonConfigMeasure lam
      (volume : Measure (EuclideanSpace ℝ (Fin d))) hu_meas hu_pos hu_le hu_int)
    (inv_nonneg.mpr hc.le)
    (integral_inv_tprodPts_poissonConfigMeasure lam
      (volume : Measure (EuclideanSpace ℝ (Fin d))) hu_meas hu_pos hu_le hu_int)
  simp_rw [hQ_inv]
  exact ⟨hae_Q, hint, hval⟩

private lemma integrable_and_integral_inv_sq_tprodPts_palm {d : ℕ} [NeZero d] (lam : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable u) (hu_pos : ∀ x, 0 < u x) (hu_le : ∀ x, u x ≤ 1)
    (hu2_int : Integrable (fun x ↦ (u x)⁻¹ ^ 2 - 1)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) {c : ℝ} (hc : 0 < c) :
    let Q : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
      fun ω ↦ ENNReal.ofReal c * ∏' x : (ω.erasePt x₀).pts, ENNReal.ofReal (u x.1)
    Integrable (fun ω ↦ ((Q ω)⁻¹ ^ 2).toReal) (palmPoissonConfigMeasure d lam x₀) ∧
      ∫ ω, ((Q ω)⁻¹ ^ 2).toReal ∂palmPoissonConfigMeasure d lam x₀ =
        (c⁻¹) ^ 2 * Real.exp ((lam : ℝ) * ∫ x, ((u x)⁻¹ ^ 2 - 1) ∂volume) := by
  intro Q
  have := nontrivial_euclideanSpace_of_neZero d
  have hle' : ∀ x, ENNReal.ofReal (u x) ≤ 1 := fun x ↦ ENNReal.ofReal_le_one.mpr (hu_le x)
  have hm_sq : Measurable fun η : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      (η.tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹ ^ 2 :=
    (measurable_tprodPts_of_le_one hu_meas.ennreal_ofReal hle').inv.pow_const 2
  have hlin_poi : ∫⁻ η, (η.tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹ ^ 2
      ∂poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (Real.exp ((lam : ℝ) * ∫ x, ((u x)⁻¹ ^ 2 - 1) ∂volume)) := by
    rw [lintegral_inv_tprodPts_pow_poissonConfigMeasure_of_le_one lam
      (volume : Measure (EuclideanSpace ℝ (Fin d))) hu_meas.ennreal_ofReal hle' 2]
    have hsub : ∀ x, (ENNReal.ofReal (u x))⁻¹ ^ 2 - 1 = ENNReal.ofReal ((u x)⁻¹ ^ 2 - 1) :=
      fun x ↦ by
        rw [← ENNReal.ofReal_inv_of_pos (hu_pos x),
          ← ENNReal.ofReal_pow (inv_nonneg.mpr (hu_pos x).le), ← ENNReal.ofReal_one,
          ENNReal.ofReal_sub _ zero_le_one]
    simp_rw [hsub]
    have hnn : ∀ x, 0 ≤ (u x)⁻¹ ^ 2 - 1 := fun x ↦ by
      have h1 : 1 ≤ (u x)⁻¹ := (one_le_inv₀ (hu_pos x)).mpr (hu_le x); nlinarith
    rw [← ofReal_integral_eq_lintegral_ofReal hu2_int (Filter.Eventually.of_forall hnn),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul lam.coe_nonneg]
    have hp_nn : 0 ≤ (lam : ℝ) * ∫ x, ((u x)⁻¹ ^ 2 - 1) ∂volume :=
      mul_nonneg lam.coe_nonneg (integral_nonneg hnn)
    have hcoe : ((ENNReal.ofReal ((lam : ℝ) * ∫ x, ((u x)⁻¹ ^ 2 - 1) ∂volume) : ℝ≥0∞) : EReal) =
        (((lam : ℝ) * ∫ x, ((u x)⁻¹ ^ 2 - 1) ∂volume : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hp_nn]
    rw [hcoe, EReal.exp_coe]
  have hne_poi : ∫⁻ η, (η.tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹ ^ 2
      ∂poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d))) ≠ ∞ :=
    hlin_poi ▸ ENNReal.ofReal_ne_top
  have hval_poi : ∫ η, ((η.tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹ ^ 2).toReal
      ∂poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      Real.exp ((lam : ℝ) * ∫ x, ((u x)⁻¹ ^ 2 - 1) ∂volume) := by
    rw [integral_toReal hm_sq.aemeasurable (ae_lt_top hm_sq hne_poi), hlin_poi,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hc_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hQ_inv2 : ∀ ω, (Q ω)⁻¹ ^ 2 = ENNReal.ofReal ((c⁻¹) ^ 2) *
      ((ω.erasePt x₀).tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹ ^ 2 := fun ω ↦ by
    dsimp only [Q]
    rw [PointConfig.tprodPts_apply, ENNReal.mul_inv (Or.inl hc_ne0) (Or.inl hc_top), mul_pow,
      ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_pow (inv_nonneg.mpr hc.le)]
  simp_rw [hQ_inv2]
  exact palm_erasePt_ofReal_mul_integral lam x₀ hm_sq
    (integrable_toReal_of_lintegral_ne_top hm_sq.aemeasurable hne_poi) (sq_nonneg _) hval_poi

/-! ### 2. FHMA Mean Local Delay — Theorem 1 (Eq. 5, L266–371) -/

private lemma fhmaInterfererFactor_inv_sub_one {d N : ℕ} (hN : 2 ≤ N) {α r₀ θ : ℝ}
    (hr₀ : 0 < r₀) (hθ : 0 < θ) (x : EuclideanSpace ℝ (Fin d)) :
    let c : ℝ := (N : ℝ) / (((N : ℝ) - 1) * θ * r₀ ^ α)
    (fhmaInterfererFactor N α r₀ θ x)⁻¹ - 1 =
      (1 / ((N : ℝ) - 1)) * (c * ‖x‖ ^ α + 1)⁻¹ := by
  intro c
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hrp : 0 < r₀ ^ α := Real.rpow_pos_of_pos hr₀ α
  have hK : 0 < θ * r₀ ^ α := mul_pos hθ hrp
  have hx : 0 ≤ ‖x‖ ^ α := Real.rpow_nonneg (norm_nonneg x) α
  have hd1 : ‖x‖ ^ α + θ * r₀ ^ α ≠ 0 := (add_pos_of_nonneg_of_pos hx hK).ne'
  have hd2 : ‖x‖ ^ α + ((N : ℝ) - 1) / (N : ℝ) * (θ * r₀ ^ α) ≠ 0 :=
    (add_pos_of_nonneg_of_pos hx (mul_pos (div_pos (by linarith) (by linarith)) hK)).ne'
  have hd3 : c * ‖x‖ ^ α + 1 ≠ 0 := by
    have hc0 : 0 < c := div_pos (by linarith) (mul_pos (mul_pos (by linarith) hθ) hrp)
    positivity
  have hd4 : ‖x‖ ^ α * (N : ℝ) - θ * r₀ ^ α + θ * r₀ ^ α * (N : ℝ) ≠ 0 := by nlinarith
  have hd5 : ‖x‖ ^ α * (N : ℝ) + θ * r₀ ^ α * ((N : ℝ) - 1) ≠ 0 := by nlinarith
  rw [fhmaInterfererFactor_def, inv_div]
  dsimp only [c] at hd3 ⊢
  field_simp [hd1, hd2, hd3, hd4, hd5, hN0, hN1, hK.ne']
  ring

private lemma fhma_c_rpow_neg_delta {d N : ℕ} (hN : 2 ≤ N) {α r₀ θ : ℝ}
    (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) :
    let c : ℝ := (N : ℝ) / (((N : ℝ) - 1) * θ * r₀ ^ α)
    c ^ (-pathLossRatio d α) =
      (((N : ℝ) - 1) ^ pathLossRatio d α / (N : ℝ) ^ pathLossRatio d α) *
        θ ^ pathLossRatio d α * r₀ ^ d := by
  intro c
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  have hrp : 0 < r₀ ^ α := Real.rpow_pos_of_pos hr₀ α
  have hc0 : 0 < c := div_pos hN0 (mul_pos (mul_pos hN1 hθ) hrp)
  have hcinv : c⁻¹ = (((N : ℝ) - 1) / (N : ℝ)) * θ * r₀ ^ α := by
    dsimp only [c]; field_simp [hN0.ne', hN1.ne', hθ.ne', hrp.ne']
  have hr₀_pow : (r₀ ^ α) ^ pathLossRatio d α = (r₀ : ℝ) ^ d := by
    rw [← Real.rpow_mul hr₀.le, pathLossRatio_def, mul_div_cancel₀ _ hα.ne', Real.rpow_natCast]
  rw [Real.rpow_neg hc0.le, ← Real.inv_rpow hc0.le, hcinv,
    Real.mul_rpow (mul_nonneg (div_nonneg hN1.le hN0.le) hθ.le) hrp.le,
    Real.mul_rpow (div_nonneg hN1.le hN0.le) hθ.le, Real.div_rpow hN1.le hN0.le, hr₀_pow]

private lemma integrable_sub_one_of_inv_sub_one_eq {d : ℕ} [NeZero d] {α : ℝ}
    (hdα : (d : ℝ) < α) {c k : ℝ} (hc0 : 0 < c) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, (f x)⁻¹ - 1 = k * (c * ‖x‖ ^ α + 1)⁻¹) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x)⁻¹ - 1)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), ((f x)⁻¹ - 1) ∂volume =
        k * ∫ x : EuclideanSpace ℝ (Fin d), (c * ‖x‖ ^ α + 1)⁻¹ ∂volume := by
  obtain ⟨hint1, _⟩ := integral_inv_norm_rpow_add d hdα hc0
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x)⁻¹ - 1) =
      fun x ↦ k * (c * ‖x‖ ^ α + 1)⁻¹ := funext hf
  refine ⟨heq ▸ hint1.const_mul _, ?_⟩
  rw [heq, integral_const_mul]

private lemma integrable_sq_sub_one_of_inv_sub_one_eq {d : ℕ} [NeZero d] {α : ℝ}
    (hdα : (d : ℝ) < α) {c k : ℝ} (hc0 : 0 < c) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, (f x)⁻¹ - 1 = k * (c * ‖x‖ ^ α + 1)⁻¹) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x)⁻¹ ^ 2 - 1)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), ((f x)⁻¹ ^ 2 - 1) ∂volume =
        k ^ 2 * ∫ x : EuclideanSpace ℝ (Fin d), ((c * ‖x‖ ^ α + 1)⁻¹) ^ 2 ∂volume +
          (2 * k) * ∫ x : EuclideanSpace ℝ (Fin d), (c * ‖x‖ ^ α + 1)⁻¹ ∂volume := by
  obtain ⟨hint1, _⟩ := integral_inv_norm_rpow_add d hdα hc0
  obtain ⟨hint2, _⟩ := integral_inv_sq_norm_rpow_add d hdα hc0
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x)⁻¹ ^ 2 - 1) =
      fun x ↦ k ^ 2 * ((c * ‖x‖ ^ α + 1)⁻¹) ^ 2 + (2 * k) * (c * ‖x‖ ^ α + 1)⁻¹ := by
    ext x; rw [show (f x)⁻¹ ^ 2 - 1 = ((f x)⁻¹ - 1) ^ 2 + 2 * ((f x)⁻¹ - 1) by ring, hf]; ring
  refine ⟨heq ▸ (hint2.const_mul _).add (hint1.const_mul _), ?_⟩
  rw [heq, integral_add (hint2.const_mul _) (hint1.const_mul _), integral_const_mul,
    integral_const_mul]

private lemma fhma_first_exponent_integral {d N : ℕ} [NeZero d] (hN : 2 ≤ N) (lam : ℝ≥0)
    {α r₀ θ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (fhmaInterfererFactor N α r₀ θ x)⁻¹ - 1)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      (lam : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d),
          ((fhmaInterfererFactor N α r₀ θ x)⁻¹ - 1) ∂volume =
        interferenceConst d lam α r₀ θ /
          (((N : ℝ) - 1) ^ (1 - pathLossRatio d α) * (N : ℝ) ^ pathLossRatio d α) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  let c : ℝ := (N : ℝ) / (((N : ℝ) - 1) * θ * r₀ ^ α)
  have hc0 : 0 < c := div_pos hN0 (mul_pos (mul_pos hN1 hθ) (Real.rpow_pos_of_pos hr₀ α))
  obtain ⟨_, hval_c⟩ := integral_inv_norm_rpow_add d hdα hc0
  obtain ⟨hint, hint_eq⟩ := integrable_sub_one_of_inv_sub_one_eq hdα hc0
    (fhmaInterfererFactor_inv_sub_one (α := α) hN hr₀ hθ)
  refine ⟨hint, ?_⟩
  rw [hint_eq, hval_c, fhma_c_rpow_neg_delta hN hdα hr₀ hθ,
    interferenceConst_def, Real.rpow_sub hN1, Real.rpow_one]
  have hN1_pow : ((N : ℝ) - 1) ^ pathLossRatio d α ≠ 0 := (Real.rpow_pos_of_pos hN1 _).ne'
  have hN_pow : (N : ℝ) ^ pathLossRatio d α ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  field_simp [hN1.ne', hN1_pow, hN_pow]

private lemma fhma_second_exponent_integral {d N : ℕ} [NeZero d] (hN : 2 ≤ N) (lam : ℝ≥0)
    {α r₀ θ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (fhmaInterfererFactor N α r₀ θ x)⁻¹ ^ 2 - 1)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      (lam : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d),
          ((fhmaInterfererFactor N α r₀ θ x)⁻¹ ^ 2 - 1) ∂volume =
        (2 * (N : ℝ) - 1 - pathLossRatio d α) * interferenceConst d lam α r₀ θ /
          ((N : ℝ) ^ pathLossRatio d α * ((N : ℝ) - 1) ^ (2 - pathLossRatio d α)) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  let c : ℝ := (N : ℝ) / (((N : ℝ) - 1) * θ * r₀ ^ α)
  have hc0 : 0 < c := div_pos hN0 (mul_pos (mul_pos hN1 hθ) (Real.rpow_pos_of_pos hr₀ α))
  obtain ⟨_, hval1⟩ := integral_inv_norm_rpow_add d hdα hc0
  obtain ⟨_, hval2⟩ := integral_inv_sq_norm_rpow_add d hdα hc0
  obtain ⟨hint, hint_eq⟩ := integrable_sq_sub_one_of_inv_sub_one_eq hdα hc0
    (fhmaInterfererFactor_inv_sub_one (α := α) hN hr₀ hθ)
  refine ⟨hint, ?_⟩
  rw [hint_eq, hval2, hval1, fhma_c_rpow_neg_delta hN hdα hr₀ hθ,
    interferenceConst_def, Real.rpow_sub hN1, Real.rpow_two]
  have hN1_pow : ((N : ℝ) - 1) ^ pathLossRatio d α ≠ 0 := (Real.rpow_pos_of_pos hN1 _).ne'
  have hN_pow : (N : ℝ) ^ pathLossRatio d α ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  field_simp [hN1.ne', hN1_pow, hN_pow]; ring

private lemma erasePt_tprodPts_ofReal_eq_one {d : ℕ} [NeZero d] (lam : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ x, x ≠ 0 → g x = 1) :
    ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      (∏' x : (ω.erasePt x₀).pts, ENNReal.ofReal (g x.1)) = 1 := by
  filter_upwards [ae_zero_notMem_erasePt_palmPoissonConfigMeasure d lam x₀] with ω hω
  have hpt : ∀ x : (ω.erasePt x₀).pts, ENNReal.ofReal (g x.1) = 1 := fun x ↦ by
    rw [hg x.1 (fun h ↦ hω (h ▸ x.2)), ENNReal.ofReal_one]
  simp_rw [hpt]; exact tprod_one

private lemma fhmaCondSuccessProb_zero_theta_ae {d N : ℕ} [NeZero d] (lam : ℝ≥0) {α r₀ : ℝ}
    (_hα : 0 < α) (W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      fhmaCondSuccessProb d N α r₀ 0 W N₀ x₀ ω = ENNReal.ofReal 1 := by
  filter_upwards [erasePt_tprodPts_ofReal_eq_one lam x₀ (g := fhmaInterfererFactor N α r₀ 0)
    (fun x hx ↦ by
      have hxp : ‖x‖ ^ α ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) α).ne'
      simp [fhmaInterfererFactor_def, hxp])] with ω hprod
  simp [fhmaCondSuccessProb_def, hprod]

private lemma fhma_palm_inv_moments {d N : ℕ} [NeZero d] (hN : 2 ≤ N) (lam : ℝ≥0)
    {α r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let Q := fhmaCondSuccessProb d N α r₀ θ W N₀ x₀
    let δ := pathLossRatio d α
    let A := interferenceConst d lam α r₀ θ
    let B := noiseConst α r₀ θ W N₀
    (∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀, Q ω ≠ 0) ∧
      Integrable (fun ω ↦ ((Q ω)⁻¹).toReal) (palmPoissonConfigMeasure d lam x₀) ∧
      Integrable (fun ω ↦ ((Q ω)⁻¹ ^ 2).toReal) (palmPoissonConfigMeasure d lam x₀) ∧
      ∫ ω, ((Q ω)⁻¹).toReal ∂palmPoissonConfigMeasure d lam x₀ =
        fhmaMeanDelay N δ A B / (N : ℝ) ∧
      ∫ ω, ((Q ω)⁻¹ ^ 2).toReal ∂palmPoissonConfigMeasure d lam x₀ =
        Real.exp ((2 * (N : ℝ) - 1 - δ) * A /
          ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ)) + 2 * B / (N : ℝ)) := by
  intro Q δ A B
  have : NeZero N := ⟨by omega⟩
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hδ0 : 0 < δ := pathLossRatio_pos d hα
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases eq_or_lt_of_le hθ with rfl | hθpos
  · obtain ⟨hne, hint1, hint2, hval1, hval2⟩ := integral_const_inv_palm lam x₀ zero_lt_one
      (fhmaCondSuccessProb_zero_theta_ae (N := N) lam hα (r₀ := r₀) W N₀ x₀)
    refine ⟨hne, hint1, hint2, ?_, ?_⟩
    · rw [hval1, fhmaMeanDelay_def]; dsimp only [A, B]
      rw [interferenceConst_def, noiseConst_def, Real.zero_rpow hδ0.ne']; simp [hN0]
    · rw [hval2]; dsimp only [A, B]
      rw [interferenceConst_def, noiseConst_def, Real.zero_rpow hδ0.ne']; simp
  · obtain ⟨hint_u1, hval_u1⟩ := fhma_first_exponent_integral hN lam hdα hr₀ hθpos
    obtain ⟨hint_u2, hval_u2⟩ := fhma_second_exponent_integral hN lam hdα hr₀ hθpos
    let c : ℝ := Real.exp (-(θ * r₀ ^ α * W * N₀ / (N : ℝ)))
    obtain ⟨hne, hint_Q1, hval_Q1⟩ := integrable_and_integral_inv_tprodPts_palm lam x₀
      (measurable_fhmaInterfererFactor N hα r₀ θ) (fhmaInterfererFactor_pos hN hr₀ hθpos)
      (fun x ↦ (fhmaInterfererFactor_mem_Icc N hr₀ hθpos.le x).2) hint_u1 (Real.exp_pos _)
    obtain ⟨hint_Q2, hval_Q2⟩ := integrable_and_integral_inv_sq_tprodPts_palm lam x₀
      (measurable_fhmaInterfererFactor N hα r₀ θ) (fhmaInterfererFactor_pos hN hr₀ hθpos)
      (fun x ↦ (fhmaInterfererFactor_mem_Icc N hr₀ hθpos.le x).2) hint_u2 (Real.exp_pos _)
    refine ⟨hne, hint_Q1, hint_Q2, ?_, ?_⟩
    · simp_rw [Q, fhmaCondSuccessProb_def]
      rw [hval_Q1, fhmaMeanDelay_def]; dsimp only [c, B]; rw [noiseConst_def, ← Real.exp_neg,
        neg_neg, ← Real.exp_add, hval_u1, add_comm, mul_div_cancel_left₀ _ hN0]
    · simp_rw [Q, fhmaCondSuccessProb_def]
      rw [hval_Q2]; dsimp only [c, B]; rw [noiseConst_def, ← Real.exp_neg, neg_neg,
        ← Real.exp_nat_mul, ← Real.exp_add, hval_u2, add_comm, Nat.cast_ofNat]
      congr 1; ring

/-- **Theorem 1** (Eq. 5, `paper.tex:266–333`):
For `N ≥ 2` sub-bands and `d < α`, the two-stage Palm packet local delay in FHMA is integrable with
exact mean `D(N) = N * exp(A / ((N - 1)^{1 - δ} N^δ) + B / N)`. -/
public theorem fhma_mean_local_delay {d N : ℕ} [NeZero d] (hN : 2 ≤ N) (lam : ℝ≥0)
    {α r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ)
    (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (Nat.cast : ℕ → ℝ) (fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀) ∧
      ∫ n : ℕ, (n : ℝ) ∂fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀ =
        fhmaMeanDelay N (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
          (noiseConst α r₀ θ W N₀) := by
  have : NeZero N := ⟨by omega⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hne, hint1, _, hval1, _⟩ := fhma_palm_inv_moments hN lam hdα hr₀ hθ x₀
  obtain ⟨hint_m, hval_m⟩ := integral_fhmaLocalDelayMeasure_eq lam
    ((Nat.cast_nonneg d).trans_lt hdα) hr₀ hθ hW hN₀ x₀ hne hint1
  exact ⟨hint_m, hval_m.trans (by rw [hval1, mul_div_cancel₀ _ hN0])⟩

private lemma lintegral_inv_fhmaInterfererFactor_one_eq_top {d : ℕ} [NeZero d]
    {α r₀ θ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ((ENNReal.ofReal (fhmaInterfererFactor 1 α r₀ θ x))⁻¹ - 1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) = ∞ := by
  have := nontrivial_euclideanSpace_of_neZero d
  have hK : 0 < θ * r₀ ^ α := mul_pos hθ (Real.rpow_pos_of_pos hr₀ α)
  have hle : ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((θ * r₀ ^ α) * ‖x‖ ^ (-α)) ≤
        (ENNReal.ofReal (fhmaInterfererFactor 1 α r₀ θ x))⁻¹ - 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have h0 : fhmaInterfererFactor (d := d) 1 α r₀ θ 0 = 0 := by
        simp [fhmaInterfererFactor_def, Real.zero_rpow hα.ne']
      simp [h0, Real.zero_rpow (neg_ne_zero.mpr hα.ne')]
    · have hxp : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) α
      have hpos : 0 < fhmaInterfererFactor 1 α r₀ θ x := by
        rw [fhmaInterfererFactor_def, Nat.cast_one, sub_self, zero_div, zero_mul, add_zero]
        exact div_pos hxp (add_pos hxp hK)
      have heq : (fhmaInterfererFactor 1 α r₀ θ x)⁻¹ - 1 = (θ * r₀ ^ α) * ‖x‖ ^ (-α) := by
        rw [fhmaInterfererFactor_def, Nat.cast_one, sub_self, zero_div, zero_mul, add_zero,
          inv_div, Real.rpow_neg (norm_nonneg x)]
        field_simp [hxp.ne']; ring
      rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ zero_le_one, heq]
  exact top_unique ((lintegral_inv_norm_rpow_eq_top d α hK) ▸ lintegral_mono hle)

/-- Divergence of the reciprocal single-slot success probability in FHMA when `N = 1`
(Eq. 5 footnote, lines 270–276 and 327–330). -/
public theorem lintegral_inv_fhmaCondSuccessProb_one_eq_top {d : ℕ} [NeZero d]
    {lam : ℝ≥0} (hlam : 0 < lam) {α r₀ θ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀)
    (hθ : 0 < θ) (W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, (fhmaCondSuccessProb d 1 α r₀ θ W N₀ x₀ ω)⁻¹
      ∂palmPoissonConfigMeasure d lam x₀ = ∞ := by
  have := nontrivial_euclideanSpace_of_neZero d
  let u : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (fhmaInterfererFactor 1 α r₀ θ x)
  have hu_meas : Measurable u := (measurable_fhmaInterfererFactor 1 hα r₀ θ).ennreal_ofReal
  have hu_le : ∀ x, u x ≤ 1 := fun x ↦
    ENNReal.ofReal_le_one.mpr (fhmaInterfererFactor_mem_Icc 1 hr₀ hθ.le x).2
  have hpoi : ∫⁻ η, (η.tprodPts u)⁻¹
      ∂poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d))) = ∞ :=
    lintegral_inv_tprodPts_poissonConfigMeasure_eq_top_of_le_one
      (volume : Measure (EuclideanSpace ℝ (Fin d))) hlam hu_meas hu_le
      (lintegral_inv_fhmaInterfererFactor_one_eq_top hα hr₀ hθ)
  have hmap : ∫⁻ ω, ((ω.erasePt x₀).tprodPts u)⁻¹ ∂palmPoissonConfigMeasure d lam x₀ =
      ∫⁻ η, (η.tprodPts u)⁻¹
        ∂Measure.map (PointConfig.erasePt x₀) (palmPoissonConfigMeasure d lam x₀) :=
    (lintegral_map (measurable_tprodPts_of_le_one hu_meas hu_le).inv
      (measurable_erasePt_const x₀)).symm
  have herase : ∫⁻ ω, ((ω.erasePt x₀).tprodPts u)⁻¹ ∂palmPoissonConfigMeasure d lam x₀ = ∞ := by
    rw [hmap, map_erasePt_palmPoissonConfigMeasure, hpoi]
  let c : ℝ := Real.exp (-(θ * r₀ ^ α * W * N₀ / (1 : ℕ)))
  have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hc_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm_erase : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ((ω.erasePt x₀).tprodPts u)⁻¹ :=
    (measurable_tprodPts_of_le_one hu_meas hu_le).inv.comp (measurable_erasePt_const x₀)
  have heq : (fun ω ↦ (fhmaCondSuccessProb d 1 α r₀ θ W N₀ x₀ ω)⁻¹) =
      fun ω ↦ (ENNReal.ofReal c)⁻¹ * ((ω.erasePt x₀).tprodPts u)⁻¹ := funext fun ω ↦ by
    rw [fhmaCondSuccessProb_def, ENNReal.mul_inv (Or.inl hc_ne0) (Or.inl hc_top),
      PointConfig.tprodPts_apply]
  rw [heq, lintegral_const_mul _ hm_erase, herase, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hc_top)]

private lemma ae_fhmaCondSuccessProb_one_ne_zero {d : ℕ} [NeZero d] (lam : ℝ≥0)
    {α r₀ θ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) (W N₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      fhmaCondSuccessProb d 1 α r₀ θ W N₀ x₀ ω ≠ 0 := by
  classical
  have := nontrivial_euclideanSpace_of_neZero d
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hK : 0 < θ * r₀ ^ α := mul_pos hθ (Real.rpow_pos_of_pos hr₀ α)
  let v : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ if ‖x‖ < 1 then 1 else fhmaInterfererFactor 1 α r₀ θ x
  have hv_meas : Measurable v :=
    Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet
      measurable_const (measurable_fhmaInterfererFactor 1 hα r₀ θ)
  have hv_pos : ∀ x, 0 < v x := fun x ↦ by
    dsimp only [v]; split_ifs with hx
    · exact zero_lt_one
    · have hxp : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos (zero_lt_one.trans_le (not_lt.mp hx)) α
      rw [fhmaInterfererFactor_def, Nat.cast_one, sub_self, zero_div, zero_mul, add_zero]
      exact div_pos hxp (add_pos hxp hK)
  have hv_le : ∀ x, v x ≤ 1 := fun x ↦ by
    dsimp only [v]; split_ifs
    · exact le_rfl
    · exact (fhmaInterfererFactor_mem_Icc 1 hr₀ hθ.le x).2
  have hv_int : Integrable (fun x ↦ (v x)⁻¹ - 1)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    obtain ⟨hint1, _⟩ := integral_inv_norm_rpow_add d hdα one_pos
    refine (hint1.const_mul (2 * (θ * r₀ ^ α))).mono'
      (hv_meas.inv.sub measurable_const).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ (hv_pos x)).mpr (hv_le x)))]
    dsimp only [v]; split_ifs with hx
    · simp only [inv_one, sub_self]
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (by positivity))
    · have hx1 : 1 ≤ ‖x‖ := not_lt.mp hx
      have hxp : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx1) α
      have hxp1 : 1 ≤ ‖x‖ ^ α := Real.one_le_rpow hx1 hα.le
      rw [fhmaInterfererFactor_def, Nat.cast_one, sub_self, zero_div, zero_mul, add_zero, inv_div,
        show (‖x‖ ^ α + θ * r₀ ^ α) / ‖x‖ ^ α - 1 = (θ * r₀ ^ α) * (‖x‖ ^ α)⁻¹ by
          field_simp [hxp.ne']; ring, one_mul]
      have hinv_le : (‖x‖ ^ α)⁻¹ ≤ 2 * (‖x‖ ^ α + 1)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have h1 : (‖x‖ ^ α)⁻¹ * (‖x‖ ^ α + 1) = 1 + (‖x‖ ^ α)⁻¹ := by field_simp [hxp.ne']
        have h2 : (‖x‖ ^ α)⁻¹ ≤ 1 := (inv_le_one₀ hxp).mpr hxp1
        linarith
      have := mul_le_mul_of_nonneg_left hinv_le hK.le; linarith
  filter_upwards [ae_zero_notMem_erasePt_palmPoissonConfigMeasure d lam x₀,
    ae_erasePt_tprodPts_ofReal_ne_zero lam x₀ hv_meas hv_pos hv_le hv_int] with ω h0 hout
  rw [fhmaCondSuccessProb_def]
  refine mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ?_
  let u_in : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ if ‖x‖ < 1 then ENNReal.ofReal (fhmaInterfererFactor 1 α r₀ θ x) else 1
  have hu_in_le : ∀ x, u_in x ≤ 1 := fun x ↦ by
    dsimp only [u_in]; split_ifs
    · exact ENNReal.ofReal_le_one.mpr (fhmaInterfererFactor_mem_Icc 1 hr₀ hθ.le x).2
    · exact le_rfl
  have hcongr : (PointConfig.erasePt x₀ ω).tprodPts
      (fun x ↦ ENNReal.ofReal (fhmaInterfererFactor 1 α r₀ θ x)) =
      (PointConfig.erasePt x₀ ω).tprodPts (fun x ↦ u_in x * ENNReal.ofReal (v x)) :=
    PointConfig.tprodPts_congr fun x _ ↦ by dsimp only [u_in, v]; split_ifs <;> simp
  rw [← PointConfig.tprodPts_apply (u := fun x ↦ ENNReal.ofReal (fhmaInterfererFactor 1 α r₀ θ x))
      (ω := PointConfig.erasePt x₀ ω), hcongr,
    (ω.erasePt x₀).tprodPts_mul_of_le_one hu_in_le
      (fun x ↦ ENNReal.ofReal_le_one.mpr (hv_le x))]
  refine mul_ne_zero ?_ hout
  rw [PointConfig.tprodPts_apply]
  have hfin : ((ω.erasePt x₀).pts ∩ Metric.ball 0 1).Finite :=
    (ω.erasePt x₀).finite_inter Metric.isBounded_ball
  rw [tprod_eq_prod (s := hfin.toFinset.subtype fun x ↦ x ∈ (ω.erasePt x₀).pts)]
  · refine Finset.prod_ne_zero_iff.mpr fun x _ ↦ ?_
    dsimp only [u_in]; split_ifs with hx
    · refine (ENNReal.ofReal_pos.mpr ?_).ne'
      have hxp : 0 < ‖x.1‖ ^ α := Real.rpow_pos_of_pos
        (norm_pos_iff.mpr (fun h ↦ h0 (h ▸ x.2))) α
      rw [fhmaInterfererFactor_def, Nat.cast_one, sub_self, zero_div, zero_mul, add_zero]
      exact div_pos hxp (add_pos hxp hK)
    · exact one_ne_zero
  · intro x hxF
    have hball : ¬‖x.1‖ < 1 := fun hlt ↦ hxF (Finset.mem_subtype.mpr
      (hfin.mem_toFinset.mpr ⟨x.2, by simpa [Metric.mem_ball] using hlt⟩))
    simp [u_in, hball]

private lemma lintegral_dtsSumKernel_fhma_one_eq_top {d N : ℕ} [NeZero d] (hN : 1 ≤ N)
    {lam : ℝ≥0} (hlam : 0 < lam) {α r₀ θ : ℝ} (hdα : (d : ℝ) < α)
    (hr₀ : 0 < r₀) (hθ : 0 < θ) {W N₀ : ℝ} (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞)
      ∂(dtsSumKernel N ∘ₘ ((palmPoissonConfigMeasure d lam x₀).map
        (fun ω ↦ clampUnitInterval (fhmaCondSuccessProb d 1 α r₀ θ W N₀ x₀ ω)))) = ∞ := by
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have h1 := lintegral_inv_fhmaCondSuccessProb_one_eq_top hlam hα hr₀ hθ W N₀ x₀
  let Q := fhmaCondSuccessProb d 1 α r₀ θ W N₀ x₀
  let φ : PointConfig (EuclideanSpace ℝ (Fin d)) → unitInterval := fun ω ↦ clampUnitInterval (Q ω)
  have hQ_le : ∀ ω, Q ω ≤ 1 := fhmaCondSuccessProb_le_one 1 hr₀ hθ.le hW hN₀ x₀
  have hφ : Measurable φ := (measurable_id.ennreal_toReal.min measurable_const).subtype_mk.comp
    (measurable_fhmaCondSuccessProb 1 hα hr₀ hθ.le W N₀ x₀)
  have hm_ker : Measurable fun q : unitInterval ↦ ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂dtsSumKernel N q :=
    Measurable.lintegral_kernel_prod_right'
      ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ≥0∞)).comp measurable_snd)
  rw [Measure.lintegral_bind (dtsSumKernel N).aemeasurable Measurable.of_discrete.aemeasurable,
    lintegral_map hm_ker hφ]
  have hae : (fun ω ↦ ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂dtsSumKernel N (φ ω)) =ᵐ[
      palmPoissonConfigMeasure d lam x₀] fun ω ↦ (N : ℝ≥0∞) * (Q ω)⁻¹ := by
    filter_upwards [ae_fhmaCondSuccessProb_one_ne_zero lam hdα hr₀ hθ W N₀ x₀] with ω hω0
    have hle1 : (Q ω).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hQ_le ω)
    have htop : Q ω ≠ ⊤ := ((hQ_le ω).trans_lt (by simp)).ne
    have hφval : (φ ω : ℝ) = (Q ω).toReal := min_eq_left hle1
    have hq0 : φ ω ≠ 0 := fun h ↦ hω0 ((ENNReal.toReal_eq_zero_iff (Q ω)).mp
      (hφval ▸ congrArg Subtype.val h) |>.resolve_right htop)
    have hlin := ofReal_integral_eq_lintegral_ofReal (integrable_cast_dtsSumMeasure N (φ ω))
      (Filter.Eventually.of_forall fun n : ℕ ↦ Nat.cast_nonneg n)
    simp only [ENNReal.ofReal_natCast] at hlin
    change ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂dtsSumMeasure N (φ ω) = (N : ℝ≥0∞) * (Q ω)⁻¹
    rw [← hlin, integral_dtsSumMeasure N hq0, div_eq_mul_inv,
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast, hφval,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hω0 htop), ENNReal.ofReal_toReal htop]
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N), h1]
  exact ENNReal.mul_top (Nat.cast_ne_zero.mpr (by omega))

/-- **Theorem 1 (`N = 1` divergence)** (Eq. 5 footnote, `paper.tex:270–276,327–330`):
With `N = 1` sub-band (no frequency hopping) and `0 < lam, r₀, θ`, `d < α`, both the reciprocal
conditional success probability and the packet local delay have infinite expectation `D(1) = ∞`. -/
public theorem fhma_mean_local_delay_one_eq_top {d : ℕ} [NeZero d]
    {lam : ℝ≥0} (hlam : 0 < lam) {α r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α)
    (hr₀ : 0 < r₀) (hθ : 0 < θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, (fhmaCondSuccessProb d 1 α r₀ θ W N₀ x₀ ω)⁻¹
        ∂palmPoissonConfigMeasure d lam x₀ = ∞ ∧
      ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂fhmaLocalDelayMeasure d 1 lam α r₀ θ W N₀ x₀ = ∞ :=
  ⟨lintegral_inv_fhmaCondSuccessProb_one_eq_top hlam ((Nat.cast_nonneg d).trans_lt hdα) hr₀ hθ
      W N₀ x₀,
    lintegral_dtsSumKernel_fhma_one_eq_top le_rfl hlam hdα hr₀ hθ hW hN₀ x₀⟩

/-- **Static FHMA remark** (lines 366–371): When sub-band allocation is static across time slots,
each link remains on a single fixed sub-band (`N = 1`) with thinned interferer intensity
`lam / N`, so the mean local delay remains infinite for every `N ≥ 1`. -/
public theorem static_fhma_mean_local_delay_eq_top {d N : ℕ} [NeZero d] (hN : 1 ≤ N)
    {lam : ℝ≥0} (hlam : 0 < lam) {α r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α)
    (hr₀ : 0 < r₀) (hθ : 0 < θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞)
      ∂fhmaLocalDelayMeasure d 1 (lam / ⟨(N : ℝ), Nat.cast_nonneg N⟩) α r₀ θ W N₀ x₀ = ∞ :=
  (fhma_mean_local_delay_one_eq_top
    (div_pos hlam (Subtype.mk_lt_mk.mpr (Nat.cast_pos.mpr hN))) hdα hr₀ hθ hW hN₀ x₀).2

/-- **Static FHMA remark (`N`-slot packet delay)** (lines 366–371): with a fixed sub-band of
bandwidth `W / N` across all `N` slots, the `N`-slot packet delay still has infinite mean. -/
public theorem static_fhma_packet_mean_local_delay_eq_top {d N : ℕ} [NeZero d] (hN : 1 ≤ N)
    {lam : ℝ≥0} (hlam : 0 < lam) {α r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α)
    (hr₀ : 0 < r₀) (hθ : 0 < θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞)
      ∂(dtsSumKernel N ∘ₘ
        ((palmPoissonConfigMeasure d (lam / ⟨(N : ℝ), Nat.cast_nonneg N⟩) x₀).map
          (fun ω ↦ clampUnitInterval
            (fhmaCondSuccessProb d 1 α r₀ θ (W / (N : ℝ)) N₀ x₀ ω)))) = ∞ :=
  lintegral_dtsSumKernel_fhma_one_eq_top hN
    (div_pos hlam (Subtype.mk_lt_mk.mpr (Nat.cast_pos.mpr hN)))
    hdα hr₀ hθ (div_nonneg hW (Nat.cast_nonneg N)) hN₀ x₀

/-! ### 3. FHMA Local Delay Variance — Theorem 2 (Eq. 11, L398–463) -/

private lemma variance_natCast_of_moments (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hint_sq : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μ) :
    ProbabilityTheory.variance (Nat.cast : ℕ → ℝ) μ =
      ∫ n : ℕ, (n : ℝ) ^ 2 ∂μ - (∫ n : ℕ, (n : ℝ) ∂μ) ^ 2 := by
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 μ :=
    (memLp_two_iff_integrable_sq
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable).mpr hint_sq
  rw [variance_eq_sub hmem]; simp only [Pi.pow_apply]

/-- **Theorem 2** (Eq. 11, `paper.tex:398–463`): For `N ≥ 2` sub-bands and `d < α`, the
two-stage Palm packet local delay in FHMA has finite second moment and exact variance
`V(N) = N(N + 1) exp((2N - 1 - δ) A / (N^δ (N - 1)^{2 - δ}) + 2B / N) - D(N) - D(N)^2`. -/
public theorem fhma_local_delay_variance {d N : ℕ} [NeZero d] (hN : 2 ≤ N) (lam : ℝ≥0)
    {α r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ)
    (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀) ∧
      ProbabilityTheory.variance (Nat.cast : ℕ → ℝ)
          (fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀) =
        fhmaDelayVariance N (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
          (noiseConst α r₀ θ W N₀) := by
  have : NeZero N := ⟨by omega⟩
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hne, hint1, hint2, hval_q1, hval_q2⟩ := fhma_palm_inv_moments hN lam hdα hr₀ hθ x₀
  obtain ⟨_, hval1⟩ := integral_fhmaLocalDelayMeasure_eq lam hα hr₀ hθ hW hN₀ x₀ hne hint1
  obtain ⟨hint_sq, hval2⟩ :=
    integral_sq_fhmaLocalDelayMeasure_eq lam hα hr₀ hθ hW hN₀ x₀ hne hint2
  refine ⟨hint_sq, ?_⟩
  rw [variance_natCast_of_moments _ hint_sq, hval2, hval1, hval_q1, hval_q2,
    fhmaDelayVariance_def, mul_div_cancel₀ _ hN0]

/-! ### 4. ALOHA Mean and Variance — Theorems 3 and 4 (Eqs. 14 & 17, L474–555) -/

private lemma alohaInterfererFactor_inv_sub_one {d : ℕ} {α r₀ θ p : ℝ}
    (hr₀ : 0 < r₀) (hθ : 0 < θ) (hp1 : p < 1) (x : EuclideanSpace ℝ (Fin d)) :
    let c : ℝ := 1 / ((1 - p) * θ * r₀ ^ α)
    (alohaInterfererFactor α r₀ θ p x)⁻¹ - 1 =
      (p / (1 - p)) * (c * ‖x‖ ^ α + 1)⁻¹ := by
  intro c
  have h1p : 0 < 1 - p := by linarith
  have hrp : 0 < r₀ ^ α := Real.rpow_pos_of_pos hr₀ α
  have hK : 0 < θ * r₀ ^ α := mul_pos hθ hrp
  have hx : 0 ≤ ‖x‖ ^ α := Real.rpow_nonneg (norm_nonneg x) α
  have hd1 : ‖x‖ ^ α + θ * r₀ ^ α ≠ 0 := (add_pos_of_nonneg_of_pos hx hK).ne'
  have hd2 : ‖x‖ ^ α + (1 - p) * (θ * r₀ ^ α) ≠ 0 :=
    (add_pos_of_nonneg_of_pos hx (mul_pos h1p hK)).ne'
  have hd3 : c * ‖x‖ ^ α + 1 ≠ 0 := by
    have hc0 : 0 < c := one_div_pos.mpr (mul_pos (mul_pos h1p hθ) hrp)
    positivity
  rw [alohaInterfererFactor_def, inv_div]; dsimp only [c] at hd3 ⊢
  field_simp [hd1, hd2, hd3, h1p.ne', hK.ne']; ring

private lemma aloha_c_rpow_neg_delta {d : ℕ} {α r₀ θ p : ℝ}
    (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) (hp1 : p < 1) :
    let c : ℝ := 1 / ((1 - p) * θ * r₀ ^ α)
    c ^ (-pathLossRatio d α) =
      (1 - p) ^ pathLossRatio d α * θ ^ pathLossRatio d α * r₀ ^ d := by
  intro c
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have h1p : 0 < 1 - p := by linarith
  have hrp : 0 < r₀ ^ α := Real.rpow_pos_of_pos hr₀ α
  have hc0 : 0 < c := one_div_pos.mpr (mul_pos (mul_pos h1p hθ) hrp)
  have hcinv : c⁻¹ = (1 - p) * θ * r₀ ^ α := by dsimp only [c]; rw [one_div, inv_inv]
  have hr₀_pow : (r₀ ^ α) ^ pathLossRatio d α = (r₀ : ℝ) ^ d := by
    rw [← Real.rpow_mul hr₀.le, pathLossRatio_def, mul_div_cancel₀ _ hα.ne', Real.rpow_natCast]
  rw [Real.rpow_neg hc0.le, ← Real.inv_rpow hc0.le, hcinv,
    Real.mul_rpow (mul_nonneg h1p.le hθ.le) hrp.le,
    Real.mul_rpow h1p.le hθ.le, hr₀_pow]

private lemma aloha_first_exponent_integral {d : ℕ} [NeZero d] (lam : ℝ≥0)
    {α r₀ θ p : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) (hp1 : p < 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (alohaInterfererFactor α r₀ θ p x)⁻¹ - 1)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      (lam : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d),
          ((alohaInterfererFactor α r₀ θ p x)⁻¹ - 1) ∂volume =
        p * interferenceConst d lam α r₀ θ / (1 - p) ^ (1 - pathLossRatio d α) := by
  have h1p : 0 < 1 - p := by linarith
  let c : ℝ := 1 / ((1 - p) * θ * r₀ ^ α)
  have hc0 : 0 < c := one_div_pos.mpr (mul_pos (mul_pos h1p hθ) (Real.rpow_pos_of_pos hr₀ α))
  obtain ⟨_, hval_c⟩ := integral_inv_norm_rpow_add d hdα hc0
  obtain ⟨hint, hint_eq⟩ := integrable_sub_one_of_inv_sub_one_eq hdα hc0
    (alohaInterfererFactor_inv_sub_one (α := α) hr₀ hθ hp1)
  refine ⟨hint, ?_⟩
  rw [hint_eq, hval_c, aloha_c_rpow_neg_delta hdα hr₀ hθ hp1,
    interferenceConst_def, Real.rpow_sub h1p, Real.rpow_one]
  have h1p_pow : (1 - p) ^ pathLossRatio d α ≠ 0 := (Real.rpow_pos_of_pos h1p _).ne'
  field_simp [h1p.ne', h1p_pow]

private lemma aloha_second_exponent_integral {d : ℕ} [NeZero d] (lam : ℝ≥0)
    {α r₀ θ p : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) (hp1 : p < 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (alohaInterfererFactor α r₀ θ p x)⁻¹ ^ 2 - 1)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      (lam : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d),
          ((alohaInterfererFactor α r₀ θ p x)⁻¹ ^ 2 - 1) ∂volume =
        (2 - p - pathLossRatio d α * p) * p * interferenceConst d lam α r₀ θ /
          (1 - p) ^ (2 - pathLossRatio d α) := by
  have h1p : 0 < 1 - p := by linarith
  let c : ℝ := 1 / ((1 - p) * θ * r₀ ^ α)
  have hc0 : 0 < c := one_div_pos.mpr (mul_pos (mul_pos h1p hθ) (Real.rpow_pos_of_pos hr₀ α))
  obtain ⟨_, hval1⟩ := integral_inv_norm_rpow_add d hdα hc0
  obtain ⟨_, hval2⟩ := integral_inv_sq_norm_rpow_add d hdα hc0
  obtain ⟨hint, hint_eq⟩ := integrable_sq_sub_one_of_inv_sub_one_eq hdα hc0
    (alohaInterfererFactor_inv_sub_one (α := α) hr₀ hθ hp1)
  refine ⟨hint, ?_⟩
  rw [hint_eq, hval2, hval1, aloha_c_rpow_neg_delta hdα hr₀ hθ hp1,
    interferenceConst_def, Real.rpow_sub h1p, Real.rpow_two]
  have h1p_pow : (1 - p) ^ pathLossRatio d α ≠ 0 := (Real.rpow_pos_of_pos h1p _).ne'
  field_simp [h1p.ne', h1p_pow]; ring

private lemma alohaCondSuccessProb_zero_theta_ae {d : ℕ} [NeZero d] (lam : ℝ≥0) {α r₀ : ℝ}
    (_hα : 0 < α) (W N₀ p : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      alohaCondSuccessProb d α r₀ 0 W N₀ p x₀ ω = ENNReal.ofReal p := by
  filter_upwards [erasePt_tprodPts_ofReal_eq_one lam x₀ (g := alohaInterfererFactor α r₀ 0 p)
    (fun x hx ↦ by
      have hxp : ‖x‖ ^ α ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) α).ne'
      simp [alohaInterfererFactor_def, hxp])] with ω hprod
  simp [alohaCondSuccessProb_def, hprod]

private lemma aloha_palm_inv_moments {d : ℕ} [NeZero d] (lam : ℝ≥0)
    {α r₀ θ W N₀ p : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ)
    (hp0 : 0 < p) (hp1 : p < 1) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let Q := alohaCondSuccessProb d α r₀ θ W N₀ p x₀
    let δ := pathLossRatio d α
    let A := interferenceConst d lam α r₀ θ
    let B := noiseConst α r₀ θ W N₀
    (∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀, Q ω ≠ 0) ∧
      Integrable (fun ω ↦ ((Q ω)⁻¹).toReal) (palmPoissonConfigMeasure d lam x₀) ∧
      Integrable (fun ω ↦ ((Q ω)⁻¹ ^ 2).toReal) (palmPoissonConfigMeasure d lam x₀) ∧
      ∫ ω, ((Q ω)⁻¹).toReal ∂palmPoissonConfigMeasure d lam x₀ =
        alohaMeanDelay p δ A B ∧
      ∫ ω, ((Q ω)⁻¹ ^ 2).toReal ∂palmPoissonConfigMeasure d lam x₀ =
        (1 / p ^ 2) * Real.exp ((2 - p - δ * p) * p * A / (1 - p) ^ (2 - δ) + 2 * B) := by
  intro Q δ A B
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hδ0 : 0 < δ := pathLossRatio_pos d hα
  rcases eq_or_lt_of_le hθ with rfl | hθpos
  · obtain ⟨hne, hint1, hint2, hval1, hval2⟩ := integral_const_inv_palm lam x₀ hp0
      (alohaCondSuccessProb_zero_theta_ae lam hα (r₀ := r₀) W N₀ p x₀)
    refine ⟨hne, hint1, hint2, ?_, ?_⟩
    · rw [hval1, alohaMeanDelay_def]; dsimp only [A, B]
      rw [interferenceConst_def, noiseConst_def, Real.zero_rpow hδ0.ne']; simp
    · rw [hval2]; dsimp only [A, B]
      rw [interferenceConst_def, noiseConst_def, Real.zero_rpow hδ0.ne']; simp [inv_pow]
  · obtain ⟨hint_u1, hval_u1⟩ := aloha_first_exponent_integral lam hdα hr₀ hθpos hp1
    obtain ⟨hint_u2, hval_u2⟩ := aloha_second_exponent_integral lam hdα hr₀ hθpos hp1
    obtain ⟨hne, hint_Q1, hval_Q1⟩ := integrable_and_integral_inv_tprodPts_palm lam x₀
      (measurable_alohaInterfererFactor hα r₀ θ p) (alohaInterfererFactor_pos hr₀ hθpos hp1)
      (fun x ↦ (alohaInterfererFactor_mem_Icc hr₀ hθpos.le hp0.le hp1.le x).2)
      hint_u1 (mul_pos hp0 (Real.exp_pos _))
    obtain ⟨hint_Q2, hval_Q2⟩ := integrable_and_integral_inv_sq_tprodPts_palm lam x₀
      (measurable_alohaInterfererFactor hα r₀ θ p) (alohaInterfererFactor_pos hr₀ hθpos hp1)
      (fun x ↦ (alohaInterfererFactor_mem_Icc hr₀ hθpos.le hp0.le hp1.le x).2)
      hint_u2 (mul_pos hp0 (Real.exp_pos _))
    refine ⟨hne, hint_Q1, hint_Q2, ?_, ?_⟩
    · simp_rw [Q, alohaCondSuccessProb_def]
      rw [hval_Q1, alohaMeanDelay_def]; dsimp only [B]; rw [noiseConst_def, mul_inv, one_div,
        ← Real.exp_neg, neg_neg, mul_assoc, ← Real.exp_add, hval_u1, add_comm]
    · simp_rw [Q, alohaCondSuccessProb_def]
      rw [hval_Q2]; dsimp only [B]; rw [noiseConst_def, mul_inv, mul_pow, inv_pow, one_div,
        ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, hval_u2,
        add_comm, Nat.cast_ofNat]

/-- **Theorem 3** (Eq. 14, `paper.tex:474–510`): For slotted ALOHA with transmit probability
`0 < p < 1` and `d < α`, the two-stage Palm packet local delay is integrable with exact mean
`D̃(p) = (1 / p) * exp(p A / (1 - p)^{1 - δ} + B)`. -/
public theorem aloha_mean_local_delay {d : ℕ} [NeZero d] (lam : ℝ≥0)
    {α r₀ θ W N₀ p : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ)
    (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) (hp0 : 0 < p) (hp1 : p < 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (Nat.cast : ℕ → ℝ) (alohaLocalDelayMeasure d lam α r₀ θ W N₀ p x₀) ∧
      ∫ n : ℕ, (n : ℝ) ∂alohaLocalDelayMeasure d lam α r₀ θ W N₀ p x₀ =
        alohaMeanDelay p (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
          (noiseConst α r₀ θ W N₀) := by
  obtain ⟨hne, hint1, _, hval1, _⟩ := aloha_palm_inv_moments lam hdα hr₀ hθ hp0 hp1 x₀
  obtain ⟨hint_m, hval_m⟩ := integral_alohaLocalDelayMeasure_eq lam
    ((Nat.cast_nonneg d).trans_lt hdα) hr₀ hθ hW hN₀ hp0.le hp1.le x₀ hne hint1
  exact ⟨hint_m, hval_m.trans hval1⟩

/-- Divergence of slotted ALOHA mean local delay at `p = 1` (Eq. 14 boundary, `paper.tex:521`). -/
public theorem aloha_mean_local_delay_one_eq_top {d : ℕ} [NeZero d]
    {lam : ℝ≥0} (hlam : 0 < lam) {α r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α)
    (hr₀ : 0 < r₀) (hθ : 0 < θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, (alohaCondSuccessProb d α r₀ θ W N₀ 1 x₀ ω)⁻¹
        ∂palmPoissonConfigMeasure d lam x₀ = ∞ ∧
      ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂alohaLocalDelayMeasure d lam α r₀ θ W N₀ 1 x₀ = ∞ := by
  have hfactor : alohaInterfererFactor (d := d) α r₀ θ 1 = fhmaInterfererFactor 1 α r₀ θ := by
    ext x; rw [alohaInterfererFactor_def, fhmaInterfererFactor_def]; simp
  have hprob :
      alohaCondSuccessProb d α r₀ θ W N₀ 1 x₀ = fhmaCondSuccessProb d 1 α r₀ θ W N₀ x₀ := by
    ext ω; rw [alohaCondSuccessProb_def, fhmaCondSuccessProb_def, hfactor]; simp
  have hdts : dtsSumKernel 1 = dtsKernel := by
    ext q s; change dtsSumMeasure 1 q s = dtsMeasure q s
    rw [dtsSumMeasure_def, dtsTupleMeasure_def]
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ dtsMeasure q) 0
    have hsum : (fun Δ : Fin 1 → ℕ ↦ ∑ i : Fin 1, Δ i) = Function.eval 0 := by ext Δ; simp
    rw [hsum, hmp.map_eq]
  have hmeas : alohaLocalDelayMeasure d lam α r₀ θ W N₀ 1 x₀ =
      fhmaLocalDelayMeasure d 1 lam α r₀ θ W N₀ x₀ := by
    rw [alohaLocalDelayMeasure_def, fhmaLocalDelayMeasure_def, hprob, hdts]
  rw [hprob, hmeas]
  exact fhma_mean_local_delay_one_eq_top hlam hdα hr₀ hθ hW hN₀ x₀

/-- **Theorem 4** (Eq. 17, `paper.tex:514–555`): For slotted ALOHA with transmit probability
`0 < p < 1` and `d < α`, the two-stage Palm packet local delay has finite second moment and exact
variance `Ṽ(p) = (2 / p^2) exp((2 - p - δ p) p A / (1 - p)^{2 - δ} + 2 B) - D̃(p) - D̃(p)^2`. -/
public theorem aloha_local_delay_variance {d : ℕ} [NeZero d] (lam : ℝ≥0)
    {α r₀ θ W N₀ p : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ)
    (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) (hp0 : 0 < p) (hp1 : p < 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (alohaLocalDelayMeasure d lam α r₀ θ W N₀ p x₀) ∧
      ProbabilityTheory.variance (Nat.cast : ℕ → ℝ)
          (alohaLocalDelayMeasure d lam α r₀ θ W N₀ p x₀) =
        alohaDelayVariance p (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
          (noiseConst α r₀ θ W N₀) := by
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  obtain ⟨hne, hint1, hint2, hval_q1, hval_q2⟩ := aloha_palm_inv_moments lam hdα hr₀ hθ hp0 hp1 x₀
  obtain ⟨_, hval1⟩ :=
    integral_alohaLocalDelayMeasure_eq lam hα hr₀ hθ hW hN₀ hp0.le hp1.le x₀ hne hint1
  obtain ⟨hint_sq, hval2⟩ :=
    integral_sq_alohaLocalDelayMeasure_eq lam hα hr₀ hθ hW hN₀ hp0.le hp1.le x₀ hne hint2
  refine ⟨hint_sq, ?_⟩
  rw [variance_natCast_of_moments _ hint_sq, hval2, hval1, hval_q1, hval_q2, alohaDelayVariance_def]
  ring

private lemma one_sub_inv_rpow {N : ℕ} (hN : 2 ≤ N) (p : ℝ) :
    (1 - 1 / (N : ℝ)) ^ p = ((N : ℝ) - 1) ^ p / (N : ℝ) ^ p := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  rw [show 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) by field_simp [hN0.ne'],
    Real.div_rpow hN1.le hN0.le]

private lemma aloha_exp1_eq_fhma {N : ℕ} (hN : 2 ≤ N) (δ A : ℝ) :
    (1 / (N : ℝ)) * A / (1 - 1 / (N : ℝ)) ^ (1 - δ) =
      A / (((N : ℝ) - 1) ^ (1 - δ) * (N : ℝ) ^ δ) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  rw [one_sub_inv_rpow hN, Real.rpow_sub hN0, Real.rpow_one]
  have hN1_pow : ((N : ℝ) - 1) ^ (1 - δ) ≠ 0 := (Real.rpow_pos_of_pos hN1 _).ne'
  have hN_pow : (N : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  field_simp [hN0.ne', hN1_pow, hN_pow]

private lemma aloha_exp2_eq_fhma {N : ℕ} (hN : 2 ≤ N) (δ A : ℝ) :
    (2 - 1 / (N : ℝ) - δ * (1 / (N : ℝ))) * (1 / (N : ℝ)) * A /
        (1 - 1 / (N : ℝ)) ^ (2 - δ) =
      (2 * (N : ℝ) - 1 - δ) * A / ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ)) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  rw [one_sub_inv_rpow hN, Real.rpow_sub hN0, Real.rpow_two]
  have hN1_pow : ((N : ℝ) - 1) ^ (2 - δ) ≠ 0 := (Real.rpow_pos_of_pos hN1 _).ne'
  have hN_pow : (N : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  field_simp [hN0.ne', hN1_pow, hN_pow]

/-- In the noiseless regime (`B = 0`), slotted ALOHA with transmit probability `p = 1 / N` has
the exact same mean local delay as `N`-sub-band FHMA (Section III-C-1, lines 560–562). -/
public theorem alohaMeanDelay_one_div_eq_fhmaMeanDelay {N : ℕ} (hN : 2 ≤ N) (δ A : ℝ) :
    alohaMeanDelay (1 / (N : ℝ)) δ A 0 = fhmaMeanDelay N δ A 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [alohaMeanDelay_def, fhmaMeanDelay_def, one_div_one_div, aloha_exp1_eq_fhma hN]
  simp

/-- Exact noiseless variance gap between slotted ALOHA (`p = 1 / N`) and `N`-sub-band FHMA
for `N ≥ 2` (Section III-C-2, lines 564–565). -/
public theorem alohaDelayVariance_one_div_sub_fhmaDelayVariance_noiseless
    {N : ℕ} (hN : 2 ≤ N) (δ A : ℝ) :
    alohaDelayVariance (1 / (N : ℝ)) δ A 0 - fhmaDelayVariance N δ A 0 =
      (N : ℝ) * ((N : ℝ) - 1) *
        Real.exp ((2 * (N : ℝ) - 1 - δ) * A /
          ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [alohaDelayVariance_def, fhmaDelayVariance_def, alohaMeanDelay_one_div_eq_fhmaMeanDelay hN,
    aloha_exp2_eq_fhma hN]
  have hpref : 2 / (1 / (N : ℝ)) ^ 2 = 2 * (N : ℝ) ^ 2 := by field_simp [hN0]
  rw [hpref]
  simp only [mul_zero, zero_div, add_zero]
  ring

/-- Strict variance dominance `V(N) < Ṽ(1 / N)` for all `N ≥ 2`, `0 ≤ δ ≤ 1`, `A ≥ 0`, `B ≥ 0`
(Section III-C-2, line 565). -/
public theorem fhmaDelayVariance_lt_alohaDelayVariance_one_div
    {N : ℕ} (hN : 2 ≤ N) {δ A B : ℝ}
    (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    fhmaDelayVariance N δ A B < alohaDelayVariance (1 / (N : ℝ)) δ A B := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  let E₁ : ℝ := A / (((N : ℝ) - 1) ^ (1 - δ) * (N : ℝ) ^ δ)
  let E₂ : ℝ := (2 * (N : ℝ) - 1 - δ) * A / ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ))
  let b : ℝ := B / (N : ℝ)
  have hp1 : 0 < ((N : ℝ) - 1) ^ (1 - δ) := Real.rpow_pos_of_pos hN1 _
  have hp2 : 0 < ((N : ℝ) - 1) ^ (2 - δ) := Real.rpow_pos_of_pos hN1 _
  have hpN : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hN0 _
  have hE₂_ge : 2 * E₁ ≤ E₂ := by
    have hpow_rel : ((N : ℝ) - 1) ^ (2 - δ) = ((N : ℝ) - 1) * ((N : ℝ) - 1) ^ (1 - δ) := by
      rw [show (2 : ℝ) - δ = 1 + (1 - δ) by ring, Real.rpow_add hN1, Real.rpow_one]
    have hdiff : E₂ - 2 * E₁ = (1 - δ) * A / ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ)) := by
      dsimp only [E₁, E₂]; rw [hpow_rel]; field_simp [hpN.ne', hN1.ne', hp1.ne']; ring
    have h1d : 0 ≤ 1 - δ := by linarith
    linarith [show 0 ≤ (1 - δ) * A / ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ)) by positivity]
  let C₁ : ℝ := Real.exp E₁
  let C₂ : ℝ := Real.exp E₂
  let x : ℝ := Real.exp b
  have hC₁_ge1 : 1 ≤ C₁ := Real.one_le_exp (by dsimp only [E₁]; positivity)
  have hC₂_ge_sq : C₁ ^ 2 ≤ C₂ := by
    dsimp only [C₁, C₂]; rw [← Real.exp_nat_mul, Nat.cast_ofNat]; exact Real.exp_le_exp.mpr hE₂_ge
  have hC₂_ge_C₁ : C₁ ≤ C₂ := by nlinarith
  have hx_ge1 : 1 ≤ x := Real.one_le_exp (div_nonneg hB hN0.le)
  have hxN : Real.exp B = x ^ N := by
    dsimp only [x, b]; rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hN0.ne']
  have hx2 : Real.exp (2 * B / (N : ℝ)) = x ^ 2 := by
    dsimp only [x, b]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hx2N : Real.exp (2 * B) = x ^ (2 * N) := by
    dsimp only [x, b]; rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp [hN0.ne']
  have hD_fhma : fhmaMeanDelay N δ A B = (N : ℝ) * C₁ * x := by
    rw [fhmaMeanDelay_def, Real.exp_add]; dsimp only [E₁, b, C₁, x]; ring
  have hD_aloha : alohaMeanDelay (1 / (N : ℝ)) δ A B = (N : ℝ) * C₁ * x ^ N := by
    rw [alohaMeanDelay_def, one_div_one_div, aloha_exp1_eq_fhma hN, Real.exp_add, hxN]
    dsimp only [E₁, C₁]; ring
  rw [fhmaDelayVariance_def, hD_fhma, Real.exp_add, hx2,
    alohaDelayVariance_def, hD_aloha, aloha_exp2_eq_fhma hN, Real.exp_add, hx2N,
    show 2 / (1 / (N : ℝ)) ^ 2 = 2 * (N : ℝ) ^ 2 by field_simp [hN0.ne']]
  rw [show Real.exp ((2 * (N : ℝ) - 1 - δ) * A / ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ))) = C₂
    from rfl]
  have hx2_le : x ^ 2 ≤ x ^ (2 * N) := pow_le_pow_right₀ hx_ge1 (by omega)
  have hxN_le : x ^ N ≤ x ^ (2 * N) := pow_le_pow_right₀ hx_ge1 (by omega)
  have hxN_ge : x ≤ x ^ N := by simpa using pow_le_pow_right₀ hx_ge1 (show 1 ≤ N by omega)
  have hterm1 : 0 ≤ (N : ℝ) ^ 2 * (C₂ - C₁ ^ 2) * (x ^ (2 * N) - x ^ 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hC₂_ge_sq)) (sub_nonneg.mpr hx2_le)
  have hNx : 2 * x ^ (2 * N) ≤ (N : ℝ) * x ^ (2 * N) :=
    mul_le_mul_of_nonneg_right hN2 (pow_nonneg (by linarith) _)
  have hpoly : 1 ≤ (N : ℝ) * x ^ (2 * N) - x ^ 2 - x ^ N + x := by linarith
  have hterm2 : 0 < (N : ℝ) * C₂ * ((N : ℝ) * x ^ (2 * N) - x ^ 2 - x ^ N + x) :=
    mul_pos (mul_pos hN0 (Real.exp_pos _)) (zero_lt_one.trans_le hpoly)
  have hcross : 0 ≤ (N : ℝ) * (C₂ - C₁) * (x ^ N - x) :=
    mul_nonneg (mul_nonneg hN0.le (sub_nonneg.mpr hC₂_ge_C₁)) (sub_nonneg.mpr hxN_ge)
  have hid : (2 * (N : ℝ) ^ 2 * (C₂ * x ^ (2 * N)) - (N : ℝ) * C₁ * x ^ N -
        ((N : ℝ) * C₁ * x ^ N) ^ 2) -
      ((N : ℝ) * ((N : ℝ) + 1) * (C₂ * x ^ 2) - (N : ℝ) * C₁ * x - ((N : ℝ) * C₁ * x) ^ 2) =
      (N : ℝ) ^ 2 * (C₂ - C₁ ^ 2) * (x ^ (2 * N) - x ^ 2) +
        (N : ℝ) * C₂ * ((N : ℝ) * x ^ (2 * N) - x ^ 2 - x ^ N + x) +
        (N : ℝ) * (C₂ - C₁) * (x ^ N - x) := by
    rw [show ((N : ℝ) * C₁ * x ^ N) ^ 2 = (N : ℝ) ^ 2 * C₁ ^ 2 * x ^ (2 * N) by
      rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm N 2]]
    ring
  linarith

private lemma abs_le_mul_pow_succ_of_hasDerivAt {φ φ' : ℝ → ℝ} {a K : ℝ} {k : ℕ}
    (hK : 0 ≤ K) (h0 : φ 0 = 0)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) a, HasDerivAt φ (φ' t) t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) a, |φ' t| ≤ K * t ^ k) :
    ∀ t ∈ Icc (0 : ℝ) a, |φ t| ≤ K * t ^ (k + 1) := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) a := Icc_subset_Icc_right ht.2
  have hm := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hderiv s (hsub hs)).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact (hbound s (hsub hs)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 k) hK))
    ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
  simp only [h0, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hm
  rwa [pow_succ, ← mul_assoc]

private lemma one_sub_rpow_order1_bound (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) (1 / 2), |(1 - t) ^ p - 1| ≤ C * t := by
  let M : ℝ := max ((1 : ℝ) ^ (p - 1)) ((1 / 2 : ℝ) ^ (p - 1))
  have hM : 0 ≤ M := le_max_of_le_left (by norm_num)
  refine ⟨|p| * M, mul_nonneg (abs_nonneg p) hM, fun t ht ↦ ?_⟩
  simpa using abs_le_mul_pow_succ_of_hasDerivAt (φ := fun t : ℝ ↦ (1 - t) ^ p - 1)
    (φ' := fun t : ℝ ↦ p * (1 - t) ^ (p - 1) * (-1)) (a := 1 / 2) (K := |p| * M) (k := 0)
    (mul_nonneg (abs_nonneg p) hM) (by simp)
    (fun s hs ↦ ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).rpow_const
      (Or.inl (by dsimp only [Pi.sub_apply]; linarith [hs.2]))).sub_const 1).congr_deriv
      (by dsimp only [Pi.sub_apply]; ring))
    (fun s hs ↦ by
      have h1s : 0 < 1 - s := by linarith [hs.2]
      simp only [pow_zero, mul_one, mul_neg, abs_neg, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos h1s _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg p)
      by_cases hp1 : 0 ≤ p - 1
      · exact (Real.rpow_le_rpow h1s.le (by linarith [hs.1]) hp1).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hs.2])
          (le_of_not_ge hp1)).trans (le_max_right _ _)) t ht

private lemma one_sub_rpow_order2_bound (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) (1 / 2), |(1 - t) ^ p - (1 - p * t)| ≤ C * t ^ 2 := by
  obtain ⟨C₁, hC₁, h1⟩ := one_sub_rpow_order1_bound (p - 1)
  refine ⟨|p| * C₁, mul_nonneg (abs_nonneg p) hC₁, fun t ht ↦ ?_⟩
  simpa using abs_le_mul_pow_succ_of_hasDerivAt (φ := fun t : ℝ ↦ (1 - t) ^ p - (1 - p * t))
    (φ' := fun t : ℝ ↦ p * (1 - t) ^ (p - 1) * (-1) - (0 - p * 1))
    (a := 1 / 2) (K := |p| * C₁) (k := 1) (mul_nonneg (abs_nonneg p) hC₁) (by simp)
    (fun s hs ↦ (((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).rpow_const
      (Or.inl (by dsimp only [Pi.sub_apply]; linarith [hs.2]))).sub
      ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).const_mul p)))).congr_deriv
      (by dsimp only [Pi.sub_apply]; ring))
    (fun s hs ↦ by
      rw [show p * (1 - s) ^ (p - 1) * (-1) - (0 - p * 1) = (-p) * ((1 - s) ^ (p - 1) - 1) by ring,
        abs_mul, abs_neg, pow_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1 s hs) (abs_nonneg p)) t ht

private lemma exp_order1_bound {M : ℝ} (hM : 0 ≤ M) :
    ∀ y ∈ Icc (-M) M, |Real.exp y - 1| ≤ Real.exp M * |y| := by
  intro y hy
  by_cases hy0 : 0 ≤ y
  · have h := abs_le_mul_pow_succ_of_hasDerivAt (φ := fun s : ℝ ↦ Real.exp s - 1)
      (φ' := fun s : ℝ ↦ Real.exp s) (a := M) (K := Real.exp M) (k := 0)
      (Real.exp_nonneg M) (by simp) (fun s _ ↦ (Real.hasDerivAt_exp s).sub_const 1)
      (fun s hs ↦ by
        simp only [pow_zero, mul_one, abs_of_pos (Real.exp_pos s)]
        exact Real.exp_le_exp.mpr hs.2) y ⟨hy0, hy.2⟩
    simpa [abs_of_nonneg hy0] using h
  · have h := abs_le_mul_pow_succ_of_hasDerivAt (φ := fun s : ℝ ↦ Real.exp (-s) - 1)
      (φ' := fun s : ℝ ↦ Real.exp (-s) * (-1)) (a := M) (K := Real.exp M) (k := 0)
      (Real.exp_nonneg M) (by simp) (fun s _ ↦ ((hasDerivAt_id s).neg.exp).sub_const 1)
      (fun s hs ↦ by
        simp only [pow_zero, mul_one, mul_neg, abs_neg, abs_of_pos (Real.exp_pos (-s))]
        exact Real.exp_le_exp.mpr (by linarith [hs.1, hM])) (-y) ⟨by linarith, by linarith [hy.1]⟩
    simpa [abs_of_neg (lt_of_not_ge hy0)] using h

private lemma exp_order2_bound {M : ℝ} (hM : 0 ≤ M) :
    ∀ y ∈ Icc (-M) M, |Real.exp y - (1 + y)| ≤ Real.exp M * y ^ 2 := by
  intro y hy
  by_cases hy0 : 0 ≤ y
  · have h := abs_le_mul_pow_succ_of_hasDerivAt (φ := fun s : ℝ ↦ Real.exp s - (1 + s))
      (φ' := fun s : ℝ ↦ Real.exp s - 1) (a := M) (K := Real.exp M) (k := 1)
      (Real.exp_nonneg M) (by simp)
      (fun s _ ↦ ((Real.hasDerivAt_exp s).sub
        ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s))).congr_deriv (by norm_num))
      (fun s hs ↦ by
        rw [pow_one]
        have hb := exp_order1_bound hM s ⟨by linarith [hs.1, hM], hs.2⟩
        rwa [abs_of_nonneg hs.1] at hb) y ⟨hy0, hy.2⟩
    simpa using h
  · have h := abs_le_mul_pow_succ_of_hasDerivAt (φ := fun s : ℝ ↦ Real.exp (-s) - (1 + (-s)))
      (φ' := fun s : ℝ ↦ Real.exp (-s) * (-1) + 1) (a := M) (K := Real.exp M) (k := 1)
      (Real.exp_nonneg M) (by simp)
      (fun s _ ↦ (((hasDerivAt_id s).neg.exp).sub
        ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s).neg)).congr_deriv (by norm_num))
      (fun s hs ↦ by
        rw [show Real.exp (-s) * (-1) + 1 = -(Real.exp (-s) - 1) by ring, abs_neg, pow_one]
        have hb := exp_order1_bound hM (-s) ⟨by linarith [hs.2], by linarith [hs.1, hM]⟩
        rwa [abs_neg, abs_of_nonneg hs.1] at hb) (-y) ⟨by linarith, by linarith [hy.1]⟩
    simpa using h

private lemma exp_order3_bound {M : ℝ} (hM : 0 ≤ M) :
    ∀ y ∈ Icc (0 : ℝ) M, |Real.exp y - (1 + y + y ^ 2 / 2)| ≤ Real.exp M * y ^ 3 :=
  abs_le_mul_pow_succ_of_hasDerivAt (φ := fun s : ℝ ↦ Real.exp s - (1 + s + s ^ 2 / 2))
    (φ' := fun s : ℝ ↦ Real.exp s - (1 + s)) (a := M) (K := Real.exp M) (k := 2)
    (Real.exp_nonneg M) (by simp) (fun s _ ↦ ((Real.hasDerivAt_exp s).sub
      (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add
        ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv (by norm_num))
    (fun s hs ↦ exp_order2_bound hM s ⟨by linarith [hs.1, hM], hs.2⟩)

private lemma exp_comp_taylor_bounds {E c₁ c₂ K U V t : ℝ}
    (hc₁ : 0 ≤ c₁) (hK : 0 ≤ K) (hU : 0 ≤ U) (_hV : 0 ≤ V)
    (ht0 : 0 < t) (ht_le : t ≤ 1 / 2) (hE_nn : 0 ≤ E) (hE_le_K : E ≤ K * t)
    (hE_diff : |E - c₁ * t| ≤ U * t ^ 2)
    (hE_ord2 : |E - (c₁ * t + c₂ * t ^ 2)| ≤ V * t ^ 3) :
    let M : ℝ := K * (1 / 2)
    |Real.exp E - (1 + c₁ * t)| ≤ (U + Real.exp M * K ^ 2) * t ^ 2 ∧
      |Real.exp E - (1 + c₁ * t + (c₁ ^ 2 / 2 + c₂) * t ^ 2)| ≤
        (Real.exp M * K ^ 3 + V + U * (K + c₁) * (1 / 2)) * t ^ 3 := by
  intro M
  have hM : 0 ≤ M := mul_nonneg hK (by norm_num)
  have hE_le_M : E ≤ M := hE_le_K.trans (mul_le_mul_of_nonneg_left ht_le hK)
  have hE_sq : E ^ 2 ≤ K ^ 2 * t ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hE_nn hE_le_K 2
  have hE_cube : E ^ 3 ≤ K ^ 3 * t ^ 3 := by rw [← mul_pow]; exact pow_le_pow_left₀ hE_nn hE_le_K 3
  refine ⟨?_, ?_⟩
  · rw [show Real.exp E - (1 + c₁ * t) = (Real.exp E - (1 + E)) + (E - c₁ * t) by ring]
    have h1 := (exp_order2_bound hM E ⟨by linarith, hE_le_M⟩).trans
      (mul_le_mul_of_nonneg_left hE_sq (Real.exp_nonneg _))
    linarith [(abs_add_le _ _).trans (add_le_add h1 hE_diff)]
  · rw [show Real.exp E - (1 + c₁ * t + (c₁ ^ 2 / 2 + c₂) * t ^ 2) =
      (Real.exp E - (1 + E + E ^ 2 / 2)) + (E - (c₁ * t + c₂ * t ^ 2)) +
        (E ^ 2 - (c₁ * t) ^ 2) / 2 by ring]
    have h1 := (exp_order3_bound hM E ⟨hE_nn, hE_le_M⟩).trans
      (mul_le_mul_of_nonneg_left hE_cube (Real.exp_nonneg _))
    have hsq_diff : |E ^ 2 - (c₁ * t) ^ 2| ≤ U * (K + c₁) * t ^ 3 := by
      rw [show E ^ 2 - (c₁ * t) ^ 2 = (E - c₁ * t) * (E + c₁ * t) by ring,
        abs_mul, abs_of_nonneg (add_nonneg hE_nn (mul_nonneg hc₁ ht0.le))]
      have h := mul_le_mul hE_diff (by linarith : E + c₁ * t ≤ (K + c₁) * t)
        (add_nonneg hE_nn (mul_nonneg hc₁ ht0.le)) (mul_nonneg hU (sq_nonneg t))
      linarith
    have hdiv2 : |(E ^ 2 - (c₁ * t) ^ 2) / 2| ≤ U * (K + c₁) * t ^ 3 / 2 := by
      rw [abs_div, Nat.abs_ofNat]; exact div_le_div_of_nonneg_right hsq_diff zero_le_two
    have htri1 := abs_add_le
      ((Real.exp E - (1 + E + E ^ 2 / 2)) + (E - (c₁ * t + c₂ * t ^ 2)))
      ((E ^ 2 - (c₁ * t) ^ 2) / 2)
    have htri2 := abs_add_le (Real.exp E - (1 + E + E ^ 2 / 2)) (E - (c₁ * t + c₂ * t ^ 2))
    linarith

private lemma fhma_exp1_rewrite {N : ℕ} (hN : 2 ≤ N) (δ A B : ℝ) :
    A / (((N : ℝ) - 1) ^ (1 - δ) * (N : ℝ) ^ δ) + B / (N : ℝ) =
      (A * (1 - (N : ℝ)⁻¹) ^ (δ - 1) + B) * (N : ℝ)⁻¹ := by
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1t : 0 < 1 - (N : ℝ)⁻¹ := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (N : ℝ) / 2),
      show (N : ℝ)⁻¹ ≤ 1 / 2 by exact (inv_le_comm₀ hN0 (by norm_num)).mpr (by linarith)]
  have hp := one_sub_inv_rpow hN (1 - δ); rw [one_div] at hp
  have hpow : ((N : ℝ) - 1) ^ (1 - δ) * (N : ℝ) ^ δ = (N : ℝ) * (1 - (N : ℝ)⁻¹) ^ (1 - δ) := by
    rw [hp, Real.rpow_sub hN0, Real.rpow_one]
    field_simp [hN0.ne', (Real.rpow_pos_of_pos hN0 δ).ne']
  rw [hpow, show (1 : ℝ) - δ = -(δ - 1) by ring, Real.rpow_neg h1t.le]
  field_simp [hN0.ne', (Real.rpow_pos_of_pos h1t (δ - 1)).ne']

private lemma fhma_exp2_rewrite {N : ℕ} (hN : 2 ≤ N) (δ A B : ℝ) :
    (2 * (N : ℝ) - 1 - δ) * A / ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ)) + 2 * B / (N : ℝ) =
      ((2 - (1 + δ) * (N : ℝ)⁻¹) * A * (1 - (N : ℝ)⁻¹) ^ (δ - 2) + 2 * B) * (N : ℝ)⁻¹ := by
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1t : 0 < 1 - (N : ℝ)⁻¹ := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    have : (N : ℝ)⁻¹ ≤ 1 / 2 := (inv_le_comm₀ hN0 (by norm_num)).mpr (by linarith)
    linarith
  have hp := one_sub_inv_rpow hN (2 - δ); rw [one_div] at hp
  have hpow : (N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ) = (N : ℝ) ^ 2 * (1 - (N : ℝ)⁻¹) ^ (2 - δ) := by
    rw [hp, Real.rpow_sub hN0, Real.rpow_two]
    field_simp [hN0.ne', (Real.rpow_pos_of_pos hN0 δ).ne']
  rw [hpow, show (2 : ℝ) - δ = -(δ - 2) by ring, Real.rpow_neg h1t.le]
  field_simp [hN0.ne', (Real.rpow_pos_of_pos h1t (δ - 2)).ne']; ring

private lemma fhma_exp1_taylor_bounds {δ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ S₁ R₁ : ℝ, 0 ≤ S₁ ∧ 0 ≤ R₁ ∧ ∀ {N : ℕ}, 2 ≤ N →
      let t : ℝ := (N : ℝ)⁻¹
      let E₁ : ℝ := A / (((N : ℝ) - 1) ^ (1 - δ) * (N : ℝ) ^ δ) + B / (N : ℝ)
      |Real.exp E₁ - (1 + (A + B) * t)| ≤ S₁ * t ^ 2 ∧
        |Real.exp E₁ - (1 + (A + B) * t + ((A + B) ^ 2 / 2 + (1 - δ) * A) * t ^ 2)| ≤
          R₁ * t ^ 3 := by
  obtain ⟨C₁, hC₁, h1⟩ := one_sub_rpow_order1_bound (δ - 1)
  obtain ⟨C₂, hC₂, h2⟩ := one_sub_rpow_order2_bound (δ - 1)
  let K₁ : ℝ := A * (1 + C₁ * (1 / 2)) + B
  refine ⟨A * C₁ + Real.exp (K₁ * (1 / 2)) * K₁ ^ 2,
    Real.exp (K₁ * (1 / 2)) * K₁ ^ 3 + A * C₂ + A * C₁ * (K₁ + (A + B)) * (1 / 2),
    by positivity, by positivity, fun {N} hN ↦ ?_⟩
  intro t E₁
  have hN0 : 0 < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN; linarith
  have ht0 : 0 < t := inv_pos.mpr hN0
  have ht_le : t ≤ 1 / 2 := (inv_le_comm₀ hN0 (by norm_num)).mpr (by norm_num; exact_mod_cast hN)
  have ht_mem : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht0.le, ht_le⟩
  have hp1_nn : 0 ≤ (1 - t) ^ (δ - 1) := Real.rpow_nonneg (by linarith) _
  have hE₁_eq : E₁ = (A * (1 - t) ^ (δ - 1) + B) * t := fhma_exp1_rewrite hN δ A B
  have hp1_le : (1 - t) ^ (δ - 1) ≤ 1 + C₁ * (1 / 2) := by
    have hb := h1 t ht_mem; rw [abs_le] at hb; nlinarith
  have hE₁_diff : |E₁ - (A + B) * t| ≤ A * C₁ * t ^ 2 := by
    rw [show E₁ - (A + B) * t = A * ((1 - t) ^ (δ - 1) - 1) * t by rw [hE₁_eq]; ring,
      abs_mul, abs_mul, abs_of_nonneg hA, abs_of_pos ht0]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 t ht_mem) hA) ht0.le; linarith
  have hE₁_ord2 : |E₁ - ((A + B) * t + ((1 - δ) * A) * t ^ 2)| ≤ (A * C₂) * t ^ 3 := by
    rw [show E₁ - ((A + B) * t + ((1 - δ) * A) * t ^ 2) =
        A * ((1 - t) ^ (δ - 1) - (1 - (δ - 1) * t)) * t by rw [hE₁_eq]; ring,
      abs_mul, abs_mul, abs_of_nonneg hA, abs_of_pos ht0]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2 t ht_mem) hA) ht0.le; linarith
  exact exp_comp_taylor_bounds (by positivity) (by positivity) (by positivity) (by positivity)
    ht0 ht_le (by rw [hE₁_eq]; positivity) (by rw [hE₁_eq]; dsimp only [K₁]; gcongr)
    hE₁_diff hE₁_ord2

private lemma fhma_exp2_taylor_bounds {δ A B : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ S₂ R₂ : ℝ, 0 ≤ S₂ ∧ 0 ≤ R₂ ∧ ∀ {N : ℕ}, 2 ≤ N →
      let t : ℝ := (N : ℝ)⁻¹
      let E₂ : ℝ := (2 * (N : ℝ) - 1 - δ) * A / ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ)) +
        2 * B / (N : ℝ)
      |Real.exp E₂ - (1 + (2 * A + 2 * B) * t)| ≤ S₂ * t ^ 2 ∧
        |Real.exp E₂ - (1 + (2 * A + 2 * B) * t + (2 * (A + B) ^ 2 + 3 * (1 - δ) * A) * t ^ 2)| ≤
          R₂ * t ^ 3 := by
  obtain ⟨C₃, hC₃, h3⟩ := one_sub_rpow_order1_bound (δ - 2)
  obtain ⟨C₄, hC₄, h4⟩ := one_sub_rpow_order2_bound (δ - 2)
  let K₂ : ℝ := 2 * A * (1 + C₃ * (1 / 2)) + 2 * B
  let U₂ : ℝ := 2 * A * C₃ + (1 + δ) * A * (1 + C₃ * (1 / 2))
  let V₂ : ℝ := 2 * A * C₄ + (1 + δ) * A * C₃
  refine ⟨U₂ + Real.exp (K₂ * (1 / 2)) * K₂ ^ 2,
    Real.exp (K₂ * (1 / 2)) * K₂ ^ 3 + V₂ + U₂ * (K₂ + (2 * A + 2 * B)) * (1 / 2),
    by positivity, by positivity, fun {N} hN ↦ ?_⟩
  intro t E₂
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht0 : 0 < t := inv_pos.mpr hN0
  have ht_le : t ≤ 1 / 2 := (inv_le_comm₀ hN0 (by norm_num)).mpr (by norm_num; exact_mod_cast hN)
  have ht_mem : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht0.le, ht_le⟩
  have h1d : 0 ≤ 1 + δ := by linarith
  have hp2_nn : 0 ≤ (1 - t) ^ (δ - 2) := Real.rpow_nonneg (by linarith) _
  have hE₂_eq : E₂ = ((2 - (1 + δ) * t) * A * (1 - t) ^ (δ - 2) + 2 * B) * t :=
    fhma_exp2_rewrite hN δ A B
  have hp2_le : (1 - t) ^ (δ - 2) ≤ 1 + C₃ * (1 / 2) := by
    have hb := h3 t ht_mem; rw [abs_le] at hb; nlinarith
  have hE₂_nn : 0 ≤ E₂ := by
    rw [hE₂_eq]
    exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by nlinarith) hA) hp2_nn) (by positivity))
      ht0.le
  have hE₂_le_K : E₂ ≤ K₂ * t := by
    rw [hE₂_eq]; dsimp only [K₂]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul (by nlinarith : 2 - (1 + δ) * t ≤ 2) hp2_le hp2_nn zero_le_two) hA
    exact mul_le_mul_of_nonneg_right (by linarith) ht0.le
  have hE₂_diff : |E₂ - (2 * A + 2 * B) * t| ≤ U₂ * t ^ 2 := by
    rw [show E₂ - (2 * A + 2 * B) * t =
      2 * A * ((1 - t) ^ (δ - 2) - 1) * t - (1 + δ) * A * (1 - t) ^ (δ - 2) * t ^ 2 by
      rw [hE₂_eq]; ring]
    have h1' : |2 * A * ((1 - t) ^ (δ - 2) - 1) * t| ≤ 2 * A * (C₃ * t) * t := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos ht0]
      gcongr; exact h3 t ht_mem
    have h2' : |(1 + δ) * A * (1 - t) ^ (δ - 2) * t ^ 2| ≤
        (1 + δ) * A * (1 + C₃ * (1 / 2)) * t ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; gcongr
    have := (abs_sub _ _).trans (add_le_add h1' h2'); dsimp only [U₂]; linarith
  have hE₂_ord2 : |E₂ - ((2 * A + 2 * B) * t + (3 * (1 - δ) * A) * t ^ 2)| ≤ V₂ * t ^ 3 := by
    rw [show E₂ - ((2 * A + 2 * B) * t + (3 * (1 - δ) * A) * t ^ 2) =
      2 * A * ((1 - t) ^ (δ - 2) - (1 - (δ - 2) * t)) * t -
        (1 + δ) * A * ((1 - t) ^ (δ - 2) - 1) * t ^ 2 by rw [hE₂_eq]; ring]
    have h1' : |2 * A * ((1 - t) ^ (δ - 2) - (1 - (δ - 2) * t)) * t| ≤
        2 * A * (C₄ * t ^ 2) * t := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos ht0]
      gcongr; exact h4 t ht_mem
    have h2' : |(1 + δ) * A * ((1 - t) ^ (δ - 2) - 1) * t ^ 2| ≤
        (1 + δ) * A * (C₃ * t) * t ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg t)]
      gcongr; exact h3 t ht_mem
    have := (abs_sub _ _).trans (add_le_add h1' h2'); dsimp only [V₂]; linarith
  have h := exp_comp_taylor_bounds (by positivity) (by positivity) (by positivity) (by positivity)
    ht0 ht_le hE₂_nn hE₂_le_K hE₂_diff hE₂_ord2
  simpa only [show (2 * A + 2 * B) ^ 2 / 2 + 3 * (1 - δ) * A =
    2 * (A + B) ^ 2 + 3 * (1 - δ) * A by ring] using h

/-- **Large-`N` asymptotic expansion of FHMA mean local delay** (Eq. 10, lines 346–354):
`D(N) = N + A + B + O(1 / N)` as `N → ∞`. -/
public theorem fhmaMeanDelay_asymptotic {δ A B : ℝ}
    (_hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ fhmaMeanDelay N δ A B - ((N : ℝ) + A + B))
      (fun N : ℕ ↦ (N : ℝ)⁻¹) := by
  obtain ⟨S₁, _, _, _, hb⟩ := fhma_exp1_taylor_bounds (δ := δ) hA hB
  rw [Asymptotics.isBigO_iff]
  refine ⟨S₁, Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℝ := (N : ℝ)⁻¹
  have hdiff : fhmaMeanDelay N δ A B - ((N : ℝ) + A + B) =
      (N : ℝ) * (Real.exp (A / (((N : ℝ) - 1) ^ (1 - δ) * (N : ℝ) ^ δ) + B / (N : ℝ)) -
        (1 + (A + B) * t)) := by
    rw [fhmaMeanDelay_def]; dsimp only [t]; field_simp [hN0.ne']; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN0), hdiff, abs_mul,
    abs_of_pos hN0]
  have h := mul_le_mul_of_nonneg_left (hb hN).1 hN0.le
  have hNt : (N : ℝ) * (S₁ * t ^ 2) = S₁ * t := by dsimp only [t]; field_simp [hN0.ne']
  linarith

/-- **Proposition 1 (FHMA variance asymptotic expansion)** (Eq. 20, `paper.tex:568–572`):
`V(N) = (2 - δ) A + B + O(1 / N)` as `N → ∞`. -/
public theorem fhmaDelayVariance_asymptotic {δ A B : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ fhmaDelayVariance N δ A B - ((2 - δ) * A + B))
      (fun N : ℕ ↦ (N : ℝ)⁻¹) := by
  obtain ⟨S₁, R₁, _, hR₁, hb1⟩ := fhma_exp1_taylor_bounds (δ := δ) hA hB
  obtain ⟨S₂, R₂, _, _, hb2⟩ := fhma_exp2_taylor_bounds hδ0 hδ1 hA hB
  have h1d : 0 ≤ 1 - δ := by linarith
  let Q₁ : ℝ := (A + B) ^ 2 / 2 + (1 - δ) * A + R₁ * (1 / 2)
  have hQ₁ : 0 ≤ Q₁ := by positivity
  let C : ℝ := R₂ + 2 * R₁ + 2 * (A + B) * Q₁ + Q₁ ^ 2 * (1 / 2) + S₂ + S₁
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : 0 < (N : ℝ) := by linarith
  let t : ℝ := (N : ℝ)⁻¹
  have ht0 : 0 < t := inv_pos.mpr hN0
  have ht_le : t ≤ 1 / 2 := (inv_le_comm₀ hN0 (by norm_num)).mpr (by linarith)
  let E₁ : ℝ := A / (((N : ℝ) - 1) ^ (1 - δ) * (N : ℝ) ^ δ) + B / (N : ℝ)
  let E₂ : ℝ := (2 * (N : ℝ) - 1 - δ) * A / ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ)) +
    2 * B / (N : ℝ)
  let e₁ : ℝ := Real.exp E₁ - (1 + (A + B) * t)
  let e₂ : ℝ := Real.exp E₂ - (1 + (2 * A + 2 * B) * t)
  let r₁ : ℝ := Real.exp E₁ - (1 + (A + B) * t + ((A + B) ^ 2 / 2 + (1 - δ) * A) * t ^ 2)
  let r₂ : ℝ :=
    Real.exp E₂ - (1 + (2 * A + 2 * B) * t + (2 * (A + B) ^ 2 + 3 * (1 - δ) * A) * t ^ 2)
  let q₁ : ℝ := ((A + B) ^ 2 / 2 + (1 - δ) * A) * t ^ 2 + r₁
  obtain ⟨he₁, hr₁⟩ := hb1 hN
  obtain ⟨he₂, hr₂⟩ := hb2 hN
  have hq₁ : |q₁| ≤ Q₁ * t ^ 2 := by
    have ht3 : t ^ 3 ≤ (1 / 2) * t ^ 2 := by nlinarith [sq_nonneg t]
    have habs : |q₁| ≤ ((A + B) ^ 2 / 2 + (1 - δ) * A) * t ^ 2 + |r₁| := by
      rw [← abs_of_nonneg (show 0 ≤ ((A + B) ^ 2 / 2 + (1 - δ) * A) * t ^ 2 by positivity)]
      exact abs_add_le _ _
    have hr1' := hr₁.trans (mul_le_mul_of_nonneg_left ht3 hR₁)
    dsimp only [Q₁]; linarith
  have hq1_sq : q₁ ^ 2 ≤ Q₁ ^ 2 * (1 / 2) * t ^ 3 := by
    have hsq : q₁ ^ 2 ≤ (Q₁ * t ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq₁ 2
    have ht4 : t ^ 4 ≤ (1 / 2) * t ^ 3 := by nlinarith [pow_nonneg ht0.le 3]
    nlinarith [show (Q₁ * t ^ 2) ^ 2 = Q₁ ^ 2 * t ^ 4 by ring, sq_nonneg Q₁]
  have hV_id : fhmaDelayVariance N δ A B - ((2 - δ) * A + B) =
      (N : ℝ) ^ 2 * (r₂ - 2 * r₁ - 2 * (A + B) * t * q₁ - q₁ ^ 2) + (N : ℝ) * (e₂ - e₁) := by
    rw [fhmaDelayVariance_def, fhmaMeanDelay_def]
    change (N : ℝ) * ((N : ℝ) + 1) * Real.exp E₂ - (N : ℝ) * Real.exp E₁ -
      ((N : ℝ) * Real.exp E₁) ^ 2 - ((2 - δ) * A + B) = _
    have hy1_e : Real.exp E₁ = 1 + (A + B) * t + e₁ := by dsimp only [e₁]; ring
    have hy1_q : Real.exp E₁ = 1 + (A + B) * t + q₁ := by dsimp only [q₁, r₁]; ring
    have hy2_e : Real.exp E₂ = 1 + (2 * A + 2 * B) * t + e₂ := by dsimp only [e₂]; ring
    have hy2_r : Real.exp E₂ =
        1 + (2 * A + 2 * B) * t + (2 * (A + B) ^ 2 + 3 * (1 - δ) * A) * t ^ 2 + r₂ := by
      dsimp only [r₂]; ring
    have hsplit : (N : ℝ) * ((N : ℝ) + 1) * Real.exp E₂ - (N : ℝ) * Real.exp E₁ -
        ((N : ℝ) * Real.exp E₁) ^ 2 =
        (N : ℝ) ^ 2 * (Real.exp E₂ - (Real.exp E₁) ^ 2) +
          (N : ℝ) * (Real.exp E₂ - Real.exp E₁) := by ring
    rw [hsplit, show Real.exp E₂ - (Real.exp E₁) ^ 2 =
        (1 - δ) * A * t ^ 2 + (r₂ - 2 * r₁ - 2 * (A + B) * t * q₁ - q₁ ^ 2) by
      rw [hy2_r, hy1_q]; dsimp only [q₁]; ring,
      show Real.exp E₂ - Real.exp E₁ = (A + B) * t + (e₂ - e₁) by rw [hy2_e, hy1_e]; ring]
    dsimp only [t]; field_simp [hN0.ne']; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, hV_id]
  have hQ_bound : |r₂ - 2 * r₁ - 2 * (A + B) * t * q₁ - q₁ ^ 2| ≤
      (R₂ + 2 * R₁ + 2 * (A + B) * Q₁ + Q₁ ^ 2 * (1 / 2)) * t ^ 3 := by
    have h1 := abs_sub (r₂ - 2 * r₁ - 2 * (A + B) * t * q₁) (q₁ ^ 2)
    have h2 := abs_sub (r₂ - 2 * r₁) (2 * (A + B) * t * q₁)
    have h3 := abs_sub r₂ (2 * r₁)
    have h2r : |2 * r₁| = 2 * |r₁| := by rw [abs_mul, abs_of_pos zero_lt_two]
    have h2q : |2 * (A + B) * t * q₁| = 2 * (A + B) * t * |q₁| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    have hq2 : |q₁ ^ 2| = q₁ ^ 2 := abs_of_nonneg (sq_nonneg q₁)
    have hprod : 2 * (A + B) * t * |q₁| ≤ 2 * (A + B) * t * (Q₁ * t ^ 2) := by gcongr
    linarith
  have hE_bound : |e₂ - e₁| ≤ (S₂ + S₁) * t ^ 2 := (abs_sub _ _).trans (by linarith [he₂, he₁])
  have hNsq' : |(N : ℝ) ^ 2 * (r₂ - 2 * r₁ - 2 * (A + B) * t * q₁ - q₁ ^ 2)| ≤
      (N : ℝ) ^ 2 * ((R₂ + 2 * R₁ + 2 * (A + B) * Q₁ + Q₁ ^ 2 * (1 / 2)) * t ^ 3) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hQ_bound (sq_nonneg _)
  have hNlin' : |(N : ℝ) * (e₂ - e₁)| ≤ (N : ℝ) * ((S₂ + S₁) * t ^ 2) := by
    rw [abs_mul, abs_of_pos hN0]; exact mul_le_mul_of_nonneg_left hE_bound hN0.le
  have htri_all := (abs_add_le _ _).trans (add_le_add hNsq' hNlin')
  have hcancel : (N : ℝ) ^ 2 * ((R₂ + 2 * R₁ + 2 * (A + B) * Q₁ + Q₁ ^ 2 * (1 / 2)) * t ^ 3) +
      (N : ℝ) * ((S₂ + S₁) * t ^ 2) = C * t := by dsimp only [C, t]; field_simp [hN0.ne']; ring
  linarith

private lemma isTheta_of_eventually_two_sided {f g : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hg : ∀ N : ℕ, 0 ≤ g N)
    (hev : ∀ᶠ N : ℕ in Filter.atTop, (L / 2) * g N ≤ f N ∧ f N ≤ (2 * L) * g N) :
    Asymptotics.IsTheta Filter.atTop f g := by
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨2 * L, ?_⟩, Asymptotics.isBigO_iff.mpr ⟨2 / L, ?_⟩⟩
  · filter_upwards [hev] with N ⟨hlo, hhi⟩
    rw [Real.norm_of_nonneg (le_trans (mul_nonneg (half_pos hL).le (hg N)) hlo),
      Real.norm_of_nonneg (hg N)]; exact hhi
  · filter_upwards [hev] with N ⟨hlo, _⟩
    rw [Real.norm_of_nonneg (hg N),
      Real.norm_of_nonneg (le_trans (mul_nonneg (half_pos hL).le (hg N)) hlo)]
    have hmul := mul_le_mul_of_nonneg_left hlo (div_nonneg zero_le_two hL.le)
    rw [← mul_assoc, show (2 / L) * (L / 2) = 1 by field_simp [hL.ne'], one_mul] at hmul; exact hmul

/-- **Proposition 1 (FHMA variance `Θ(1)` scaling)** (Eq. 20, `paper.tex:571`): When
`(2 - δ) A + B > 0`, `V(N) = Θ(1)` as `N → ∞`. -/
public theorem fhmaDelayVariance_isTheta_one {δ A B : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hpos : 0 < (2 - δ) * A + B) :
    Asymptotics.IsTheta Filter.atTop
      (fun N : ℕ ↦ fhmaDelayVariance N δ A B) (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := (fhmaDelayVariance_asymptotic hδ0 hδ1 hA hB).bound
  have hinv_tendsto : Tendsto (fun N : ℕ ↦ C * |(N : ℝ)⁻¹|) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).abs.const_mul C
  refine isTheta_of_eventually_two_sided (L := (2 - δ) * A + B) hpos (fun _ ↦ zero_le_one) ?_
  filter_upwards [hC, hinv_tendsto.eventually
      (Iic_mem_nhds (a := ((2 - δ) * A + B) / 2) (by linarith))] with N h1 h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le] at h1
  simp only [mul_one]; constructor <;> linarith [h1.1, h1.2]

/-- **Proposition 1 (ALOHA variance `Θ(N^2)` scaling)** (Eq. 21, `paper.tex:573–576`): For
slotted ALOHA with `p = 1 / N`, `Ṽ(1 / N) = Θ(N^2)` as `N → ∞`. -/
public theorem alohaDelayVariance_one_div_isTheta_sq {δ A B : ℝ}
    (_hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1) (_hA : 0 ≤ A) (_hB : 0 ≤ B) :
    Asymptotics.IsTheta Filter.atTop (fun N : ℕ ↦ alohaDelayVariance (1 / (N : ℝ)) δ A B)
      (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  let L : ℝ := Real.exp (2 * B)
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1t : Tendsto (fun N : ℕ ↦ 1 - (N : ℝ)⁻¹) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hE1 : Tendsto (fun N : ℕ ↦ (A * (1 - (N : ℝ)⁻¹) ^ (δ - 1)) * (N : ℝ)⁻¹)
      Filter.atTop (𝓝 0) := by
    have hpow := h1t.rpow_const (p := δ - 1) (Or.inl one_ne_zero); simp only [Real.one_rpow] at hpow
    simpa using (hpow.const_mul A).mul hinv
  have hE2 : Tendsto
      (fun N : ℕ ↦ ((2 - (1 + δ) * (N : ℝ)⁻¹) * A * (1 - (N : ℝ)⁻¹) ^ (δ - 2)) * (N : ℝ)⁻¹)
      Filter.atTop (𝓝 0) := by
    have hlin : Tendsto (fun N : ℕ ↦ 2 - (1 + δ) * (N : ℝ)⁻¹) Filter.atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub (hinv.const_mul (1 + δ))
    have hpow := h1t.rpow_const (p := δ - 2) (Or.inl one_ne_zero); simp only [Real.one_rpow] at hpow
    simpa using ((hlin.mul_const A).mul hpow).mul hinv
  have hratio : Tendsto (fun N : ℕ ↦ alohaDelayVariance (1 / (N : ℝ)) δ A B / (N : ℝ) ^ 2)
      Filter.atTop (𝓝 L) := by
    have hlim : Tendsto (fun N : ℕ ↦
          2 * Real.exp ((2 - (1 + δ) * (N : ℝ)⁻¹) * A * (1 - (N : ℝ)⁻¹) ^ (δ - 2) * (N : ℝ)⁻¹ +
            2 * B) -
          (N : ℝ)⁻¹ * Real.exp (A * (1 - (N : ℝ)⁻¹) ^ (δ - 1) * (N : ℝ)⁻¹ + B) -
          Real.exp (2 * (A * (1 - (N : ℝ)⁻¹) ^ (δ - 1) * (N : ℝ)⁻¹) + 2 * B))
        Filter.atTop (𝓝 L) := by
      have ht1 := ((Real.continuous_exp.tendsto _).comp
        (hE2.add (tendsto_const_nhds (x := 2 * B)))).const_mul 2
      have ht2 := hinv.mul
        ((Real.continuous_exp.tendsto _).comp (hE1.add (tendsto_const_nhds (x := B))))
      have ht3 := (Real.continuous_exp.tendsto _).comp
        ((hE1.const_mul 2).add (tendsto_const_nhds (x := 2 * B)))
      convert (ht1.sub ht2).sub ht3 using 1
      · ext N; simp
      · dsimp only [L]; simp [two_mul]
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [alohaDelayVariance_def, alohaMeanDelay_def, one_div_one_div,
      aloha_exp1_eq_fhma hN, aloha_exp2_eq_fhma hN,
      show A / (((N : ℝ) - 1) ^ (1 - δ) * (N : ℝ) ^ δ) + B =
        A * (1 - (N : ℝ)⁻¹) ^ (δ - 1) * (N : ℝ)⁻¹ + B by
        have h := fhma_exp1_rewrite hN δ A 0; simp only [zero_div, add_zero] at h; linarith,
      show (2 * (N : ℝ) - 1 - δ) * A / ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ)) + 2 * B =
        (2 - (1 + δ) * (N : ℝ)⁻¹) * A * (1 - (N : ℝ)⁻¹) ^ (δ - 2) * (N : ℝ)⁻¹ + 2 * B by
        have h := fhma_exp2_rewrite hN δ A 0; simp only [mul_zero, zero_div, add_zero] at h
        linarith]
    have hpref : 2 / (1 / (N : ℝ)) ^ 2 = 2 * (N : ℝ) ^ 2 := by field_simp [hN0.ne']
    have hsq_exp : ((N : ℝ) * Real.exp (A * (1 - (N : ℝ)⁻¹) ^ (δ - 1) * (N : ℝ)⁻¹ + B)) ^ 2 =
        (N : ℝ) ^ 2 * Real.exp (2 * (A * (1 - (N : ℝ)⁻¹) ^ (δ - 1) * (N : ℝ)⁻¹) + 2 * B) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; field_simp [hN0.ne']
    rw [hpref, hsq_exp]; field_simp [hN0.ne']
  refine isTheta_of_eventually_two_sided (L := L) (Real.exp_pos _) (fun N ↦ sq_nonneg (N : ℝ)) ?_
  filter_upwards [hratio.eventually (Icc_mem_nhds (a := L / 2) (b := 2 * L)
      (by linarith [Real.exp_pos (2 * B)]) (by linarith [Real.exp_pos (2 * B)])),
    Filter.eventually_ge_atTop 2] with N hI hN
  have hsq_pos : 0 < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
  exact ⟨(le_div_iff₀ hsq_pos).mp hI.1, (div_le_iff₀ hsq_pos).mp hI.2⟩

end Papers.arxiv_1304_1851
