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

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Heavy-Tail Divergence at `N = 1` and Bounded Path-Loss Analysis for FHMA

Formalizes Sections III-D and III-E of Zhong–Zhang–Haenggi (`arXiv:1304.1851v2`), proving under
standard Lean axioms:

- **Section III-D (Heavy-tail divergence at `N = 1`, Eqs. 25–28, L609–653)**:
  Palm ball void probability (`palmPoissonConfigMeasure_void_ball`), nearest-interferer distance
  CDF (`nearest_interferer_cdf`), weak and strict CCDF lower bounds for `1 / ℙ^{x₀}(C_Φ)` at
  `N = 1` (`fhma_one_ccdf_lower_bound`, `fhma_one_ccdf_lt`), quadratic exponential bound
  `exp(-x) < 1 - x + x^2 / 2` (`exp_neg_lt_one_sub_add_half_sq`), polynomial tail bound
  (`fhma_one_ccdf_poly_lower_bound`), and direct tail-integral divergence
  (`fhma_one_tail_lintegral_eq_top`, `fhma_one_lintegral_inv_eq_top`).
- **Section III-E (Bounded path loss `l_ε(r) = κ (r^α + ε)^{-1}`, Eqs. 29–31, L654–693)**:
  exact mean local delay `D_ε(N)` (`boundedFhma_mean_local_delay`, Eq. 29) and variance `V_ε(N)`
  (`boundedFhma_local_delay_variance`, repaired Eq. 30) for all `N ≥ 1` and `ε > 0`, explicit
  counterexample to the printed thermal-noise exponent `2θ r₀^α W N₀ / N` in Eq. (30)
  (`printedEq20BoundedFhmaVariance`, `counterexample_boundedFhmaDelayVariance_eq20`),
  zero-`ε` substitution identities (`boundedFhmaMeanDelay_zero_eps`,
  `boundedFhmaDelayVariance_zero_eps`), limits as `ε → 0⁺` for `N ≥ 2` and `N = 1`
  (`tendsto_boundedFhmaMeanDelay_zero`, `tendsto_boundedFhmaDelayVariance_zero`,
  `tendsto_boundedFhmaMeanDelay_one_zero`, `tendsto_boundedFhmaDelayVariance_one_zero`), and the
  small-`ε` asymptotic equivalence at `N = 1` (`boundedFhmaMeanDelay_one_isEquivalent`, Eq. 31).

## Source correspondence

- `paper.tex`, Section III-D (Eqs. 25–28, L609–653): `palmPoissonConfigMeasure_void_ball`,
  `nearest_interferer_cdf`, `fhma_one_ccdf_lower_bound`, `fhma_one_ccdf_lt`,
  `exp_neg_lt_one_sub_add_half_sq`, `fhma_one_ccdf_poly_lower_bound`,
  `fhma_one_tail_lintegral_eq_top`, `fhma_one_lintegral_inv_eq_top`.
- Section III-E (Eqs. 29–31, L654–693): `boundedFhma_mean_local_delay`,
  `boundedFhma_local_delay_variance`, `printedEq20BoundedFhmaVariance`,
  `counterexample_boundedFhmaDelayVariance_eq20`, `boundedFhmaMeanDelay_zero_eps`,
  `boundedFhmaDelayVariance_zero_eps`, `tendsto_boundedFhmaMeanDelay_zero`,
  `tendsto_boundedFhmaDelayVariance_zero`, `tendsto_boundedFhmaMeanDelay_one_zero`,
  `tendsto_boundedFhmaDelayVariance_one_zero`, `boundedFhmaMeanDelay_one_isEquivalent`.
-/

noncomputable section

open Asymptotics Bornology Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1304_1851

/-! ### 1. Section III-D: Heavy-tail lower bound and tail-integral divergence at `N = 1` -/

private lemma measurable_erasePt_const {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (x₀ : S) :
    Measurable (PointConfig.erasePt x₀) :=
  measurable_erasePt_pair.comp (measurable_const.prodMk measurable_id)

private lemma ennreal_expNeg_coe_mul_ofReal (lam : ℝ≥0) {v : ℝ} (hv : 0 ≤ v) :
    ENNReal.expNeg ((lam : ℝ≥0∞) * ENNReal.ofReal v) =
      ENNReal.ofReal (Real.exp (-(lam : ℝ) * v)) := by
  have hc : 0 ≤ (lam : ℝ) * v := mul_nonneg lam.coe_nonneg hv
  have hmul : (lam : ℝ≥0∞) * ENNReal.ofReal v = ENNReal.ofReal ((lam : ℝ) * v) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul lam.coe_nonneg]
  rw [hmul, ENNReal.ofReal_eq_coe_nnreal hc, ENNReal.expNeg_coe,
    ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _)]
  congr 1
  apply Subtype.ext
  simp [Real.coe_toNNReal _ (Real.exp_nonneg _), neg_mul]

/-- Palm void probability of the open Euclidean ball `Metric.ball 0 R` in `ℝ^d` (`d ≥ 1`,
`R > 0`): `ℙ^{x₀}((Φ \ {x₀}) ∩ b(0, R) = ∅) = exp(-λ c_d R^d)`. -/
public theorem palmPoissonConfigMeasure_void_ball (d : ℕ) [NeZero d] (lam : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    (palmPoissonConfigMeasure d lam x₀)
      {ω | Disjoint (ω.erasePt x₀).pts (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)} =
      ENNReal.ofReal (Real.exp (-(lam : ℝ) * unitBallVolume d * R ^ d)) := by
  have hpre :
      {ω : PointConfig (EuclideanSpace ℝ (Fin d)) |
        Disjoint (ω.erasePt x₀).pts (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)} =
      PointConfig.erasePt x₀ ⁻¹'
        {η : PointConfig (EuclideanSpace ℝ (Fin d)) |
          η.pts ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R = ∅} := by
    ext ω
    exact Set.disjoint_iff_inter_eq_empty
  have hvol_nn : 0 ≤ unitBallVolume d * R ^ d :=
    mul_nonneg (unitBallVolume_pos d).le (pow_nonneg hR.le d)
  rw [hpre, ← Measure.map_apply (measurable_erasePt_const x₀)
      (measurableSet_pts_inter_eq_empty measurableSet_ball),
    map_erasePt_palmPoissonConfigMeasure d lam x₀,
    poissonConfigMeasure_inter_eq_empty lam volume measurableSet_ball,
    volume_ball_eq d 0 hR.le, ennreal_expNeg_coe_mul_ofReal lam hvol_nn]
  ring_nf

/-- Cumulative distribution function of the distance from the origin to the nearest interfering
transmitter in `Φ \ {x₀}` under `palmPoissonConfigMeasure d lam x₀` (`d ≥ 1`, `R > 0`):
`ℙ^{x₀}(∃ x ∈ Φ \ {x₀}, ‖x‖ < R) = 1 - exp(-λ c_d R^d)`. -/
public theorem nearest_interferer_cdf (d : ℕ) [NeZero d] (lam : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    (palmPoissonConfigMeasure d lam x₀).real
      {ω | ∃ x ∈ (ω.erasePt x₀).pts, ‖x‖ < R} =
      1 - Real.exp (-(lam : ℝ) * unitBallVolume d * R ^ d) := by
  let E : Set (PointConfig (EuclideanSpace ℝ (Fin d))) :=
    {ω | Disjoint (ω.erasePt x₀).pts (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)}
  have hEm : MeasurableSet E := by
    have hpre : E = PointConfig.erasePt x₀ ⁻¹'
        {η : PointConfig (EuclideanSpace ℝ (Fin d)) |
          η.pts ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R = ∅} := by
      ext ω
      exact Set.disjoint_iff_inter_eq_empty
    rw [hpre]
    exact (measurableSet_pts_inter_eq_empty measurableSet_ball).preimage
      (measurable_erasePt_const x₀)
  have hcompl :
      {ω : PointConfig (EuclideanSpace ℝ (Fin d)) | ∃ x ∈ (ω.erasePt x₀).pts, ‖x‖ < R} =
      Eᶜ := by
    ext ω
    simp only [mem_compl_iff, mem_ofPred_eq, E, Set.disjoint_left, Metric.mem_ball,
      dist_zero_right, not_forall, not_not]
    exact ⟨fun ⟨x, hx1, hx2⟩ ↦ ⟨x, ⟨hx1, hx2⟩⟩, fun ⟨x, ⟨hx1, hx2⟩⟩ ↦ ⟨x, hx1, hx2⟩⟩
  rw [hcompl, measureReal_def, prob_compl_eq_one_sub hEm,
    ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one,
    palmPoissonConfigMeasure_void_ball d lam x₀ hR,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]

private lemma single_interferer_lt_inv_fhmaCondSuccessProb {d : ℕ} {α r₀ θ u : ℝ}
    (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) (hu : 0 < u)
    (x₀ : EuclideanSpace ℝ (Fin d)) {ω : PointConfig (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (ω.erasePt x₀).pts)
    (hxR : ‖x‖ < θ ^ (1 / α) * u ^ (-(1 / α)) * r₀) :
    ENNReal.ofReal (1 + u) < (fhmaCondSuccessProb d 1 α r₀ θ 0 0 x₀ ω)⁻¹ := by
  have hfac_le : ∀ y : (ω.erasePt x₀).pts,
      ENNReal.ofReal (fhmaInterfererFactor 1 α r₀ θ y.1) ≤ 1 := fun y ↦
    ENNReal.ofReal_le_one.mpr (fhmaInterfererFactor_mem_Icc 1 hr₀ hθ.le y.1).2
  have hprod_le :
      (∏' y : (ω.erasePt x₀).pts, ENNReal.ofReal (fhmaInterfererFactor 1 α r₀ θ y.1)) ≤
        ENNReal.ofReal (fhmaInterfererFactor 1 α r₀ θ x) := by
    rw [ENNReal.tprod_eq_iInf_prod hfac_le]
    exact iInf_le_of_le ({⟨x, hx⟩} : Finset (ω.erasePt x₀).pts) (by simp)
  have hsucc_eq : fhmaCondSuccessProb d 1 α r₀ θ 0 0 x₀ ω =
      ∏' y : (ω.erasePt x₀).pts, ENNReal.ofReal (fhmaInterfererFactor 1 α r₀ θ y.1) := by
    simp [fhmaCondSuccessProb_def]
  have hinv_le : (ENNReal.ofReal (fhmaInterfererFactor 1 α r₀ θ x))⁻¹ ≤
      (fhmaCondSuccessProb d 1 α r₀ θ 0 0 x₀ ω)⁻¹ := by
    rw [hsucc_eq]
    exact ENNReal.inv_le_inv.mpr hprod_le
  refine lt_of_lt_of_le ?_ hinv_le
  by_cases hx0 : x = 0
  · subst hx0
    have hf0 : fhmaInterfererFactor 1 α r₀ θ (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
      simp [fhmaInterfererFactor_def, Real.zero_rpow hα.ne']
    rw [hf0, ENNReal.ofReal_zero, ENNReal.inv_zero]
    exact ENNReal.ofReal_lt_top
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h1 : 0 < 1 + θ * r₀ ^ α * ‖x‖ ^ (-α) := by positivity
    rw [fhmaInterfererFactor_eq_of_ne_zero 1 hr₀ hθ.le hx0, Nat.cast_one, div_one, sub_self,
      zero_div, add_zero, one_mul, one_div, ENNReal.ofReal_inv_of_pos h1, inv_inv,
      ENNReal.ofReal_lt_ofReal_iff h1]
    have hR_rpow : (θ ^ (1 / α) * u ^ (-(1 / α)) * r₀) ^ α = θ * r₀ ^ α / u := by
      rw [Real.mul_rpow (by positivity) hr₀.le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hθ.le, ← Real.rpow_mul hu.le]
      have h1a : 1 / α * α = 1 := one_div_mul_cancel hα.ne'
      have h2a : -(1 / α) * α = -1 := by
        rw [neg_mul, one_div_mul_cancel hα.ne']
      rw [h1a, h2a, Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]
      ring
    have hx_rpow : ‖x‖ ^ α < θ * r₀ ^ α / u := by
      rw [← hR_rpow]
      exact Real.rpow_lt_rpow (norm_nonneg x) hxR hα
    have hxp : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos hnx α
    have hgt : u < θ * r₀ ^ α * ‖x‖ ^ (-α) := by
      rw [Real.rpow_neg hnx.le]
      have hmul : ‖x‖ ^ α * u < θ * r₀ ^ α := (lt_div_iff₀ hu).mp hx_rpow
      calc
        u = u * ‖x‖ ^ α * (‖x‖ ^ α)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hxp.ne', mul_one]
        _ < (θ * r₀ ^ α) * (‖x‖ ^ α)⁻¹ :=
              mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hxp)
    linarith

private lemma radius_rpow_natCast (d : ℕ) (α r₀ : ℝ) {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    (θ ^ (1 / α) * t ^ (-(1 / α)) * r₀) ^ d =
      θ ^ (pathLossRatio d α) * t ^ (-(pathLossRatio d α)) * r₀ ^ d := by
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (θ ^ (1 / α)) d,
    ← Real.rpow_natCast (t ^ (-(1 / α))) d,
    ← Real.rpow_mul hθ.le, ← Real.rpow_mul ht.le, pathLossRatio_def]
  have h1 : 1 / α * (d : ℝ) = (d : ℝ) / α := by ring
  have h2 : -(1 / α) * (d : ℝ) = -((d : ℝ) / α) := by ring
  rw [h1, h2]

private lemma measurableSet_inv_fhmaCondSuccessProb_gt {d : ℕ} (N : ℕ) [NeZero N]
    {α r₀ θ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (W N₀ t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet {ω | ENNReal.ofReal t < (fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω)⁻¹} :=
  measurableSet_lt measurable_const (measurable_fhmaCondSuccessProb N hα hr₀ hθ W N₀ x₀).inv

/-- Heavy-tail CCDF lower bound for `1 / ℙ^{x₀}(C_Φ)` at `N = 1` in the noise-free limit
`W = 0, N₀ = 0` (Eqs. 25–26): for every `t ≥ 1`,
`ℙ^{x₀}(1 / ℙ^{x₀}(C_Φ) > t) ≥ 1 - exp(-λ c_d θ^δ t^{-δ} r₀^d)`. -/
public theorem fhma_one_ccdf_lower_bound (d : ℕ) [NeZero d] (lam : ℝ≥0)
    {α r₀ θ t : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) (ht : 1 ≤ t)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    1 - Real.exp (-(lam : ℝ) * unitBallVolume d * θ ^ (pathLossRatio d α) *
      t ^ (-(pathLossRatio d α)) * r₀ ^ d) ≤
      (palmPoissonConfigMeasure d lam x₀).real
        {ω | ENNReal.ofReal t < (fhmaCondSuccessProb d 1 α r₀ θ 0 0 x₀ ω)⁻¹} := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let R : ℝ := θ ^ (1 / α) * t ^ (-(1 / α)) * r₀
  have hR : 0 < R := by positivity
  have harg_eq :
      -(lam : ℝ) * unitBallVolume d * θ ^ (pathLossRatio d α) *
        t ^ (-(pathLossRatio d α)) * r₀ ^ d =
      -(lam : ℝ) * unitBallVolume d * R ^ d := by
    dsimp [R]
    rw [radius_rpow_natCast d α r₀ hθ ht0]
    ring
  rw [harg_eq, ← nearest_interferer_cdf d lam x₀ hR]
  refine measureReal_mono ?_
  rintro ω ⟨x, hx, hxR⟩
  have hlt := single_interferer_lt_inv_fhmaCondSuccessProb hα hr₀ hθ ht0 x₀ hx hxR
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hlt

private lemma volume_annulus_pos (d : ℕ) [NeZero d] {R R' : ℝ} (hR : 0 < R) (hRR' : R < R') :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.ball 0 R' \ Metric.closedBall 0 R) := by
  have := nontrivial_euclideanSpace_of_neZero d
  let v : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  let z : EuclideanSpace ℝ (Fin d) := ((R + R') / 2) • v
  let δ : ℝ := (R' - R) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsub : Metric.ball z δ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R' \
      Metric.closedBall 0 R := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hz_norm : ‖z‖ = (R + R') / 2 := by
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by linarith)]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      calc
        ‖y‖ = ‖(y - z) + z‖ := by abel_nf
        _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
        _ < δ + (R + R') / 2 := by linarith
        _ < R' := by dsimp [δ]; linarith
    · rw [Metric.mem_closedBall, dist_zero_right, not_le]
      have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
        simpa using norm_add_le (z - y) y
      rw [norm_sub_rev] at htri
      dsimp [δ] at hy
      linarith
  exact (isOpen_ball.measure_pos volume (nonempty_ball.mpr hδ)).trans_le (measure_mono hsub)

/-- Strict heavy-tail CCDF lower bound at `N = 1` (Eq. 26):
when `lam > 0`, `θ > 0`, `r₀ > 0`, and `t ≥ 1`,
`ℙ^{x₀}(1 / ℙ^{x₀}(C_Φ) > t) > 1 - exp(-λ c_d θ^δ t^{-δ} r₀^d)`. -/
public theorem fhma_one_ccdf_lt (d : ℕ) [NeZero d] {lam : ℝ≥0} (hlam : 0 < lam)
    {α r₀ θ t : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) (ht : 1 ≤ t)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    1 - Real.exp (-(lam : ℝ) * unitBallVolume d * θ ^ (pathLossRatio d α) *
      t ^ (-(pathLossRatio d α)) * r₀ ^ d) <
      (palmPoissonConfigMeasure d lam x₀).real
        {ω | ENNReal.ofReal t < (fhmaCondSuccessProb d 1 α r₀ θ 0 0 x₀ ω)⁻¹} := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let R : ℝ := θ ^ (1 / α) * t ^ (-(1 / α)) * r₀
  let u : ℝ := t - 1 / 2
  have hu : 0 < u := by dsimp [u]; linarith
  have hut : u < t := by dsimp [u]; linarith
  let R' : ℝ := θ ^ (1 / α) * u ^ (-(1 / α)) * r₀
  have hR : 0 < R := by positivity
  have hRR' : R < R' := by
    have hpow : t ^ (-(1 / α)) < u ^ (-(1 / α)) :=
      Real.rpow_lt_rpow_of_neg hu hut (neg_lt_zero.mpr (by positivity))
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow (by positivity)) hr₀
  have harg_eq :
      -(lam : ℝ) * unitBallVolume d * θ ^ (pathLossRatio d α) *
        t ^ (-(pathLossRatio d α)) * r₀ ^ d =
      -(lam : ℝ) * unitBallVolume d * R ^ d := by
    dsimp [R]
    rw [radius_rpow_natCast d α r₀ hθ ht0]
    ring
  rw [harg_eq, ← nearest_interferer_cdf d lam x₀ hR]
  let P := palmPoissonConfigMeasure d lam x₀
  let E : Set (PointConfig (EuclideanSpace ℝ (Fin d))) :=
    {ω | ∃ x ∈ (ω.erasePt x₀).pts, ‖x‖ < R}
  let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
  let V : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 R' \ U
  let G : Set (PointConfig (EuclideanSpace ℝ (Fin d))) :=
    {ω | Disjoint (ω.erasePt x₀).pts U ∧ ((ω.erasePt x₀).pts ∩ V).Nonempty}
  let F : Set (PointConfig (EuclideanSpace ℝ (Fin d))) :=
    {ω | ENNReal.ofReal t < (fhmaCondSuccessProb d 1 α r₀ θ 0 0 x₀ ω)⁻¹}
  have hEm : MeasurableSet E := by
    have hcompl : E = (PointConfig.erasePt x₀ ⁻¹'
        {η : PointConfig (EuclideanSpace ℝ (Fin d)) |
          η.pts ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R = ∅})ᶜ := by
      ext ω
      simp only [mem_compl_iff, mem_ofPred_eq, mem_preimage, E, Set.eq_empty_iff_forall_notMem,
        Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, not_forall, not_and, not_not]
      exact ⟨fun ⟨x, hx1, hx2⟩ ↦ ⟨x, hx1, hx2⟩, fun ⟨x, hx1, hx2⟩ ↦ ⟨x, hx1, hx2⟩⟩
    rw [hcompl]
    exact ((measurableSet_pts_inter_eq_empty measurableSet_ball).preimage
      (measurable_erasePt_const x₀)).compl
  have hV_meas : MeasurableSet V := measurableSet_ball.diff measurableSet_closedBall
  have hGm : MeasurableSet G := by
    have heq : G = (PointConfig.erasePt x₀ ⁻¹' {η | η.pts ∩ U = ∅}) ∩
        (PointConfig.erasePt x₀ ⁻¹' {η | η.pts ∩ V = ∅})ᶜ := by
      ext ω; simp [G, Set.disjoint_iff_inter_eq_empty, Set.nonempty_iff_ne_empty]
    rw [heq]
    exact ((measurableSet_pts_inter_eq_empty measurableSet_closedBall).preimage
      (measurable_erasePt_const x₀)).inter
      (((measurableSet_pts_inter_eq_empty hV_meas).preimage (measurable_erasePt_const x₀)).compl)
  have hdisj : Disjoint E G := by
    refine Set.disjoint_left.mpr fun ω hE hG ↦ ?_
    rcases hE with ⟨x, hx, hxR⟩
    exact Set.disjoint_left.mp hG.1 hx (Metric.mem_closedBall.mpr (by simpa using hxR.le))
  have hsub : E ∪ G ⊆ F := by
    rintro ω (hE | hG)
    · rcases hE with ⟨x, hx, hxR⟩
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith))
        (single_interferer_lt_inv_fhmaCondSuccessProb hα hr₀ hθ ht0 x₀ hx hxR)
    · rcases hG.2 with ⟨x, hx, hxV⟩
      have hxR' : ‖x‖ < R' := by simpa [Metric.mem_ball, dist_zero_right] using hxV.1
      have hlt := single_interferer_lt_inv_fhmaCondSuccessProb hα hr₀ hθ hu x₀ hx hxR'
      have h1u : 1 + u = t + 1 / 2 := by dsimp [u]; ring
      rw [h1u] at hlt
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hlt
  have hG_pos : 0 < P G := by
    let Q := poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d)))
    have hmapG : P G = Q {η | η.pts ∩ U = ∅ ∧ η.pts ∩ V ≠ ∅} := by
      have hpre : G = PointConfig.erasePt x₀ ⁻¹' {η | η.pts ∩ U = ∅ ∧ η.pts ∩ V ≠ ∅} := by
        ext ω; simp [G, Set.disjoint_iff_inter_eq_empty, Set.nonempty_iff_ne_empty]
      have hm : MeasurableSet {η : PointConfig (EuclideanSpace ℝ (Fin d)) |
          η.pts ∩ U = ∅ ∧ η.pts ∩ V ≠ ∅} :=
        (measurableSet_pts_inter_eq_empty measurableSet_closedBall).inter
          (measurableSet_pts_inter_eq_empty hV_meas).compl
      rw [hpre, ← Measure.map_apply (measurable_erasePt_const x₀) hm,
        map_erasePt_palmPoissonConfigMeasure d lam x₀]
    rw [hmapG]
    have hA₁_eq : {η : PointConfig (EuclideanSpace ℝ (Fin d)) | η.pts ∩ U = ∅} =
        PointConfig.window U ⁻¹' {PointConfig.empty} := by
      ext η; simp [PointConfig.ext_iff]
    have hA₂_eq : {η : PointConfig (EuclideanSpace ℝ (Fin d)) | η.pts ∩ V ≠ ∅} =
        PointConfig.window Uᶜ ⁻¹'
          {ζ : PointConfig (EuclideanSpace ℝ (Fin d)) | ζ.pts ∩ V ≠ ∅} := by
      ext η
      have hVsub : V ⊆ Uᶜ := fun _ h ↦ h.2
      have hinter : (η.window Uᶜ).pts ∩ V = η.pts ∩ V := by
        rw [PointConfig.pts_window, Set.inter_assoc, Set.inter_eq_right.mpr hVsub]
      simp only [mem_ofPred_eq, mem_preimage, hinter]
    have hA_inter : {η : PointConfig (EuclideanSpace ℝ (Fin d)) | η.pts ∩ U = ∅ ∧ η.pts ∩ V ≠ ∅} =
        (PointConfig.window U ⁻¹' {PointConfig.empty}) ∩
        (PointConfig.window Uᶜ ⁻¹' {ζ | ζ.pts ∩ V ≠ ∅}) := by
      rw [← hA₁_eq, ← hA₂_eq]; rfl
    have hind := indepFun_window_compl_poissonConfigMeasure lam
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (measurableSet_closedBall : MeasurableSet U)
    rw [hA_inter, hind.measure_inter_preimage_eq_mul
      ({PointConfig.empty} : Set (PointConfig (EuclideanSpace ℝ (Fin d))))
      {ζ : PointConfig (EuclideanSpace ℝ (Fin d)) | ζ.pts ∩ V ≠ ∅}
      (measurableSet_singleton PointConfig.empty)
      (measurableSet_pts_inter_eq_empty hV_meas).compl,
      ← hA₁_eq, ← hA₂_eq,
      poissonConfigMeasure_inter_eq_empty lam volume measurableSet_closedBall,
      show ({η : PointConfig (EuclideanSpace ℝ (Fin d)) | η.pts ∩ V ≠ ∅}) =
        {η | η.pts ∩ V = ∅}ᶜ from rfl,
      prob_compl_eq_one_sub (measurableSet_pts_inter_eq_empty hV_meas),
      poissonConfigMeasure_inter_eq_empty lam volume hV_meas]
    have h1_pos : (0 : ℝ≥0∞) < ENNReal.expNeg ((lam : ℝ≥0∞) * volume U) := by
      rw [pos_iff_ne_zero, ne_eq, ENNReal.coe_eq_zero, ENNReal.expNeg_eq_zero_iff]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top measure_closedBall_lt_top.ne
    have h2_pos : (0 : ℝ≥0∞) < 1 - ENNReal.expNeg ((lam : ℝ≥0∞) * volume V) := by
      rw [tsub_pos_iff_lt]
      refine ENNReal.expNeg_lt_one ?_
      exact mul_ne_zero (ENNReal.coe_ne_zero.mpr hlam.ne') (volume_annulus_pos d hR hRR').ne'
    exact ENNReal.mul_pos h1_pos.ne' h2_pos.ne'
  have hG_real_pos : 0 < P.real G := ENNReal.toReal_pos hG_pos.ne' (measure_ne_top P G)
  calc
    P.real E < P.real E + P.real G := lt_add_of_pos_right _ hG_real_pos
    _ = P.real (E ∪ G) := (measureReal_union hdisj hGm).symm
    _ ≤ P.real F := measureReal_mono hsub

/-- Quadratic exponential upper bound `exp(-x) < 1 - x + x^2 / 2` for `x > 0` (L628). -/
public theorem exp_neg_lt_one_sub_add_half_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) < 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ -1 + t + Real.exp (-t)
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (1 - Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -1 + s) 1 t := (hasDerivAt_id t).const_add (-1)
    convert h1.add (hasDerivAt_neg t).exp using 1; ring
  have hg_mono : StrictMonoOn g (Set.Ici (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hg_deriv t).deriv]
    have hexp : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := fun t ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
    convert (ha.add hb).sub (hasDerivAt_neg t).exp using 1; dsimp [g]; ring
  have hf_mono : StrictMonoOn f (Set.Ici (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hf_deriv t).deriv]
    have hg0 : g 0 = 0 := by simp [g]
    rw [← hg0]
    exact hg_mono (Set.mem_Ici.mpr le_rfl) ht.le ht
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : f 0 < f x := hf_mono (Set.mem_Ici.mpr le_rfl) hx.le hx
  rw [hf0] at hfx
  dsimp [f] at hfx
  linarith

/-- Polynomial heavy-tail CCDF lower bound at `N = 1` (Eqs. 26–28): for `t ≥ 1`,
`ℙ^{x₀}(1 / ℙ^{x₀}(C_Φ) > t) ≥ C₀ t^{-δ} - (1 / 2) C₀^2 t^{-2δ}` with `C₀ = λ c_d θ^δ r₀^d`. -/
public theorem fhma_one_ccdf_poly_lower_bound (d : ℕ) [NeZero d] {lam : ℝ≥0} (hlam : 0 < lam)
    {α r₀ θ t : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) (ht : 1 ≤ t)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let C₀ := (lam : ℝ) * unitBallVolume d * θ ^ (pathLossRatio d α) * r₀ ^ d
    let δ := pathLossRatio d α
    C₀ * t ^ (-δ) - C₀ ^ 2 * t ^ (-2 * δ) / 2 ≤
      (palmPoissonConfigMeasure d lam x₀).real
        {ω | ENNReal.ofReal t < (fhmaCondSuccessProb d 1 α r₀ θ 0 0 x₀ ω)⁻¹} := by
  dsimp only
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hc := unitBallVolume_pos d
  let C₀ : ℝ := (lam : ℝ) * unitBallVolume d * θ ^ (pathLossRatio d α) * r₀ ^ d
  let δ : ℝ := pathLossRatio d α
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hx : 0 < C₀ * t ^ (-δ) := by positivity
  have hexp := exp_neg_lt_one_sub_add_half_sq hx
  have hsq : (C₀ * t ^ (-δ)) ^ 2 / 2 = C₀ ^ 2 * t ^ (-2 * δ) / 2 := by
    rw [mul_pow, ← Real.rpow_natCast (t ^ (-δ)) 2, Nat.cast_ofNat, ← Real.rpow_mul ht0.le]
    ring_nf
  have hbase := fhma_one_ccdf_lower_bound d lam hα hr₀ hθ ht x₀
  have harg : -(lam : ℝ) * unitBallVolume d * θ ^ δ * t ^ (-δ) * r₀ ^ d = -(C₀ * t ^ (-δ)) := by
    dsimp [C₀]
    ring
  rw [harg] at hbase
  linarith

/-- Divergence of the tail integral `∫_1^∞ ℙ^{x₀}(1 / ℙ^{x₀}(C_Φ) > t) dt = ∞` at `N = 1`
for `d ≥ 1`, `d < α`, `λ > 0`, `r₀ > 0`, `θ > 0` (Eq. 28). -/
public theorem fhma_one_tail_lintegral_eq_top (d : ℕ) [NeZero d] {lam : ℝ≥0} (hlam : 0 < lam)
    {α r₀ θ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 < θ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ t in Set.Ioi (1 : ℝ), (palmPoissonConfigMeasure d lam x₀)
      {ω | ENNReal.ofReal t < (fhmaCondSuccessProb d 1 α r₀ θ 0 0 x₀ ω)⁻¹} = ∞ := by
  by_contra hne
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hδ0 : 0 < pathLossRatio d α := pathLossRatio_pos d hα
  have hδ1 : pathLossRatio d α < 1 := pathLossRatio_lt_one d hdα
  let P := palmPoissonConfigMeasure d lam x₀
  let φ : ℝ → ℝ := fun t ↦
    P.real {ω | ENNReal.ofReal t < (fhmaCondSuccessProb d 1 α r₀ θ 0 0 x₀ ω)⁻¹}
  have hφ_anti : Antitone φ := by
    intro s t hst
    refine measureReal_mono fun ω hω ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hst) hω
  have hφ_ofReal : ∀ t : ℝ, ENNReal.ofReal (φ t) =
      P {ω | ENNReal.ofReal t < (fhmaCondSuccessProb d 1 α r₀ θ 0 0 x₀ ω)⁻¹} := fun t ↦
    ENNReal.ofReal_toReal (measure_ne_top P _)
  have hint_φ : IntegrableOn φ (Set.Ioi (1 : ℝ)) := by
    refine ⟨hφ_anti.measurable.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∀ t : ℝ, (‖φ t‖ₑ : ℝ≥0∞) =
        P {ω | ENNReal.ofReal t < (fhmaCondSuccessProb d 1 α r₀ θ 0 0 x₀ ω)⁻¹} := fun t ↦ by
      rw [Real.eNorm_eq_ofReal measureReal_nonneg, hφ_ofReal t]
    simp_rw [hcongr]
    exact lt_top_iff_ne_top.mpr hne
  let C₀ : ℝ := (lam : ℝ) * unitBallVolume d * θ ^ (pathLossRatio d α) * r₀ ^ d
  let δ : ℝ := pathLossRatio d α
  have hc := unitBallVolume_pos d
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let T₀ : ℝ := max 1 (C₀ ^ (1 / δ))
  have hT₀_ge : 1 ≤ T₀ := le_max_left _ _
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀_ge
  have hsub : Set.Ioi T₀ ⊆ Set.Ioi (1 : ℝ) := Set.Ioi_subset_Ioi hT₀_ge
  have hint_T₀ : IntegrableOn φ (Set.Ioi T₀) := hint_φ.mono_set hsub
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (-δ)) (Set.Ioi T₀) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (2 / C₀) * φ t) (Set.Ioi T₀) :=
      hint_T₀.const_mul (2 / C₀)
    refine hdom.mono' ((Measurable.pow_const measurable_id (-δ)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T₀ < t)
    have ht1 : 1 ≤ t := hT₀_ge.trans ht.le
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hC_lt : C₀ * t ^ (-δ) ≤ 1 := by
      have hT_pow : C₀ ≤ t ^ δ := by
        calc
          C₀ = (C₀ ^ (1 / δ)) ^ δ := by
                rw [← Real.rpow_mul hC₀.le, one_div_mul_cancel hδ0.ne', Real.rpow_one]
          _ ≤ T₀ ^ δ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hδ0.le
          _ ≤ t ^ δ := Real.rpow_le_rpow hT₀_pos.le ht.le hδ0.le
      rw [Real.rpow_neg ht_pos.le]
      exact (mul_inv_le_iff₀ (Real.rpow_pos_of_pos ht_pos δ)).mpr (by linarith)
    have hpoly := fhma_one_ccdf_poly_lower_bound d hlam hα hr₀ hθ ht1 x₀
    dsimp only at hpoly
    have hquad : C₀ ^ 2 * t ^ (-2 * δ) / 2 ≤ (C₀ / 2) * t ^ (-δ) := by
      have hpow2 : t ^ (-2 * δ) = t ^ (-δ) * t ^ (-δ) := by
        rw [← Real.rpow_add ht_pos]
        ring_nf
      rw [hpow2]
      have hnn : 0 ≤ (C₀ / 2) * t ^ (-δ) := by positivity
      calc
        C₀ ^ 2 * (t ^ (-δ) * t ^ (-δ)) / 2 =
            (C₀ * t ^ (-δ)) * ((C₀ / 2) * t ^ (-δ)) := by ring
        _ ≤ 1 * ((C₀ / 2) * t ^ (-δ)) := mul_le_mul_of_nonneg_right hC_lt hnn
        _ = (C₀ / 2) * t ^ (-δ) := one_mul _
    have hlow : (C₀ / 2) * t ^ (-δ) ≤ φ t := by
      dsimp [φ, C₀, δ] at hpoly ⊢
      linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    calc
      t ^ (-δ) = (2 / C₀) * ((C₀ / 2) * t ^ (-δ)) := by field_simp [hC₀.ne']
      _ ≤ (2 / C₀) * φ t := mul_le_mul_of_nonneg_left hlow (by positivity)
  have hint_inv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioi T₀) := by
    refine hint_rpow.mono' measurable_id.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T₀ < t)
    have ht1 : 1 ≤ t := hT₀_ge.trans ht.le
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  exact not_integrableOn_Ioi_inv hint_inv

/-- Divergence of the reciprocal success probability expectation
`𝔼^{x₀}[1 / ℙ^{x₀}(C_Φ)] = ∞` at `N = 1` (Eq. 28). -/
public theorem fhma_one_lintegral_inv_eq_top (d : ℕ) [NeZero d] {lam : ℝ≥0} (hlam : 0 < lam)
    {α r₀ θ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 < θ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, (fhmaCondSuccessProb d 1 α r₀ θ 0 0 x₀ ω)⁻¹
      ∂palmPoissonConfigMeasure d lam x₀ = ∞ := by
  by_contra hne
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  let P := palmPoissonConfigMeasure d lam x₀
  let f : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun ω ↦ (fhmaCondSuccessProb d 1 α r₀ θ 0 0 x₀ ω)⁻¹
  have hf_meas : Measurable f := (measurable_fhmaCondSuccessProb 1 hα hr₀ hθ.le 0 0 x₀).inv
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal (f ω).toReal = f ω := by
    filter_upwards [ae_lt_top hf_meas hne] with ω hω
    exact ENNReal.ofReal_toReal hω.ne
  have hlc := lintegral_eq_lintegral_meas_lt P
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    hf_meas.ennreal_toReal.aemeasurable
  rw [lintegral_congr_ae hae] at hlc
  have hset_eq : ∀ {t : ℝ}, 0 < t →
      {ω | t < (f ω).toReal} =ᵐ[P] {ω | ENNReal.ofReal t < f ω} := by
    intro t ht
    filter_upwards [ae_lt_top hf_meas hne] with ω hω
    exact ⟨fun h ↦ by
      have hof := (ENNReal.ofReal_lt_ofReal_iff (ht.trans h)).mpr h
      rwa [ENNReal.ofReal_toReal hω.ne] at hof,
      fun h ↦ by
        rw [← ENNReal.ofReal_toReal hω.ne] at h
        have hpos : 0 < ENNReal.ofReal (f ω).toReal :=
          lt_of_le_of_lt (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal t) h
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp hpos)).mp h⟩
  have hcongr : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < (f ω).toReal} =
      ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | ENNReal.ofReal t < f ω} :=
    setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ measure_congr (hset_eq ht)
  have hge : ∫⁻ t in Set.Ioi (1 : ℝ), P {ω | ENNReal.ofReal t < f ω} ≤ ∫⁻ ω, f ω ∂P := by
    rw [hlc, hcongr]
    exact lintegral_mono_set (Set.Ioi_subset_Ioi zero_le_one)
  rw [fhma_one_tail_lintegral_eq_top d hlam hdα hr₀ hθ x₀] at hge
  exact hne (top_unique hge)

/-! ### 2. Section III-E: Bounded path loss `l_ε(r) = κ (r^α + ε)^{-1}` -/

private lemma boundedFhmaShift_pos (N : ℕ) [NeZero N] {α ε r₀ θ : ℝ}
    (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ) :
    0 < (N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hrp : 0 ≤ r₀ ^ α := Real.rpow_nonneg hr₀ α
  have h1 : 0 < (N : ℝ) * ε := mul_pos hN0 hε
  have h2 : 0 ≤ ((N : ℝ) - 1) * θ * (r₀ ^ α + ε) := by
    have : 0 ≤ (N : ℝ) - 1 := by linarith
    have : 0 ≤ r₀ ^ α + ε := by linarith
    positivity
  linarith

private lemma inv_boundedFhmaInterfererFactor_sub_one {d : ℕ} (N : ℕ) [NeZero N]
    {α ε r₀ θ : ℝ} (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ)
    (x : EuclideanSpace ℝ (Fin d)) :
    let S := (N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)
    let c := (N : ℝ) / S
    (boundedFhmaInterfererFactor N α ε r₀ θ x)⁻¹ - 1 =
      (θ * (r₀ ^ α + ε) / S) * (c * ‖x‖ ^ α + 1)⁻¹ := by
  dsimp only
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hS := boundedFhmaShift_pos N (α := α) hε hr₀ hθ
  have hx : 0 ≤ ‖x‖ ^ α := Real.rpow_nonneg (norm_nonneg x) α
  have hrp : 0 ≤ r₀ ^ α := Real.rpow_nonneg hr₀ α
  have hNsub : 0 ≤ (N : ℝ) - 1 := by linarith
  have hrε : 0 ≤ r₀ ^ α + ε := by linarith
  have hc_den : (N : ℝ) / ((N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)) * ‖x‖ ^ α + 1 ≠ 0 :=
    ne_of_gt (by positivity)
  have hnum : (‖x‖ ^ α + ε) + ((N : ℝ) - 1) / (N : ℝ) * (θ * (r₀ ^ α + ε)) ≠ 0 :=
    ne_of_gt (by positivity)
  have hden : (‖x‖ ^ α + ε) + θ * (r₀ ^ α + ε) ≠ 0 := ne_of_gt (by positivity)
  rw [boundedFhmaInterfererFactor_def, inv_div]
  field_simp [hN0.ne', hS.ne', hc_den, hnum, hden]
  ring

private lemma inv_sq_boundedFhmaInterfererFactor_sub_one {d : ℕ} (N : ℕ) [NeZero N]
    {α ε r₀ θ : ℝ} (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ)
    (x : EuclideanSpace ℝ (Fin d)) :
    let S := (N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)
    let c := (N : ℝ) / S
    ((boundedFhmaInterfererFactor N α ε r₀ θ x) ^ 2)⁻¹ - 1 =
      (θ * (r₀ ^ α + ε) / S) ^ 2 * ((c * ‖x‖ ^ α + 1)⁻¹) ^ 2 +
        2 * (θ * (r₀ ^ α + ε) / S) * (c * ‖x‖ ^ α + 1)⁻¹ := by
  dsimp only
  have h1 := inv_boundedFhmaInterfererFactor_sub_one N (α := α) hε hr₀ hθ x
  dsimp only at h1
  set u := boundedFhmaInterfererFactor N α ε r₀ θ x
  have hsq : (u ^ 2)⁻¹ - 1 = (u⁻¹ - 1) ^ 2 + 2 * (u⁻¹ - 1) := by rw [← inv_pow]; ring
  rw [hsq, h1]
  ring

private lemma integral_inv_boundedFhmaInterfererFactor_sub_one (d N : ℕ) [NeZero d] [NeZero N]
    (lam : ℝ≥0) {α ε r₀ θ : ℝ} (hdα : (d : ℝ) < α) (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ) :
    let δ := pathLossRatio d α
    let S := (N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (boundedFhmaInterfererFactor N α ε r₀ θ x)⁻¹ - 1) ∧
      (lam : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d),
        ((boundedFhmaInterfererFactor N α ε r₀ θ x)⁻¹ - 1) =
        (lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ /
          (S ^ (1 - δ) * (N : ℝ) ^ δ) := by
  dsimp only
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hS : 0 < (N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε) :=
    boundedFhmaShift_pos N hε hr₀ hθ
  let S : ℝ := (N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)
  let c : ℝ := (N : ℝ) / S
  let δ : ℝ := pathLossRatio d α
  have hc : 0 < c := div_pos hN0 hS
  obtain ⟨hint_base, hval_base⟩ := integral_inv_norm_rpow_add d hdα hc
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (boundedFhmaInterfererFactor N α ε r₀ θ x)⁻¹ - 1) =
      fun x ↦ (θ * (r₀ ^ α + ε) / S) * (c * ‖x‖ ^ α + 1)⁻¹ :=
    funext fun x ↦ inv_boundedFhmaInterfererFactor_sub_one N (α := α) hε hr₀ hθ x
  refine ⟨hfun ▸ hint_base.const_mul _, ?_⟩
  rw [hfun, integral_const_mul, hval_base]
  have hc_rpow : c ^ (-δ) = S ^ δ / (N : ℝ) ^ δ := by
    dsimp [c]
    rw [Real.rpow_neg hc.le, Real.div_rpow hN0.le hS.le, inv_div]
  have hS_split : S ^ (1 - δ) = S * S ^ (-δ) := by
    rw [sub_eq_add_neg, Real.rpow_add hS, Real.rpow_one]
  rw [hc_rpow, hS_split]
  have hSδ_ne : S ^ δ ≠ 0 := (Real.rpow_pos_of_pos hS δ).ne'
  have hNδ_ne : (N : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hN0 δ).ne'
  have hS_inv : S ^ (-δ) = (S ^ δ)⁻¹ := Real.rpow_neg hS.le δ
  rw [hS_inv]
  field_simp [hS.ne', hSδ_ne, hNδ_ne]
  ring

private lemma integral_inv_sq_boundedFhmaInterfererFactor_sub_one (d N : ℕ) [NeZero d] [NeZero N]
    (lam : ℝ≥0) {α ε r₀ θ : ℝ} (hdα : (d : ℝ) < α) (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ) :
    let δ := pathLossRatio d α
    let S := (N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((boundedFhmaInterfererFactor N α ε r₀ θ x) ^ 2)⁻¹ - 1) ∧
      (lam : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d),
        (((boundedFhmaInterfererFactor N α ε r₀ θ x) ^ 2)⁻¹ - 1) =
        (2 * (N : ℝ) * ε + (2 * (N : ℝ) - 1 - δ) * θ * (r₀ ^ α + ε)) *
          (lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ /
          ((N : ℝ) ^ δ * S ^ (2 - δ)) := by
  dsimp only
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hS := boundedFhmaShift_pos N (α := α) hε hr₀ hθ
  let S : ℝ := (N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)
  let c : ℝ := (N : ℝ) / S
  let δ : ℝ := pathLossRatio d α
  have hc : 0 < c := div_pos hN0 hS
  obtain ⟨hint1, hval1⟩ := integral_inv_norm_rpow_add d hdα hc
  obtain ⟨hint2, hval2⟩ := integral_inv_sq_norm_rpow_add d hdα hc
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((boundedFhmaInterfererFactor N α ε r₀ θ x) ^ 2)⁻¹ - 1) =
      fun x ↦ (θ * (r₀ ^ α + ε) / S) ^ 2 * ((c * ‖x‖ ^ α + 1)⁻¹) ^ 2 +
        2 * (θ * (r₀ ^ α + ε) / S) * (c * ‖x‖ ^ α + 1)⁻¹ :=
    funext fun x ↦ inv_sq_boundedFhmaInterfererFactor_sub_one N (α := α) hε hr₀ hθ x
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((boundedFhmaInterfererFactor N α ε r₀ θ x) ^ 2)⁻¹ - 1) := by
    rw [hfun]
    exact (hint2.const_mul _).add (hint1.const_mul _)
  refine ⟨hint, ?_⟩
  rw [hfun, integral_add (hint2.const_mul _) (hint1.const_mul _),
    integral_const_mul, integral_const_mul, hval2, hval1]
  have hc_rpow : c ^ (-δ) = S ^ δ / (N : ℝ) ^ δ := by
    dsimp [c]
    rw [Real.rpow_neg hc.le, Real.div_rpow hN0.le hS.le, inv_div]
  have hS_split : S ^ (2 - δ) = S ^ 2 * (S ^ δ)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hS, Real.rpow_two, Real.rpow_neg hS.le]
  rw [hc_rpow, hS_split]
  have hSδ_ne : S ^ δ ≠ 0 := (Real.rpow_pos_of_pos hS δ).ne'
  have hNδ_ne : (N : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hN0 δ).ne'
  field_simp [hS.ne', hSδ_ne, hNδ_ne]
  dsimp [S]
  ring

private lemma palm_boundedFhmaCondSuccessProb_moments (d N : ℕ) [NeZero d] [NeZero N] (lam : ℝ≥0)
    {α ε r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ)
    (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
        boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω ≠ 0) ∧
      Integrable (fun ω ↦ ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹).toReal)
        (palmPoissonConfigMeasure d lam x₀) ∧
      (N : ℝ) * ∫ ω, ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹).toReal
        ∂palmPoissonConfigMeasure d lam x₀ =
        boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀ ∧
      Integrable (fun ω ↦ ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹ ^ 2).toReal)
        (palmPoissonConfigMeasure d lam x₀) ∧
      (N : ℝ) * ((N : ℝ) + 1) *
          ∫ ω, ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹ ^ 2).toReal
            ∂palmPoissonConfigMeasure d lam x₀ -
        (N : ℝ) * ∫ ω, ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹).toReal
          ∂palmPoissonConfigMeasure d lam x₀ =
        boundedFhmaDelayVariance d N lam α ε r₀ θ W N₀ +
          (boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀) ^ 2 := by
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  let u : EuclideanSpace ℝ (Fin d) → ℝ := boundedFhmaInterfererFactor N α ε r₀ θ
  have hu_meas : Measurable u := measurable_boundedFhmaInterfererFactor N hα ε r₀ θ
  have hu_pos : ∀ x, 0 < u x := fun x ↦
    (boundedFhmaInterfererFactor_pos_and_le_one N hα hε hr₀ hθ x).1
  have hu_le : ∀ x, u x ≤ 1 := fun x ↦
    (boundedFhmaInterfererFactor_pos_and_le_one N hα hε hr₀ hθ x).2
  obtain ⟨hint1, hval1⟩ := integral_inv_boundedFhmaInterfererFactor_sub_one d N lam hdα hε hr₀ hθ
  obtain ⟨hint2, hval2⟩ :=
    integral_inv_sq_boundedFhmaInterfererFactor_sub_one d N lam hdα hε hr₀ hθ
  let Q := poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hae_Q :=
    ae_tprodPts_ofReal_ne_zero_poissonConfigMeasure lam volume hu_meas hu_pos hu_le hint1
  have hint1_Q :=
    integrable_inv_tprodPts_poissonConfigMeasure lam volume hu_meas hu_pos hu_le hint1
  have hval1_Q := integral_inv_tprodPts_poissonConfigMeasure lam volume hu_meas hu_pos hu_le hint1
  have hu2_pos : ∀ x, 0 < u x ^ 2 := fun x ↦ sq_pos_of_pos (hu_pos x)
  have hu2_le : ∀ x, u x ^ 2 ≤ 1 := fun x ↦ pow_le_one₀ (hu_pos x).le (hu_le x)
  have hint2_Q := integrable_inv_tprodPts_poissonConfigMeasure lam volume
    (hu_meas.pow_const 2) hu2_pos hu2_le hint2
  have hval2_Q := integral_inv_tprodPts_poissonConfigMeasure lam volume
    (hu_meas.pow_const 2) hu2_pos hu2_le hint2
  let b : ℝ := θ * (r₀ ^ α + ε) * W * N₀ / (N : ℝ)
  have hb_nn : 0 ≤ b := by
    have : 0 ≤ r₀ ^ α + ε := add_nonneg (Real.rpow_nonneg hr₀ α) hε.le
    dsimp [b]
    positivity
  have hcond_eq : ∀ ω : PointConfig (EuclideanSpace ℝ (Fin d)),
      boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω =
        ENNReal.ofReal (Real.exp (-b)) *
          (ω.erasePt x₀).tprodPts (fun x ↦ ENNReal.ofReal (u x)) := fun ω ↦ by
    simp [boundedFhmaCondSuccessProb_def, PointConfig.tprodPts_def, b, u]
  have hinv_eq : ∀ ω : PointConfig (EuclideanSpace ℝ (Fin d)),
      ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹).toReal =
        Real.exp b *
          (((ω.erasePt x₀).tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹).toReal := fun ω ↦ by
    rw [hcond_eq, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
      (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_inv_of_pos (Real.exp_pos (-b)), ← Real.exp_neg, neg_neg,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hinv2_eq : ∀ ω : PointConfig (EuclideanSpace ℝ (Fin d)),
      ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹ ^ 2).toReal =
        Real.exp (2 * b) *
          (((ω.erasePt x₀).tprodPts (fun x ↦ ENNReal.ofReal (u x ^ 2)))⁻¹).toReal := fun ω ↦ by
    have hpow : ((ω.erasePt x₀).tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹ ^ 2 =
        ((ω.erasePt x₀).tprodPts (fun x ↦ ENNReal.ofReal (u x ^ 2)))⁻¹ := by
      rw [← ENNReal.inv_pow, ← (ω.erasePt x₀).tprodPts_pow_of_le_one
        (fun x ↦ ENNReal.ofReal_le_one.mpr (hu_le x)) 2]
      congr 1
      exact (ω.erasePt x₀).tprodPts_congr fun x _ ↦
        (ENNReal.ofReal_pow (hu_pos x).le 2).symm
    rw [hcond_eq, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
      (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_inv_of_pos (Real.exp_pos (-b)), ← Real.exp_neg, neg_neg,
      mul_pow, ← ENNReal.ofReal_pow (Real.exp_nonneg _) 2, ← Real.exp_nat_mul,
      Nat.cast_ofNat, hpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hae : ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω ≠ 0 := by
    have hae_map : ∀ᵐ η ∂(palmPoissonConfigMeasure d lam x₀).map (PointConfig.erasePt x₀),
        η.tprodPts (fun x ↦ ENNReal.ofReal (u x)) ≠ 0 := by
      rwa [map_erasePt_palmPoissonConfigMeasure d lam x₀]
    have hae_erase := ae_of_ae_map (measurable_erasePt_const x₀).aemeasurable hae_map
    filter_upwards [hae_erase] with ω hω
    rw [hcond_eq]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hω
  have hm1 : Measurable fun η : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ((η.tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹).toReal :=
    (measurable_tprodPts_of_le_one hu_meas.ennreal_ofReal
      fun x ↦ ENNReal.ofReal_le_one.mpr (hu_le x)).inv.ennreal_toReal
  have hm2 : Measurable fun η : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ((η.tprodPts (fun x ↦ ENNReal.ofReal (u x ^ 2)))⁻¹).toReal :=
    (measurable_tprodPts_of_le_one (hu_meas.pow_const 2).ennreal_ofReal
      fun x ↦ ENNReal.ofReal_le_one.mpr (hu2_le x)).inv.ennreal_toReal
  have hint_P1 :
      Integrable (fun ω ↦ ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹).toReal)
        (palmPoissonConfigMeasure d lam x₀) := by
    simp_rw [hinv_eq]
    refine Integrable.const_mul ?_ _
    refine (integrable_map_measure hm1.aestronglyMeasurable
      (measurable_erasePt_const x₀).aemeasurable).mp ?_
    rwa [map_erasePt_palmPoissonConfigMeasure d lam x₀]
  have hval_P1 : (N : ℝ) * ∫ ω, ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹).toReal
      ∂palmPoissonConfigMeasure d lam x₀ =
      boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀ := by
    simp_rw [hinv_eq]
    rw [integral_const_mul,
      ← integral_map (measurable_erasePt_const x₀).aemeasurable hm1.aestronglyMeasurable,
      map_erasePt_palmPoissonConfigMeasure d lam x₀, hval1_Q, hval1, ← mul_assoc,
      mul_assoc (N : ℝ), ← Real.exp_add, boundedFhmaMeanDelay_def]
    dsimp only [b]
    congr 2
    ring
  have hint_P2 :
      Integrable (fun ω ↦ ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹ ^ 2).toReal)
        (palmPoissonConfigMeasure d lam x₀) := by
    simp_rw [hinv2_eq]
    refine Integrable.const_mul ?_ _
    refine (integrable_map_measure hm2.aestronglyMeasurable
      (measurable_erasePt_const x₀).aemeasurable).mp ?_
    rwa [map_erasePt_palmPoissonConfigMeasure d lam x₀]
  have hval_P2 :
      (N : ℝ) * ((N : ℝ) + 1) *
          ∫ ω, ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹ ^ 2).toReal
            ∂palmPoissonConfigMeasure d lam x₀ -
        (N : ℝ) * ∫ ω, ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹).toReal
          ∂palmPoissonConfigMeasure d lam x₀ =
        boundedFhmaDelayVariance d N lam α ε r₀ θ W N₀ +
          (boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀) ^ 2 := by
    rw [hval_P1]
    simp_rw [hinv2_eq]
    rw [integral_const_mul,
      ← integral_map (measurable_erasePt_const x₀).aemeasurable hm2.aestronglyMeasurable,
      map_erasePt_palmPoissonConfigMeasure d lam x₀, hval2_Q, hval2,
      ← mul_assoc ((N : ℝ) * ((N : ℝ) + 1)), mul_assoc ((N : ℝ) * ((N : ℝ) + 1)),
      ← Real.exp_add, boundedFhmaDelayVariance_def, sub_add_cancel]
    dsimp only [b]
    congr 3
    ring
  exact ⟨hae, hint_P1, hval_P1, hint_P2, hval_P2⟩

/-- Mean local delay `D_ε(N)` of FHMA under the bounded path-loss function
`l_ε(r) = κ (r^α + ε)^{-1}` for all `N ≥ 1` and `ε > 0` (Eq. 29). -/
public theorem boundedFhma_mean_local_delay (d N : ℕ) [NeZero d] [NeZero N] (lam : ℝ≥0)
    {α ε r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ)
    (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (Nat.cast : ℕ → ℝ) (boundedFhmaLocalDelayMeasure d N lam α ε r₀ θ W N₀ x₀) ∧
      ∫ n : ℕ, (n : ℝ) ∂boundedFhmaLocalDelayMeasure d N lam α ε r₀ θ W N₀ x₀ =
        boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀ := by
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  obtain ⟨hae, hint1, hval1, _, _⟩ :=
    palm_boundedFhmaCondSuccessProb_moments d N lam hdα hε hr₀ hθ hW hN₀ x₀
  obtain ⟨hint, heq⟩ :=
    integral_boundedFhmaLocalDelayMeasure_eq lam hα hε hr₀ hθ hW hN₀ x₀ hae hint1
  exact ⟨hint, heq.trans hval1⟩

/-- Local delay variance `V_ε(N)` of FHMA under the bounded path-loss function
`l_ε(r) = κ (r^α + ε)^{-1}` for all `N ≥ 1` and `ε > 0` (repaired Eq. 30). -/
public theorem boundedFhma_local_delay_variance (d N : ℕ) [NeZero d] [NeZero N] (lam : ℝ≥0)
    {α ε r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ)
    (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2)
        (boundedFhmaLocalDelayMeasure d N lam α ε r₀ θ W N₀ x₀) ∧
      ProbabilityTheory.variance (Nat.cast : ℕ → ℝ)
          (boundedFhmaLocalDelayMeasure d N lam α ε r₀ θ W N₀ x₀) =
        boundedFhmaDelayVariance d N lam α ε r₀ θ W N₀ := by
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  obtain ⟨hae, _, _, hint2, hval2⟩ :=
    palm_boundedFhmaCondSuccessProb_moments d N lam hdα hε hr₀ hθ hW hN₀ x₀
  obtain ⟨hint_mean, hmean⟩ :=
    boundedFhma_mean_local_delay d N lam hdα hε hr₀ hθ hW hN₀ x₀
  obtain ⟨hint_sq, hsq⟩ :=
    integral_sq_boundedFhmaLocalDelayMeasure_eq lam hα hε hr₀ hθ hW hN₀ x₀ hae hint2
  refine ⟨hint_sq, ?_⟩
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2
      (boundedFhmaLocalDelayMeasure d N lam α ε r₀ θ W N₀ x₀) :=
    (memLp_two_iff_integrable_sq
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable).mpr hint_sq
  rw [variance_eq_sub hmem, Pi.pow_def, hsq, hmean, hval2, add_sub_cancel_right]

/-- As-printed Eq. (30) expression for the bounded-path-loss FHMA local delay variance, which
prints `2 θ r₀^α W N₀ / N` in place of `2 θ (r₀^α + ε) W N₀ / N` inside the exponential. -/
@[expose] public def printedEq20BoundedFhmaVariance (d N : ℕ) (lam α ε r₀ θ W N₀ : ℝ) : ℝ :=
  let δ := pathLossRatio d α
  (N : ℝ) * ((N : ℝ) + 1) * Real.exp (2 * θ * r₀ ^ α * W * N₀ / (N : ℝ) +
    (2 * (N : ℝ) * ε + (2 * (N : ℝ) - 1 - δ) * θ * (r₀ ^ α + ε)) *
      lam * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ /
      ((N : ℝ) ^ δ * ((N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)) ^ (2 - δ))) -
    boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀ -
    (boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀) ^ 2

/-- Definitional expansion of `printedEq20BoundedFhmaVariance`. -/
public theorem printedEq20BoundedFhmaVariance_def (d N : ℕ) (lam α ε r₀ θ W N₀ : ℝ) :
    printedEq20BoundedFhmaVariance d N lam α ε r₀ θ W N₀ =
      let δ := pathLossRatio d α
      (N : ℝ) * ((N : ℝ) + 1) * Real.exp (2 * θ * r₀ ^ α * W * N₀ / (N : ℝ) +
        (2 * (N : ℝ) * ε + (2 * (N : ℝ) - 1 - δ) * θ * (r₀ ^ α + ε)) *
          lam * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ /
          ((N : ℝ) ^ δ * ((N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)) ^ (2 - δ))) -
        boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀ -
        (boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀) ^ 2 :=
  rfl

/-- Counterexample to printed Eq. (30) (Section III-E, `paper.tex:673`):
for every `N ≥ 1` and strictly positive `ε, θ, W, N₀`, `printedEq20BoundedFhmaVariance` is strictly
smaller than the true bounded-path-loss FHMA local delay variance `boundedFhmaDelayVariance`. -/
public theorem counterexample_boundedFhmaDelayVariance_eq20 (d N : ℕ) [NeZero N] (lam : ℝ≥0)
    {α ε r₀ θ W N₀ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (hW : 0 < W) (hN₀ : 0 < N₀) :
    printedEq20BoundedFhmaVariance d N lam α ε r₀ θ W N₀ ≠
      boundedFhmaDelayVariance d N lam α ε r₀ θ W N₀ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hpref : 0 < (N : ℝ) * ((N : ℝ) + 1) := by positivity
  have hexp_lt :
      2 * θ * r₀ ^ α * W * N₀ / (N : ℝ) < 2 * θ * (r₀ ^ α + ε) * W * N₀ / (N : ℝ) := by
    apply div_lt_div_of_pos_right _ hN0
    have hdiff :
        2 * θ * (r₀ ^ α + ε) * W * N₀ - 2 * θ * r₀ ^ α * W * N₀ = 2 * θ * ε * W * N₀ := by
      ring
    have : 0 < 2 * θ * ε * W * N₀ := by positivity
    linarith
  let δ := pathLossRatio d α
  let tail : ℝ :=
    (2 * (N : ℝ) * ε + (2 * (N : ℝ) - 1 - δ) * θ * (r₀ ^ α + ε)) *
      (lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ /
      ((N : ℝ) ^ δ * ((N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)) ^ (2 - δ))
  have hlt :
      printedEq20BoundedFhmaVariance d N lam α ε r₀ θ W N₀ <
        boundedFhmaDelayVariance d N lam α ε r₀ θ W N₀ := by
    rw [printedEq20BoundedFhmaVariance_def, boundedFhmaDelayVariance_def]
    dsimp only
    change (N : ℝ) * ((N : ℝ) + 1) * Real.exp (2 * θ * r₀ ^ α * W * N₀ / (N : ℝ) + tail) -
        boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀ -
        (boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀) ^ 2 <
      (N : ℝ) * ((N : ℝ) + 1) * Real.exp (2 * θ * (r₀ ^ α + ε) * W * N₀ / (N : ℝ) + tail) -
        boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀ -
        (boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀) ^ 2
    have h1 := Real.exp_lt_exp.mpr (add_lt_add_left hexp_lt tail)
    have h2 := mul_lt_mul_of_pos_left h1 hpref
    linarith
  exact hlt.ne

/-- Concrete numerical parameter witness (`d = 2, N = 2, λ = 1, α = 4, ε = 1, r₀ = 1, θ = 1,
W = 1, N₀ = 1`) refuting the printed thermal-noise exponent in Eq. (30). -/
public theorem counterexample_boundedFhmaDelayVariance_eq20_witness :
    printedEq20BoundedFhmaVariance 2 2 1 4 1 1 1 1 1 ≠
      boundedFhmaDelayVariance 2 2 1 4 1 1 1 1 1 :=
  counterexample_boundedFhmaDelayVariance_eq20 2 2 1
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one

/-- Measure-level refutation of printed Eq. (30): the true variance of
`boundedFhmaLocalDelayMeasure` differs from `printedEq20BoundedFhmaVariance` whenever `d < α` and
`ε, θ, W, N₀ > 0`. -/
public theorem counterexample_boundedFhmaDelayVariance_measure_ne_printed (d N : ℕ) [NeZero d]
    [NeZero N] (lam : ℝ≥0) {α ε r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hε : 0 < ε) (hr₀ : 0 ≤ r₀)
    (hθ : 0 < θ) (hW : 0 < W) (hN₀ : 0 < N₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.variance (Nat.cast : ℕ → ℝ)
        (boundedFhmaLocalDelayMeasure d N lam α ε r₀ θ W N₀ x₀) ≠
      printedEq20BoundedFhmaVariance d N lam α ε r₀ θ W N₀ := by
  rw [(boundedFhma_local_delay_variance d N lam hdα hε hr₀ hθ.le hW.le hN₀.le x₀).2]
  exact (counterexample_boundedFhmaDelayVariance_eq20 d N lam hε hθ hW hN₀).symm

private lemma boundedFhmaShift_zero_pos {N : ℕ} (hN : 2 ≤ N) {α r₀ θ : ℝ}
    (hr₀ : 0 < r₀) (hθ : 0 < θ) :
    0 < (N : ℝ) * (0 : ℝ) + ((N : ℝ) - 1) * θ * (r₀ ^ α + 0) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  have hrp : 0 < r₀ ^ α := Real.rpow_pos_of_pos hr₀ α
  have : 0 < ((N : ℝ) - 1) * θ * r₀ ^ α := by positivity
  linarith

/-- Setting `ε = 0` in `boundedFhmaMeanDelay` recovers `fhmaMeanDelay` for `N ≥ 2` (L682). -/
public theorem boundedFhmaMeanDelay_zero_eps (d : ℕ) {N : ℕ} (hN : 2 ≤ N) (lam : ℝ≥0)
    {α r₀ θ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) (W N₀ : ℝ) :
    boundedFhmaMeanDelay d N lam α 0 r₀ θ W N₀ =
      fhmaMeanDelay N (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
        (noiseConst α r₀ θ W N₀) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  have hrp : 0 < r₀ ^ α := Real.rpow_pos_of_pos hr₀ α
  let δ := pathLossRatio d α
  rw [boundedFhmaMeanDelay_def, fhmaMeanDelay_def, interferenceConst_def, noiseConst_def]
  dsimp only
  simp only [add_zero, mul_zero, zero_add]
  have hden : (((N : ℝ) - 1) * θ * r₀ ^ α) ^ (1 - δ) =
      ((N : ℝ) - 1) ^ (1 - δ) * θ ^ (1 - δ) * (r₀ ^ α) ^ (1 - δ) := by
    rw [Real.mul_rpow (by positivity) hrp.le, Real.mul_rpow hN1.le hθ.le]
  have hr_eq : (r₀ ^ α) / (r₀ ^ α) ^ (1 - δ) = r₀ ^ d := by
    have hrp1 : r₀ ^ α = (r₀ ^ α) ^ (1 : ℝ) := (Real.rpow_one _).symm
    conv_lhs => arg 1; rw [hrp1]
    dsimp [δ]
    rw [← Real.rpow_sub hrp, sub_sub_cancel, ← Real.rpow_mul hr₀.le, pathLossRatio_def,
      mul_div_cancel₀ _ hα.ne', Real.rpow_natCast]
  have hθ_eq : θ / θ ^ (1 - δ) = θ ^ δ := by
    have hθ1 : θ = θ ^ (1 : ℝ) := (Real.rpow_one _).symm
    conv_lhs => arg 1; rw [hθ1]
    rw [← Real.rpow_sub hθ, sub_sub_cancel]
  rw [hden]
  congr 2
  calc
    r₀ ^ α * θ * W * N₀ / (N : ℝ) +
        (lam : ℝ) * unitBallVolume d * r₀ ^ α * θ * sincFactor δ /
          (((N : ℝ) - 1) ^ (1 - δ) * θ ^ (1 - δ) * (r₀ ^ α) ^ (1 - δ) * (N : ℝ) ^ δ)
      = (lam : ℝ) * unitBallVolume d * (r₀ ^ α / (r₀ ^ α) ^ (1 - δ)) *
          (θ / θ ^ (1 - δ)) * sincFactor δ / (((N : ℝ) - 1) ^ (1 - δ) * (N : ℝ) ^ δ) +
        θ * r₀ ^ α * W * N₀ / (N : ℝ) := by
          field_simp [(Real.rpow_pos_of_pos hrp _).ne', (Real.rpow_pos_of_pos hθ _).ne',
            (Real.rpow_pos_of_pos hN1 _).ne',
            (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (N : ℝ)) _).ne',
            (by linarith : (N : ℝ) ≠ 0)]
          ring
    _ = (lam : ℝ) * unitBallVolume d * r₀ ^ d * θ ^ δ * sincFactor δ /
          (((N : ℝ) - 1) ^ (1 - δ) * (N : ℝ) ^ δ) + θ * r₀ ^ α * W * N₀ / (N : ℝ) := by
          rw [hr_eq, hθ_eq]

/-- Setting `ε = 0` in `boundedFhmaDelayVariance` recovers `fhmaDelayVariance` for `N ≥ 2`
(L682). -/
public theorem boundedFhmaDelayVariance_zero_eps (d : ℕ) {N : ℕ} (hN : 2 ≤ N) (lam : ℝ≥0)
    {α r₀ θ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) (W N₀ : ℝ) :
    boundedFhmaDelayVariance d N lam α 0 r₀ θ W N₀ =
      fhmaDelayVariance N (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
        (noiseConst α r₀ θ W N₀) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  have hrp : 0 < r₀ ^ α := Real.rpow_pos_of_pos hr₀ α
  let δ := pathLossRatio d α
  rw [boundedFhmaDelayVariance_def, fhmaDelayVariance_def,
    boundedFhmaMeanDelay_zero_eps d hN lam hα hr₀ hθ W N₀,
    interferenceConst_def, noiseConst_def]
  dsimp only
  simp only [add_zero, mul_zero, zero_add]
  have hden : (((N : ℝ) - 1) * θ * r₀ ^ α) ^ (2 - δ) =
      ((N : ℝ) - 1) ^ (2 - δ) * θ ^ (2 - δ) * (r₀ ^ α) ^ (2 - δ) := by
    rw [Real.mul_rpow (by positivity) hrp.le, Real.mul_rpow hN1.le hθ.le]
  have hr_eq : (r₀ ^ α) ^ 2 / (r₀ ^ α) ^ (2 - δ) = r₀ ^ d := by
    dsimp [δ]
    rw [← Real.rpow_natCast (r₀ ^ α) 2, Nat.cast_ofNat, ← Real.rpow_sub hrp,
      sub_sub_cancel, ← Real.rpow_mul hr₀.le, pathLossRatio_def,
      mul_div_cancel₀ _ hα.ne', Real.rpow_natCast]
  have hθ_eq : θ ^ 2 / θ ^ (2 - δ) = θ ^ δ := by
    rw [← Real.rpow_natCast θ 2, Nat.cast_ofNat, ← Real.rpow_sub hθ, sub_sub_cancel]
  rw [hden]
  congr 4
  calc
    2 * θ * r₀ ^ α * W * N₀ / (N : ℝ) +
        (2 * (N : ℝ) - 1 - δ) * θ * r₀ ^ α *
          (lam : ℝ) * unitBallVolume d * r₀ ^ α * θ * sincFactor δ /
          ((N : ℝ) ^ δ * (((N : ℝ) - 1) ^ (2 - δ) * θ ^ (2 - δ) * (r₀ ^ α) ^ (2 - δ)))
      = (2 * (N : ℝ) - 1 - δ) *
          ((lam : ℝ) * unitBallVolume d * ((r₀ ^ α) ^ 2 / (r₀ ^ α) ^ (2 - δ)) *
            (θ ^ 2 / θ ^ (2 - δ)) * sincFactor δ) /
          ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ)) +
        2 * (θ * r₀ ^ α * W * N₀) / (N : ℝ) := by
          field_simp [(Real.rpow_pos_of_pos hrp _).ne', (Real.rpow_pos_of_pos hθ _).ne',
            (Real.rpow_pos_of_pos hN1 _).ne',
            (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (N : ℝ)) _).ne',
            (by linarith : (N : ℝ) ≠ 0)]
          ring
    _ = (2 * (N : ℝ) - 1 - δ) *
          ((lam : ℝ) * unitBallVolume d * r₀ ^ d * θ ^ δ * sincFactor δ) /
          ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ)) +
        2 * (θ * r₀ ^ α * W * N₀) / (N : ℝ) := by
          rw [hr_eq, hθ_eq]

private lemma continuousAt_boundedFhmaShift (N : ℕ) (α r₀ θ : ℝ) :
    ContinuousAt (fun ε : ℝ ↦ (N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)) 0 := by
  fun_prop

/-- Continuity limit `lim_{ε → 0⁺} D_ε(N) = D(N)` for `N ≥ 2` (L678). -/
public theorem tendsto_boundedFhmaMeanDelay_zero (d : ℕ) {N : ℕ} (hN : 2 ≤ N) (lam : ℝ≥0)
    {α r₀ θ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) (W N₀ : ℝ) :
    Tendsto (fun ε ↦ boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀) (𝓝[>] 0)
      (𝓝 (fhmaMeanDelay N (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
        (noiseConst α r₀ θ W N₀))) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hS0 := boundedFhmaShift_zero_pos hN (α := α) hr₀ hθ
  have hden0 :
      (((N : ℝ) * (0 : ℝ) + ((N : ℝ) - 1) * θ * (r₀ ^ α + 0)) ^ (1 - pathLossRatio d α)) *
        (N : ℝ) ^ pathLossRatio d α ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hS0 _).ne' (Real.rpow_pos_of_pos hN0 _).ne'
  have hcont : ContinuousAt (fun ε ↦ boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀) 0 := by
    simp_rw [boundedFhmaMeanDelay_def]
    refine continuousAt_const.mul (Real.continuous_exp.continuousAt.comp ?_)
    refine ContinuousAt.add (by fun_prop) (ContinuousAt.div (by fun_prop) ?_ hden0)
    exact ((continuousAt_boundedFhmaShift N α r₀ θ).rpow_const (Or.inl hS0.ne')).mul
      continuousAt_const
  rw [← boundedFhmaMeanDelay_zero_eps d hN lam hα hr₀ hθ W N₀]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Continuity limit `lim_{ε → 0⁺} V_ε(N) = V(N)` for `N ≥ 2` (L678). -/
public theorem tendsto_boundedFhmaDelayVariance_zero (d : ℕ) {N : ℕ} (hN : 2 ≤ N) (lam : ℝ≥0)
    {α r₀ θ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) (W N₀ : ℝ) :
    Tendsto (fun ε ↦ boundedFhmaDelayVariance d N lam α ε r₀ θ W N₀) (𝓝[>] 0)
      (𝓝 (fhmaDelayVariance N (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
        (noiseConst α r₀ θ W N₀))) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hS0 := boundedFhmaShift_zero_pos hN (α := α) hr₀ hθ
  have hden0 :
      (N : ℝ) ^ pathLossRatio d α *
        (((N : ℝ) * (0 : ℝ) + ((N : ℝ) - 1) * θ * (r₀ ^ α + 0)) ^ (2 - pathLossRatio d α)) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hN0 _).ne' (Real.rpow_pos_of_pos hS0 _).ne'
  have hmean_lim := tendsto_boundedFhmaMeanDelay_zero d hN lam hα hr₀ hθ W N₀
  rw [← boundedFhmaMeanDelay_zero_eps d hN lam hα hr₀ hθ W N₀] at hmean_lim
  have hlead_cont : ContinuousAt
      (fun ε : ℝ ↦
        let δ := pathLossRatio d α
        (N : ℝ) * ((N : ℝ) + 1) * Real.exp (2 * θ * (r₀ ^ α + ε) * W * N₀ / (N : ℝ) +
          (2 * (N : ℝ) * ε + (2 * (N : ℝ) - 1 - δ) * θ * (r₀ ^ α + ε)) *
            (lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ /
            ((N : ℝ) ^ δ * ((N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)) ^ (2 - δ)))) 0 := by
    dsimp only
    refine continuousAt_const.mul (Real.continuous_exp.continuousAt.comp ?_)
    refine ContinuousAt.add (by fun_prop) (ContinuousAt.div (by fun_prop) ?_ hden0)
    exact continuousAt_const.mul
      ((continuousAt_boundedFhmaShift N α r₀ θ).rpow_const (Or.inl hS0.ne'))
  rw [← boundedFhmaDelayVariance_zero_eps d hN lam hα hr₀ hθ W N₀]
  simp_rw [boundedFhmaDelayVariance_def]
  exact ((hlead_cont.tendsto.mono_left nhdsWithin_le_nhds).sub hmean_lim).sub (hmean_lim.pow 2)

private lemma boundedFhmaMeanDelay_one_eq (d : ℕ) (lam : ℝ≥0) (α ε r₀ θ W N₀ : ℝ) :
    boundedFhmaMeanDelay d 1 lam α ε r₀ θ W N₀ =
      Real.exp ((r₀ ^ α + ε) * θ * W * N₀ +
        (lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor (pathLossRatio d α) /
          ε ^ (1 - pathLossRatio d α)) := by
  rw [boundedFhmaMeanDelay_def]
  simp

/-- Divergence `lim_{ε → 0⁺} D_ε(1) = +∞` at `N = 1` when `d ≥ 1`, `d < α`, `λ > 0`, `r₀ > 0`,
`θ > 0`, `W ≥ 0`, `N₀ ≥ 0` (L679). -/
public theorem tendsto_boundedFhmaMeanDelay_one_zero (d : ℕ) [NeZero d] {lam : ℝ≥0}
    (hlam : 0 < lam) {α r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 < θ)
    (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    Tendsto (fun ε ↦ boundedFhmaMeanDelay d 1 lam α ε r₀ θ W N₀) (𝓝[>] 0) atTop := by
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hδ0 : 0 < pathLossRatio d α := pathLossRatio_pos d hα
  have hδ1 : pathLossRatio d α < 1 := pathLossRatio_lt_one d hdα
  have hc := unitBallVolume_pos d
  have hs := sincFactor_pos hδ0 hδ1
  let K : ℝ := (lam : ℝ) * unitBallVolume d * r₀ ^ α * θ * sincFactor (pathLossRatio d α)
  have hK : 0 < K := by dsimp [K]; positivity
  have hlim_pow : Tendsto (fun ε : ℝ ↦ K * ε ^ (-(1 - pathLossRatio d α))) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hK (tendsto_rpow_neg_nhdsGT_zero (by linarith))
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (Real.tendsto_exp_atTop.comp hlim_pow)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [boundedFhmaMeanDelay_one_eq]
  apply Real.exp_le_exp.mpr
  have hnoise : 0 ≤ (r₀ ^ α + ε) * θ * W * N₀ := by
    have : 0 ≤ r₀ ^ α + ε := by positivity
    positivity
  have hnum : K ≤ (lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ *
      sincFactor (pathLossRatio d α) := by
    dsimp [K]
    nlinarith [mul_pos (mul_pos (NNReal.coe_pos.mpr hlam) hc) (mul_pos hθ hs)]
  have hden_pos : 0 < ε ^ (1 - pathLossRatio d α) := Real.rpow_pos_of_pos hε _
  change K * ε ^ (-(1 - pathLossRatio d α)) ≤ _
  rw [Real.rpow_neg hε.le, ← div_eq_mul_inv]
  linarith [div_le_div_of_nonneg_right hnum hden_pos.le]

/-- Divergence `lim_{ε → 0⁺} V_ε(1) = +∞` at `N = 1` when `d ≥ 1`, `d < α`, `λ > 0`, `r₀ > 0`,
`θ > 0`, `W ≥ 0`, `N₀ ≥ 0` (L679). -/
public theorem tendsto_boundedFhmaDelayVariance_one_zero (d : ℕ) [NeZero d] {lam : ℝ≥0}
    (hlam : 0 < lam) {α r₀ θ W N₀ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 < θ)
    (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    Tendsto (fun ε ↦ boundedFhmaDelayVariance d 1 lam α ε r₀ θ W N₀) (𝓝[>] 0) atTop := by
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hδ0 : 0 < pathLossRatio d α := pathLossRatio_pos d hα
  have hδ1 : pathLossRatio d α < 1 := pathLossRatio_lt_one d hdα
  have hc := unitBallVolume_pos d
  have hs := sincFactor_pos hδ0 hδ1
  let δ := pathLossRatio d α
  let K : ℝ := (lam : ℝ) * unitBallVolume d * r₀ ^ α * θ * sincFactor δ
  have hK : 0 < K := by dsimp [K]; positivity
  let c₀ : ℝ := (1 - δ) * θ * r₀ ^ α
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let E₁ : ℝ → ℝ := fun ε ↦
    (r₀ ^ α + ε) * θ * W * N₀ +
      (lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ / ε ^ (1 - δ)
  let E₂ : ℝ → ℝ := fun ε ↦
    2 * θ * (r₀ ^ α + ε) * W * N₀ +
      (2 * ε + (1 - δ) * θ * (r₀ ^ α + ε)) *
        (lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ / ε ^ (2 - δ)
  let I₁ : ℝ → ℝ := fun ε ↦
    (lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ / ε ^ (1 - δ)
  have hlim_I₁ : Tendsto I₁ (𝓝[>] 0) atTop := by
    have hpow :=
      Tendsto.const_mul_atTop hK (tendsto_rpow_neg_nhdsGT_zero (by linarith : -(1 - δ) < 0))
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hpow
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp [I₁]
    have hnum : K ≤ (lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ := by
      dsimp [K]
      nlinarith [mul_pos (mul_pos (NNReal.coe_pos.mpr hlam) hc) (mul_pos hθ hs)]
    rw [Real.rpow_neg hε.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hε _).le
  have hlim_E₁ : Tendsto E₁ (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlim_I₁
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp [E₁, I₁]
    have hnoise : 0 ≤ (r₀ ^ α + ε) * θ * W * N₀ := by
      have : 0 ≤ r₀ ^ α + ε := by positivity
      positivity
    linarith
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ 2 * Real.exp (2 * E₁ ε)) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop zero_lt_two
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop zero_lt_two hlim_E₁))
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlim_rhs
  have hev_E₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ E₁ ε :=
    hlim_E₁.eventually (eventually_ge_atTop 1)
  have hev_I₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ I₁ ε :=
    hlim_I₁.eventually (eventually_ge_atTop 1)
  have hev_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c₀ / 4 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hev_E₁, hev_I₁, hev_small] with
    ε (hε : 0 < ε) hE₁ hI₁ hsmall
  have hvar_eq : boundedFhmaDelayVariance d 1 lam α ε r₀ θ W N₀ =
      2 * Real.exp (E₂ ε) - Real.exp (E₁ ε) - Real.exp (2 * E₁ ε) := by
    rw [boundedFhmaDelayVariance_def, boundedFhmaMeanDelay_one_eq]
    dsimp only [E₁, E₂, δ]
    rw [← Real.exp_nat_mul]
    push_cast
    norm_num
  have hE₂_ge : 2 * E₁ ε + 1 ≤ E₂ ε := by
    have hA_pos : 0 < (lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ := by
      have : 0 < r₀ ^ α + ε := by positivity
      positivity
    have hfac : 4 * ε ≤ 2 * ε + (1 - δ) * θ * (r₀ ^ α + ε) := by
      have : 0 < (1 - δ) * θ * ε := by positivity
      dsimp [c₀] at hsmall
      linarith
    have hpow_split : ε ^ (2 - δ) = ε * ε ^ (1 - δ) := by
      have h21 : 2 - δ = 1 + (1 - δ) := by ring
      rw [h21, Real.rpow_add hε, Real.rpow_one]
    have hquot : 4 * I₁ ε ≤
        (2 * ε + (1 - δ) * θ * (r₀ ^ α + ε)) *
          ((lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ) / ε ^ (2 - δ) := by
      dsimp [I₁]
      rw [hpow_split]
      have hden1 : 0 < ε ^ (1 - δ) := Real.rpow_pos_of_pos hε _
      have hden2 : 0 < ε * ε ^ (1 - δ) := mul_pos hε hden1
      calc
        4 * ((lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ / ε ^ (1 - δ))
            = (4 * ε) * ((lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ) /
                (ε * ε ^ (1 - δ)) := by
              field_simp [hε.ne', hden1.ne']
        _ ≤ (2 * ε + (1 - δ) * θ * (r₀ ^ α + ε)) *
              ((lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ) /
              (ε * ε ^ (1 - δ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hA_pos.le) hden2.le
    have hquot' : 4 * I₁ ε ≤
        (2 * ε + (1 - δ) * θ * (r₀ ^ α + ε)) *
          (lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ / ε ^ (2 - δ) := by
      simpa only [mul_assoc] using hquot
    have hnoise_eq : 2 * θ * (r₀ ^ α + ε) * W * N₀ = 2 * ((r₀ ^ α + ε) * θ * W * N₀) := by ring
    have hdist : 2 * E₁ ε = 2 * ((r₀ ^ α + ε) * θ * W * N₀) + 2 * I₁ ε := by
      dsimp [E₁, I₁]
      ring
    rw [hdist]
    dsimp [E₂]
    linarith [hnoise_eq, hquot', show 1 ≤ I₁ ε from hI₁]
  have hexp_e : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : 2 * Real.exp (2 * E₁ ε) ≤ Real.exp (E₂ ε) := by
    calc
      2 * Real.exp (2 * E₁ ε) ≤ Real.exp 1 * Real.exp (2 * E₁ ε) :=
        mul_le_mul_of_nonneg_right hexp_e (Real.exp_nonneg _)
      _ = Real.exp (2 * E₁ ε + 1) := by rw [← Real.exp_add, add_comm]
      _ ≤ Real.exp (E₂ ε) := Real.exp_le_exp.mpr hE₂_ge
  have hexp1 : Real.exp (E₁ ε) ≤ Real.exp (2 * E₁ ε) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [hvar_eq]
  linarith

/-- Small-`ε` asymptotic equivalence `D_ε(1) ~ exp(θ r₀^α W N₀ + λ c_d r₀^α θ C(δ) / ε^{1 - δ})`
as `ε → 0⁺` at `N = 1` (Eq. 31). -/
public theorem boundedFhmaMeanDelay_one_isEquivalent (d : ℕ) [NeZero d] (lam : ℝ≥0)
    {α : ℝ} (hdα : (d : ℝ) < α) (r₀ θ W N₀ : ℝ) :
    IsEquivalent (𝓝[>] 0)
      (fun ε ↦ boundedFhmaMeanDelay d 1 lam α ε r₀ θ W N₀)
      (fun ε ↦ Real.exp (θ * r₀ ^ α * W * N₀ +
        (lam : ℝ) * unitBallVolume d * r₀ ^ α * θ * sincFactor (pathLossRatio d α) /
          ε ^ (1 - pathLossRatio d α))) := by
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hδ0 : 0 < pathLossRatio d α := pathLossRatio_pos d hα
  let δ := pathLossRatio d α
  rw [isEquivalent_iff_tendsto_one (Eventually.of_forall fun _ ↦ (Real.exp_pos _).ne')]
  have hlim_pow : Tendsto (fun ε : ℝ ↦ ε ^ δ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun ε : ℝ ↦ ε ^ δ :=
      continuous_id.rpow_const fun _ ↦ Or.inr hδ0.le
    have hlim0 : Tendsto (fun ε : ℝ ↦ ε ^ δ) (𝓝 0) (𝓝 0) := by
      convert (hc.continuousAt (x := (0 : ℝ))).tendsto
      exact (Real.zero_rpow hδ0.ne').symm
    exact hlim0.mono_left nhdsWithin_le_nhds
  have hlim_arg :
      Tendsto (fun ε : ℝ ↦
        ε * θ * W * N₀ +
          (lam : ℝ) * unitBallVolume d * θ * sincFactor δ * ε ^ δ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ε * θ * W * N₀) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun ε : ℝ ↦ ε * θ * W * N₀ := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ ↦
        (lam : ℝ) * unitBallVolume d * θ * sincFactor δ * ε ^ δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlim_pow.const_mul ((lam : ℝ) * unitBallVolume d * θ * sincFactor δ)
    simpa using h1.add h2
  have hlim_exp := (Real.continuous_exp.continuousAt.tendsto.comp hlim_arg)
  rw [Real.exp_zero] at hlim_exp
  refine hlim_exp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [Function.comp_apply, Pi.div_apply, δ]
  rw [boundedFhmaMeanDelay_one_eq, ← Real.exp_sub]
  congr 1
  have hdiv_rpow : ε / ε ^ (1 - pathLossRatio d α) = ε ^ pathLossRatio d α := by
    have h1 : ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
    conv_lhs => arg 1; rw [h1]
    rw [← Real.rpow_sub hε, sub_sub_cancel]
  have hsplit :
      (lam : ℝ) * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor (pathLossRatio d α) /
        ε ^ (1 - pathLossRatio d α) =
      (lam : ℝ) * unitBallVolume d * r₀ ^ α * θ * sincFactor (pathLossRatio d α) /
        ε ^ (1 - pathLossRatio d α) +
      (lam : ℝ) * unitBallVolume d * θ * sincFactor (pathLossRatio d α) *
        (ε / ε ^ (1 - pathLossRatio d α)) := by
    ring
  rw [hsplit, hdiv_rpow]
  ring

end Papers.arxiv_1304_1851
