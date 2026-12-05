module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhong, Wenyi Zhang, Martin Haenggi,
   "Managing Interference Correlation Through Random Medium Access", arXiv:1304.1851 (v1),
   https://arxiv.org/abs/1304.1851, DOI: https://doi.org/10.1109/TWC.2013.122313.131613.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Poisson Bipolar Network Geometry, Path-Loss Models, Palm Law, and Closed-Form Delay Formulas

Core definitions and structural properties for the Poisson bipolar wireless network model under
frequency-hopping multiple access (FHMA) and slotted ALOHA, proved under standard Lean axioms.

## Main declarations

- Spatial geometry, path-loss models, and network constants:
  `unitBallVolume`, `unboundedPathLoss`, `boundedPathLoss`, `pathLossRatio`, `sincFactor`,
  `interferenceConst`, `noiseConst`, `spectralEfficiency`.
- Palm Poisson point configuration law and Slivnyak reduction:
  `palmPoissonConfigMeasure`, `ae_erasePt_insertPt_poissonConfigMeasure`,
  `map_erasePt_palmPoissonConfigMeasure`, `ae_zero_notMem_erasePt_palmPoissonConfigMeasure`.
- Interferer thinning factors and conditional single-slot success probabilities:
  `fhmaInterfererFactor`, `alohaInterfererFactor`, `boundedFhmaInterfererFactor`,
  `fhmaCondSuccessProb`, `alohaCondSuccessProb`, `boundedFhmaCondSuccessProb`.
- Closed-form mean and variance expressions:
  `fhmaMeanDelay`, `fhmaDelayVariance`, `alohaMeanDelay`, `alohaDelayVariance`,
  `boundedFhmaMeanDelay`, `boundedFhmaDelayVariance`.

## Source correspondence

- `paper.tex`, Section II (`\label{sec:model}`, L170–255) and
  Section III-E (`\label{sec:bounded}`, L654–683): `unitBallVolume`, `unboundedPathLoss`,
  `boundedPathLoss`, `spectralEfficiency`, `palmPoissonConfigMeasure`.
- Section III-A & III-B (`\label{sec:mean_var}`, L263–555): `pathLossRatio`, `sincFactor`,
  `interferenceConst`, `noiseConst` (L276, L332); conditional success probabilities
  `fhmaCondSuccessProb` (Eq. 6, `\label{equ:succ}`) and `alohaCondSuccessProb` (Eq. 15,
  `\label{equ:succ_aloha}`); closed-form expressions `fhmaMeanDelay` (Eq. 5),
  `fhmaDelayVariance` (Eq. 11), `alohaMeanDelay` (Eq. 14), `alohaDelayVariance` (Eq. 17),
  `boundedFhmaMeanDelay` (Eq. 29), and `boundedFhmaDelayVariance` (Eq. 30, corrected; see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1304_1851

/-! ### 1. Spatial geometry, path-loss functions, and network constants -/

/-- Volume `c_d = |b(o, 1)|` of the unit Euclidean ball in `ℝ^d`. -/
@[expose] def unitBallVolume (d : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1)

/-- Definitional expansion of `unitBallVolume`. -/
theorem unitBallVolume_def (d : ℕ) :
    unitBallVolume d = (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) :=
  rfl

/-- The unit Euclidean ball in `ℝ^d` has strictly positive finite volume for every `d : ℕ`. -/
theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  rw [unitBallVolume_def]
  exact ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).ne'
    measure_ball_lt_top.ne

/-- Nontriviality of `EuclideanSpace ℝ (Fin d)` when `d ≥ 1`. -/
theorem nontrivial_euclideanSpace_of_neZero (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
  rw [finrank_euclideanSpace_fin]
  exact Nat.pos_of_ne_zero (NeZero.ne d)

/-- Volume of any Euclidean ball `ball x r` in `ℝ^d` (`d ≥ 1`, `r ≥ 0`) in terms of
`unitBallVolume d`. -/
theorem volume_ball_eq (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (ball x r) =
      ENNReal.ofReal (unitBallVolume d * r ^ d) := by
  have := nontrivial_euclideanSpace_of_neZero d
  rw [Measure.addHaar_ball volume x hr, finrank_euclideanSpace_fin, unitBallVolume_def,
    measureReal_def, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal measure_ball_lt_top.ne, mul_comm]

/-- Relation `d * c_d = volume.toSphere.real univ` between the unit ball volume and the surface
measure induced on the unit sphere in `ℝ^d` (`d ≥ 1`). -/
theorem natCast_mul_unitBallVolume (d : ℕ) [NeZero d] :
    (d : ℝ) * unitBallVolume d =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ := by
  have := nontrivial_euclideanSpace_of_neZero d
  rw [(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere_real_apply_univ,
    finrank_euclideanSpace_fin, unitBallVolume_def]

/-- Unbounded power-law path-loss function `l(r) = κ r^{-α}`. -/
@[expose] def unboundedPathLoss (κ α r : ℝ) : ℝ :=
  κ * r ^ (-α)

/-- Unapplied definitional equation for `unboundedPathLoss`. -/
theorem unboundedPathLoss_def : unboundedPathLoss = fun κ α r ↦ κ * r ^ (-α) :=
  rfl

/-- Pointwise evaluation of `unboundedPathLoss`. -/
@[simp, grind =]
theorem unboundedPathLoss_apply (κ α r : ℝ) : unboundedPathLoss κ α r = κ * r ^ (-α) :=
  rfl

/-- Bounded power-law path-loss function `l_ε(r) = κ (r^α + ε)^{-1}`. -/
@[expose] def boundedPathLoss (κ α ε r : ℝ) : ℝ :=
  κ * (r ^ α + ε)⁻¹

/-- Unapplied definitional equation for `boundedPathLoss`. -/
theorem boundedPathLoss_def : boundedPathLoss = fun κ α ε r ↦ κ * (r ^ α + ε)⁻¹ :=
  rfl

/-- Pointwise evaluation of `boundedPathLoss`. -/
@[simp, grind =]
theorem boundedPathLoss_apply (κ α ε r : ℝ) : boundedPathLoss κ α ε r = κ * (r ^ α + ε)⁻¹ :=
  rfl

/-- At `ε = 0` and `r > 0`, bounded path loss coincides with unbounded path loss. -/
theorem boundedPathLoss_zero_eps (κ α : ℝ) {r : ℝ} (hr : 0 < r) :
    boundedPathLoss κ α 0 r = unboundedPathLoss κ α r := by
  simp [Real.rpow_neg hr.le]

/-- As `ε → 0⁺`, `boundedPathLoss κ α ε r` converges to `unboundedPathLoss κ α r` for `r > 0`. -/
theorem tendsto_boundedPathLoss_nhdsGT_zero (κ α : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε ↦ boundedPathLoss κ α ε r) (𝓝[>] 0) (𝓝 (unboundedPathLoss κ α r)) := by
  rw [← boundedPathLoss_zero_eps κ α hr]
  have hne : r ^ α + (0 : ℝ) ≠ 0 := by simp [(Real.rpow_pos_of_pos hr α).ne']
  have hcont : ContinuousAt (fun ε : ℝ ↦ boundedPathLoss κ α ε r) 0 := by
    simp only [boundedPathLoss_apply]
    exact continuousAt_const.mul ((continuousAt_const.add continuousAt_id).inv₀ hne)
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Dimension-to-path-loss-exponent ratio `δ = d / α`. -/
@[expose] def pathLossRatio (d : ℕ) (α : ℝ) : ℝ :=
  (d : ℝ) / α

/-- Definitional expansion of `pathLossRatio`. -/
theorem pathLossRatio_def (d : ℕ) (α : ℝ) : pathLossRatio d α = (d : ℝ) / α :=
  rfl

/-- At `d = 0`, `pathLossRatio 0 α` vanishes. -/
@[simp]
theorem pathLossRatio_zero_left (α : ℝ) : pathLossRatio 0 α = 0 := by
  simp [pathLossRatio_def]

/-- Positivity of `pathLossRatio d α` when `d ≥ 1` and `0 < α`. -/
theorem pathLossRatio_pos (d : ℕ) [NeZero d] {α : ℝ} (hα : 0 < α) :
    0 < pathLossRatio d α := by
  rw [pathLossRatio_def]
  exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))) hα

/-- Upper bound `pathLossRatio d α < 1` whenever `(d : ℝ) < α`. -/
theorem pathLossRatio_lt_one (d : ℕ) {α : ℝ} (hdα : (d : ℝ) < α) :
    pathLossRatio d α < 1 := by
  rw [pathLossRatio_def]
  exact (div_lt_one ((Nat.cast_nonneg d).trans_lt hdα)).mpr hdα

/-- Stability / sinc constant `C(δ) = Γ(1 + δ) Γ(1 - δ)`. -/
@[expose] def sincFactor (δ : ℝ) : ℝ :=
  Real.Gamma (1 + δ) * Real.Gamma (1 - δ)

/-- Definitional expansion of `sincFactor`. -/
theorem sincFactor_def (δ : ℝ) : sincFactor δ = Real.Gamma (1 + δ) * Real.Gamma (1 - δ) :=
  rfl

/-- At `δ = 0`, `sincFactor 0 = 1`. -/
@[simp]
theorem sincFactor_zero : sincFactor 0 = 1 := by
  simp [sincFactor_def]

/-- Euler reflection identity `C(δ) = π δ / sin(π δ)` for `0 < δ < 1`. -/
theorem sincFactor_eq_pi_mul_div_sin {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    sincFactor δ = Real.pi * δ / Real.sin (Real.pi * δ) := by
  rw [sincFactor_def, add_comm (1 : ℝ) δ, Real.Gamma_add_one hδ0.ne', mul_assoc,
    Real.Gamma_mul_Gamma_one_sub]
  ring

/-- Normalized-sinc representation `C(δ) = (Real.sinc (π * δ))⁻¹` for `0 < δ < 1`. -/
theorem sincFactor_eq_inv_sinc_pi_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    sincFactor δ = (Real.sinc (Real.pi * δ))⁻¹ := by
  have hx : Real.pi * δ ≠ 0 := mul_ne_zero Real.pi_ne_zero hδ0.ne'
  rw [sincFactor_eq_pi_mul_div_sin hδ0 hδ1, Real.sinc_apply,
    ite_eq_right_iff.mpr fun h ↦ (hx h).elim, inv_div]

/-- Strict inequality `1 < sincFactor δ` for `0 < δ < 1`. -/
theorem one_lt_sincFactor {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 1 < sincFactor δ := by
  have hx0 : 0 < Real.pi * δ := mul_pos Real.pi_pos hδ0
  have hxpi : Real.pi * δ < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hδ1
  rw [sincFactor_eq_pi_mul_div_sin hδ0 hδ1]
  exact (one_lt_div (Real.sin_pos_of_pos_of_lt_pi hx0 hxpi)).mpr (Real.sin_lt hx0)

/-- Strict positivity `0 < sincFactor δ` for `0 < δ < 1`. -/
theorem sincFactor_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < sincFactor δ :=
  zero_lt_one.trans (one_lt_sincFactor hδ0 hδ1)

/-- Spatial interference constant `A = λ c_d r₀^d θ^δ C(δ)`. -/
@[expose] def interferenceConst (d : ℕ) (lam α r₀ θ : ℝ) : ℝ :=
  lam * unitBallVolume d * r₀ ^ d * θ ^ pathLossRatio d α * sincFactor (pathLossRatio d α)

/-- Definitional expansion of `interferenceConst`. -/
theorem interferenceConst_def (d : ℕ) (lam α r₀ θ : ℝ) :
    interferenceConst d lam α r₀ θ =
      lam * unitBallVolume d * r₀ ^ d * θ ^ pathLossRatio d α *
        sincFactor (pathLossRatio d α) :=
  rfl

/-- At zero intensity `lam = 0`, `interferenceConst` vanishes. -/
@[simp]
theorem interferenceConst_zero_lam (d : ℕ) (α r₀ θ : ℝ) :
    interferenceConst d 0 α r₀ θ = 0 := by
  simp [interferenceConst_def]

/-- Strict positivity of `interferenceConst` for `d ≥ 1`, `lam > 0`, `d < α`, `r₀ > 0`, `θ > 0`. -/
theorem interferenceConst_pos (d : ℕ) [NeZero d] {lam α r₀ θ : ℝ}
    (hlam : 0 < lam) (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 < θ) :
    0 < interferenceConst d lam α r₀ θ := by
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hδ0 : 0 < pathLossRatio d α := pathLossRatio_pos d hα
  have hδ1 : pathLossRatio d α < 1 := pathLossRatio_lt_one d hdα
  rw [interferenceConst_def]
  have hc := unitBallVolume_pos d
  have hs := sincFactor_pos hδ0 hδ1
  positivity

/-- Nonnegativity of `interferenceConst` for `d ≥ 1`, `lam ≥ 0`, `d < α`, `r₀ ≥ 0`, `θ ≥ 0`. -/
theorem interferenceConst_nonneg (d : ℕ) [NeZero d] {lam α r₀ θ : ℝ}
    (hlam : 0 ≤ lam) (hdα : (d : ℝ) < α) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ) :
    0 ≤ interferenceConst d lam α r₀ θ := by
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hδ0 : 0 < pathLossRatio d α := pathLossRatio_pos d hα
  have hδ1 : pathLossRatio d α < 1 := pathLossRatio_lt_one d hdα
  rw [interferenceConst_def]
  have hc := (unitBallVolume_pos d).le
  have hs := (sincFactor_pos hδ0 hδ1).le
  positivity

/-- Thermal noise constant `B = θ r₀^α W N₀`. -/
@[expose] def noiseConst (α r₀ θ W N₀ : ℝ) : ℝ :=
  θ * r₀ ^ α * W * N₀

/-- Definitional expansion of `noiseConst`. -/
theorem noiseConst_def (α r₀ θ W N₀ : ℝ) :
    noiseConst α r₀ θ W N₀ = θ * r₀ ^ α * W * N₀ :=
  rfl

/-- In the noise-free limit `N₀ = 0`, `noiseConst` vanishes. -/
@[simp]
theorem noiseConst_zero_right (α r₀ θ W : ℝ) : noiseConst α r₀ θ W 0 = 0 := by
  simp [noiseConst_def]

/-- Nonnegativity of `noiseConst` for nonnegative `θ, r₀, W, N₀`. -/
theorem noiseConst_nonneg {α r₀ θ W N₀ : ℝ}
    (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    0 ≤ noiseConst α r₀ θ W N₀ := by
  rw [noiseConst_def]
  positivity

/-- Strict positivity of `noiseConst` when `r₀, θ, W, N₀ > 0`. -/
theorem noiseConst_pos {α r₀ θ W N₀ : ℝ}
    (hr₀ : 0 < r₀) (hθ : 0 < θ) (hW : 0 < W) (hN₀ : 0 < N₀) :
    0 < noiseConst α r₀ θ W N₀ := by
  rw [noiseConst_def]
  positivity

/-- Spectral efficiency / slot-duration normalization factor `log_2(1 + θ)`. -/
@[expose] def spectralEfficiency (θ : ℝ) : ℝ :=
  Real.logb 2 (1 + θ)

/-- Definitional expansion of `spectralEfficiency`. -/
theorem spectralEfficiency_def (θ : ℝ) : spectralEfficiency θ = Real.logb 2 (1 + θ) :=
  rfl

/-- At `θ = 0`, `spectralEfficiency 0 = 0`. -/
@[simp]
theorem spectralEfficiency_zero : spectralEfficiency 0 = 0 := by
  simp [spectralEfficiency_def]

/-- Natural-logarithm ratio representation `spectralEfficiency θ = log (1 + θ) / log 2`. -/
theorem spectralEfficiency_eq_log_div_log_two (θ : ℝ) :
    spectralEfficiency θ = Real.log (1 + θ) / Real.log 2 := by
  rw [spectralEfficiency_def, Real.logb]

/-- Strict positivity of `spectralEfficiency θ` for `θ > 0`. -/
theorem spectralEfficiency_pos {θ : ℝ} (hθ : 0 < θ) : 0 < spectralEfficiency θ := by
  rw [spectralEfficiency_def]
  exact Real.logb_pos (by norm_num) (by linarith)

/-! ### 2. Palm Poisson configuration law and Slivnyak reduction -/

/-- Palm law `ℙ^{x₀}` of the homogeneous Poisson point process of intensity `lam` on `ℝ^d`
conditioned on containing the desired transmitter `x₀`, realized via Slivnyak point insertion. -/
@[expose] def palmPoissonConfigMeasure (d : ℕ) (lam : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Measure (PointConfig (EuclideanSpace ℝ (Fin d))) :=
  (poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d)))).map
    (PointConfig.insertPt x₀)

/-- Definitional expansion of `palmPoissonConfigMeasure`. -/
theorem palmPoissonConfigMeasure_def (d : ℕ) (lam : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    palmPoissonConfigMeasure d lam x₀ =
      (poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d)))).map
        (PointConfig.insertPt x₀) :=
  rfl

private lemma measurable_insertPt_const {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (x₀ : S) :
    Measurable (PointConfig.insertPt x₀) :=
  measurable_insertPt_pair.comp (measurable_const.prodMk measurable_id)

private lemma measurable_erasePt_const {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (x₀ : S) :
    Measurable (PointConfig.erasePt x₀) :=
  measurable_erasePt_pair.comp (measurable_const.prodMk measurable_id)

/-- The Palm configuration measure `palmPoissonConfigMeasure d lam x₀` is a probability measure. -/
instance instIsProbabilityMeasurePalmPoissonConfigMeasure (d : ℕ) (lam : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (palmPoissonConfigMeasure d lam x₀) :=
  ⟨by
    rw [palmPoissonConfigMeasure_def,
      Measure.map_apply (measurable_insertPt_const x₀) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-- Under the homogeneous Poisson point process on `ℝ^d` (`d ≥ 1`), `x₀ ∉ ω.pts` almost surely, so
deleting `x₀` after inserting `x₀` recovers `ω` almost everywhere. -/
theorem ae_erasePt_insertPt_poissonConfigMeasure (d : ℕ) [NeZero d] (lam : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (ω.insertPt x₀).erasePt x₀ = ω := by
  have := nontrivial_euclideanSpace_of_neZero d
  have hmem :
      poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d)))
        {ω | x₀ ∈ ω.pts} = 0 :=
    poissonConfigMeasure_mem_pts lam (volume : Measure (EuclideanSpace ℝ (Fin d))) x₀
  filter_upwards [compl_mem_ae_iff.mpr hmem] with ω hω
  exact PointConfig.erasePt_insertPt_of_notMem hω

/-- Slivnyak's theorem on `PointConfig (ℝ^d)` (`d ≥ 1`): under the Palm law at `x₀`, the residual
interferer configuration `ω.erasePt x₀` (`Φ \ {x₀}`) has the exact homogeneous Poisson law. -/
theorem map_erasePt_palmPoissonConfigMeasure (d : ℕ) [NeZero d] (lam : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (palmPoissonConfigMeasure d lam x₀).map (PointConfig.erasePt x₀) =
      poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [palmPoissonConfigMeasure_def,
    Measure.map_map (measurable_erasePt_const x₀) (measurable_insertPt_const x₀)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  exact ae_erasePt_insertPt_poissonConfigMeasure d lam x₀

/-- Almost surely under `palmPoissonConfigMeasure d lam x₀` (`d ≥ 1`), the receiver at the origin
is not occupied by any interferer in `Φ \ {x₀}`. -/
theorem ae_zero_notMem_erasePt_palmPoissonConfigMeasure (d : ℕ) [NeZero d] (lam : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      (0 : EuclideanSpace ℝ (Fin d)) ∉ (ω.erasePt x₀).pts := by
  have := nontrivial_euclideanSpace_of_neZero d
  have h0 :
      poissonConfigMeasure lam (volume : Measure (EuclideanSpace ℝ (Fin d)))
        {η | (0 : EuclideanSpace ℝ (Fin d)) ∈ η.pts} = 0 :=
    poissonConfigMeasure_mem_pts lam (volume : Measure (EuclideanSpace ℝ (Fin d))) 0
  have hmeas : MeasurableSet {η : PointConfig (EuclideanSpace ℝ (Fin d)) | 0 ∈ η.pts} :=
    measurableSet_mem_pts.preimage (measurable_const.prodMk measurable_id)
  rw [ae_iff]
  have hset :
      {ω : PointConfig (EuclideanSpace ℝ (Fin d)) | ¬(0 : EuclideanSpace ℝ (Fin d)) ∉
        (ω.erasePt x₀).pts} =
      PointConfig.erasePt x₀ ⁻¹' {η : PointConfig (EuclideanSpace ℝ (Fin d)) | 0 ∈ η.pts} := by
    ext ω
    simp
  rw [hset, ← Measure.map_apply (measurable_erasePt_const x₀) hmeas,
    map_erasePt_palmPoissonConfigMeasure]
  exact h0

/-! ### 3. Interferer thinning factors and conditional single-slot success probabilities -/

/-- Nonsingular rational form of the per-interferer FHMA thinning factor
`(‖x‖^α + ((N - 1)/N) θ r₀^α) / (‖x‖^α + θ r₀^α)`. -/
@[expose] def fhmaInterfererFactor {d : ℕ} (N : ℕ) (α r₀ θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖x‖ ^ α + ((N : ℝ) - 1) / (N : ℝ) * (θ * r₀ ^ α)) / (‖x‖ ^ α + θ * r₀ ^ α)

/-- Definitional expansion of `fhmaInterfererFactor`. -/
theorem fhmaInterfererFactor_def {d : ℕ} (N : ℕ) (α r₀ θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fhmaInterfererFactor N α r₀ θ x =
      (‖x‖ ^ α + ((N : ℝ) - 1) / (N : ℝ) * (θ * r₀ ^ α)) / (‖x‖ ^ α + θ * r₀ ^ α) :=
  rfl

/-- For `x ≠ 0` (`‖x‖ > 0`), `fhmaInterfererFactor` equals the negative-exponent expression
`(1 / N) * (1 / (1 + θ r₀^α ‖x‖^{-α})) + (N - 1) / N`. -/
theorem fhmaInterfererFactor_eq_of_ne_zero {d : ℕ} (N : ℕ) [NeZero N] {α r₀ θ : ℝ}
    (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    fhmaInterfererFactor N α r₀ θ x =
      (1 / (N : ℝ)) * (1 / (1 + θ * r₀ ^ α * ‖x‖ ^ (-α))) + ((N : ℝ) - 1) / (N : ℝ) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxp : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos hnx α
  have hc : 0 ≤ θ * r₀ ^ α := mul_nonneg hθ (Real.rpow_pos_of_pos hr₀ α).le
  have hden1 : ‖x‖ ^ α + θ * r₀ ^ α ≠ 0 := (add_pos_of_pos_of_nonneg hxp hc).ne'
  have hden2 : 1 + θ * r₀ ^ α * ‖x‖ ^ (-α) ≠ 0 := by
    have : 0 ≤ θ * r₀ ^ α * ‖x‖ ^ (-α) := by positivity
    linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [fhmaInterfererFactor_def, Real.rpow_neg hnx.le]
  field_simp [hden1, hden2, hxp.ne', hN0]
  ring

/-- Measurability of `fhmaInterfererFactor` for `0 < α`. -/
theorem measurable_fhmaInterfererFactor {d : ℕ} (N : ℕ) {α : ℝ} (hα : 0 < α) (r₀ θ : ℝ) :
    Measurable (fhmaInterfererFactor (d := d) N α r₀ θ) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ α :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hα.le
  unfold fhmaInterfererFactor
  exact (hcont.measurable.add measurable_const).div (hcont.measurable.add measurable_const)

/-- Nonnegativity and upper bound `0 ≤ fhmaInterfererFactor ≤ 1` for `N ≥ 1`, `r₀ > 0`, `θ ≥ 0`. -/
theorem fhmaInterfererFactor_mem_Icc {d : ℕ} (N : ℕ) [NeZero N] {α r₀ θ : ℝ}
    (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (x : EuclideanSpace ℝ (Fin d)) :
    fhmaInterfererFactor N α r₀ θ x ∈ Icc 0 1 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hq0 : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := div_nonneg (by linarith) hN0.le
  have hq1 : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := (div_le_one hN0).mpr (by linarith)
  have hc : 0 ≤ θ * r₀ ^ α := mul_nonneg hθ (Real.rpow_pos_of_pos hr₀ α).le
  have hx : 0 ≤ ‖x‖ ^ α := Real.rpow_nonneg (norm_nonneg x) α
  rw [fhmaInterfererFactor_def, mem_Icc]
  by_cases hden : ‖x‖ ^ α + θ * r₀ ^ α = 0
  · rw [hden, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · have hden_pos : 0 < ‖x‖ ^ α + θ * r₀ ^ α :=
      lt_of_le_of_ne (add_nonneg hx hc) (Ne.symm hden)
    refine ⟨div_nonneg (by positivity) hden_pos.le, (div_le_one hden_pos).mpr ?_⟩
    nlinarith

/-- Strict positivity `0 < fhmaInterfererFactor` when `N ≥ 2`, `r₀ > 0`, `θ > 0`. -/
theorem fhmaInterfererFactor_pos {d : ℕ} {N : ℕ} (hN : 2 ≤ N) {α r₀ θ : ℝ}
    (hr₀ : 0 < r₀) (hθ : 0 < θ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < fhmaInterfererFactor N α r₀ θ x := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hq : 0 < ((N : ℝ) - 1) / (N : ℝ) := div_pos (by linarith) hN0
  have hx : 0 ≤ ‖x‖ ^ α := Real.rpow_nonneg (norm_nonneg x) α
  have hcp : 0 < θ * r₀ ^ α := mul_pos hθ (Real.rpow_pos_of_pos hr₀ α)
  rw [fhmaInterfererFactor_def]
  exact div_pos (add_pos_of_nonneg_of_pos hx (mul_pos hq hcp))
    (add_pos_of_nonneg_of_pos hx hcp)

/-- Nonsingular rational form of the per-interferer ALOHA thinning factor
`(‖x‖^α + (1 - p) θ r₀^α) / (‖x‖^α + θ r₀^α)`. -/
@[expose] def alohaInterfererFactor {d : ℕ} (α r₀ θ p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖x‖ ^ α + (1 - p) * (θ * r₀ ^ α)) / (‖x‖ ^ α + θ * r₀ ^ α)

/-- Definitional expansion of `alohaInterfererFactor`. -/
theorem alohaInterfererFactor_def {d : ℕ} (α r₀ θ p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alohaInterfererFactor α r₀ θ p x =
      (‖x‖ ^ α + (1 - p) * (θ * r₀ ^ α)) / (‖x‖ ^ α + θ * r₀ ^ α) :=
  rfl

/-- For `x ≠ 0`, `alohaInterfererFactor` equals `p / (1 + θ r₀^α ‖x‖^{-α}) + 1 - p`. -/
theorem alohaInterfererFactor_eq_of_ne_zero {d : ℕ} {α r₀ θ p : ℝ}
    (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    alohaInterfererFactor α r₀ θ p x =
      p / (1 + θ * r₀ ^ α * ‖x‖ ^ (-α)) + 1 - p := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxp : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos hnx α
  have hc : 0 ≤ θ * r₀ ^ α := mul_nonneg hθ (Real.rpow_pos_of_pos hr₀ α).le
  have hden1 : ‖x‖ ^ α + θ * r₀ ^ α ≠ 0 := (add_pos_of_pos_of_nonneg hxp hc).ne'
  have hden2 : 1 + θ * r₀ ^ α * ‖x‖ ^ (-α) ≠ 0 := by
    have : 0 ≤ θ * r₀ ^ α * ‖x‖ ^ (-α) := by positivity
    linarith
  rw [alohaInterfererFactor_def, Real.rpow_neg hnx.le]
  field_simp [hden1, hden2, hxp.ne']
  ring

/-- Measurability of `alohaInterfererFactor` for `0 < α`. -/
theorem measurable_alohaInterfererFactor {d : ℕ} {α : ℝ} (hα : 0 < α) (r₀ θ p : ℝ) :
    Measurable (alohaInterfererFactor (d := d) α r₀ θ p) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ α :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hα.le
  unfold alohaInterfererFactor
  exact (hcont.measurable.add measurable_const).div (hcont.measurable.add measurable_const)

/-- Bounds `0 ≤ alohaInterfererFactor ≤ 1` for `p ∈ [0, 1]`, `r₀ > 0`, `θ ≥ 0`. -/
theorem alohaInterfererFactor_mem_Icc {d : ℕ} {α r₀ θ p : ℝ}
    (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    alohaInterfererFactor α r₀ θ p x ∈ Icc 0 1 := by
  have hc : 0 ≤ θ * r₀ ^ α := mul_nonneg hθ (Real.rpow_pos_of_pos hr₀ α).le
  have hx : 0 ≤ ‖x‖ ^ α := Real.rpow_nonneg (norm_nonneg x) α
  have h1p : 0 ≤ 1 - p := by linarith
  rw [alohaInterfererFactor_def, mem_Icc]
  by_cases hden : ‖x‖ ^ α + θ * r₀ ^ α = 0
  · rw [hden, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · have hden_pos : 0 < ‖x‖ ^ α + θ * r₀ ^ α :=
      lt_of_le_of_ne (add_nonneg hx hc) (Ne.symm hden)
    refine ⟨div_nonneg (by positivity) hden_pos.le, (div_le_one hden_pos).mpr ?_⟩
    nlinarith

/-- Strict positivity `0 < alohaInterfererFactor` when `p < 1`, `r₀ > 0`, `θ > 0`. -/
theorem alohaInterfererFactor_pos {d : ℕ} {α r₀ θ p : ℝ}
    (hr₀ : 0 < r₀) (hθ : 0 < θ) (hp1 : p < 1) (x : EuclideanSpace ℝ (Fin d)) :
    0 < alohaInterfererFactor α r₀ θ p x := by
  have h1p : 0 < 1 - p := by linarith
  have hx : 0 ≤ ‖x‖ ^ α := Real.rpow_nonneg (norm_nonneg x) α
  have hcp : 0 < θ * r₀ ^ α := mul_pos hθ (Real.rpow_pos_of_pos hr₀ α)
  rw [alohaInterfererFactor_def]
  exact div_pos (add_pos_of_nonneg_of_pos hx (mul_pos h1p hcp))
    (add_pos_of_nonneg_of_pos hx hcp)

/-- Per-interferer FHMA thinning factor under bounded path loss `l_ε(r) = κ (r^α + ε)^{-1}`. -/
@[expose] def boundedFhmaInterfererFactor {d : ℕ} (N : ℕ) (α ε r₀ θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((‖x‖ ^ α + ε) + ((N : ℝ) - 1) / (N : ℝ) * (θ * (r₀ ^ α + ε))) /
    ((‖x‖ ^ α + ε) + θ * (r₀ ^ α + ε))

/-- Definitional expansion of `boundedFhmaInterfererFactor`. -/
theorem boundedFhmaInterfererFactor_def {d : ℕ} (N : ℕ) (α ε r₀ θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    boundedFhmaInterfererFactor N α ε r₀ θ x =
      ((‖x‖ ^ α + ε) + ((N : ℝ) - 1) / (N : ℝ) * (θ * (r₀ ^ α + ε))) /
        ((‖x‖ ^ α + ε) + θ * (r₀ ^ α + ε)) :=
  rfl

/-- At `ε = 0`, `boundedFhmaInterfererFactor` reduces to `fhmaInterfererFactor`. -/
@[simp]
theorem boundedFhmaInterfererFactor_zero_eps {d : ℕ} (N : ℕ) (α r₀ θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    boundedFhmaInterfererFactor N α 0 r₀ θ x = fhmaInterfererFactor N α r₀ θ x := by
  rw [boundedFhmaInterfererFactor_def, fhmaInterfererFactor_def, add_zero, add_zero]

/-- Measurability of `boundedFhmaInterfererFactor` for `0 < α`. -/
theorem measurable_boundedFhmaInterfererFactor {d : ℕ} (N : ℕ) {α : ℝ} (hα : 0 < α)
    (ε r₀ θ : ℝ) :
    Measurable (boundedFhmaInterfererFactor (d := d) N α ε r₀ θ) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ α :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hα.le
  unfold boundedFhmaInterfererFactor
  exact ((hcont.measurable.add measurable_const).add measurable_const).div
    ((hcont.measurable.add measurable_const).add measurable_const)

/-- Bounds `0 < boundedFhmaInterfererFactor ≤ 1` for `N ≥ 1`, `ε > 0`, `r₀ ≥ 0`, `θ ≥ 0`. -/
theorem boundedFhmaInterfererFactor_pos_and_le_one {d : ℕ} (N : ℕ) [NeZero N] {α ε r₀ θ : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < boundedFhmaInterfererFactor N α ε r₀ θ x ∧
      boundedFhmaInterfererFactor N α ε r₀ θ x ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hq0 : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := div_nonneg (by linarith) hN0.le
  have hq1 : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := (div_le_one hN0).mpr (by linarith)
  have hx : 0 ≤ ‖x‖ ^ α := Real.rpow_nonneg (norm_nonneg x) α
  have hrp : 0 ≤ r₀ ^ α := Real.rpow_nonneg hr₀ α
  have _ := hα
  have hc : 0 ≤ θ * (r₀ ^ α + ε) := by positivity
  have hnum : 0 < (‖x‖ ^ α + ε) + ((N : ℝ) - 1) / (N : ℝ) * (θ * (r₀ ^ α + ε)) :=
    add_pos_of_pos_of_nonneg (by linarith) (by positivity)
  have hden : 0 < (‖x‖ ^ α + ε) + θ * (r₀ ^ α + ε) :=
    add_pos_of_pos_of_nonneg (by linarith) hc
  rw [boundedFhmaInterfererFactor_def]
  exact ⟨div_pos hnum hden, (div_le_one hden).mpr (by nlinarith)⟩

/-- Conditional single-slot FHMA success probability `ℙ^{x₀}(C_Φ)` given point configuration `ω`
on `ℝ^d` (`ℝ≥0∞`-valued). -/
@[expose] def fhmaCondSuccessProb (d N : ℕ) (α r₀ θ W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(θ * r₀ ^ α * W * N₀ / (N : ℝ)))) *
    ∏' x : (ω.erasePt x₀).pts, ENNReal.ofReal (fhmaInterfererFactor N α r₀ θ x.1)

/-- Definitional expansion of `fhmaCondSuccessProb`. -/
theorem fhmaCondSuccessProb_def (d N : ℕ) (α r₀ θ W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω =
      ENNReal.ofReal (Real.exp (-(θ * r₀ ^ α * W * N₀ / (N : ℝ)))) *
        ∏' x : (ω.erasePt x₀).pts, ENNReal.ofReal (fhmaInterfererFactor N α r₀ θ x.1) :=
  rfl

/-- `fhmaCondSuccessProb` never exceeds `1` when `N ≥ 1`, `r₀ > 0`, `θ, W, N₀ ≥ 0`. -/
theorem fhmaCondSuccessProb_le_one {d : ℕ} (N : ℕ) [NeZero N] {α r₀ θ W N₀ : ℝ}
    (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω ≤ 1 := by
  rw [fhmaCondSuccessProb_def]
  have h1 : ENNReal.ofReal (Real.exp (-(θ * r₀ ^ α * W * N₀ / (N : ℝ)))) ≤ 1 := by
    refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr ?_)
    have : 0 ≤ θ * r₀ ^ α * W * N₀ / (N : ℝ) := by positivity
    linarith
  have hle : ∀ x : (ω.erasePt x₀).pts,
      ENNReal.ofReal (fhmaInterfererFactor N α r₀ θ x.1) ≤ 1 := fun x ↦
    ENNReal.ofReal_le_one.mpr (fhmaInterfererFactor_mem_Icc N hr₀ hθ x.1).2
  have h2 :
      (∏' x : (ω.erasePt x₀).pts, ENNReal.ofReal (fhmaInterfererFactor N α r₀ θ x.1)) ≤ 1 := by
    rw [ENNReal.tprod_eq_iInf_prod hle]
    exact iInf_le_of_le ∅ (by simp)
  simpa using mul_le_mul' h1 h2

/-- Conditional single-slot ALOHA success probability `ℙ^{x₀}(C_Φ)` given point configuration `ω`
on `ℝ^d` (`ℝ≥0∞`-valued). -/
@[expose] def alohaCondSuccessProb (d : ℕ) (α r₀ θ W N₀ p : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ENNReal.ofReal (p * Real.exp (-(θ * r₀ ^ α * W * N₀))) *
    ∏' x : (ω.erasePt x₀).pts, ENNReal.ofReal (alohaInterfererFactor α r₀ θ p x.1)

/-- Definitional expansion of `alohaCondSuccessProb`. -/
theorem alohaCondSuccessProb_def (d : ℕ) (α r₀ θ W N₀ p : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    alohaCondSuccessProb d α r₀ θ W N₀ p x₀ ω =
      ENNReal.ofReal (p * Real.exp (-(θ * r₀ ^ α * W * N₀))) *
        ∏' x : (ω.erasePt x₀).pts, ENNReal.ofReal (alohaInterfererFactor α r₀ θ p x.1) :=
  rfl

/-- `alohaCondSuccessProb` never exceeds `1` when `p ∈ [0, 1]`, `r₀ > 0`, `θ, W, N₀ ≥ 0`. -/
theorem alohaCondSuccessProb_le_one {d : ℕ} {α r₀ θ W N₀ p : ℝ}
    (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    alohaCondSuccessProb d α r₀ θ W N₀ p x₀ ω ≤ 1 := by
  rw [alohaCondSuccessProb_def]
  have hexp : Real.exp (-(θ * r₀ ^ α * W * N₀)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ θ * r₀ ^ α * W * N₀ := by positivity
    linarith
  have h1 : ENNReal.ofReal (p * Real.exp (-(θ * r₀ ^ α * W * N₀))) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr ((mul_le_mul_of_nonneg_left hexp hp0).trans (by simpa using hp1))
  have hle : ∀ x : (ω.erasePt x₀).pts,
      ENNReal.ofReal (alohaInterfererFactor α r₀ θ p x.1) ≤ 1 := fun x ↦
    ENNReal.ofReal_le_one.mpr (alohaInterfererFactor_mem_Icc hr₀ hθ hp0 hp1 x.1).2
  have h2 :
      (∏' x : (ω.erasePt x₀).pts, ENNReal.ofReal (alohaInterfererFactor α r₀ θ p x.1)) ≤ 1 := by
    rw [ENNReal.tprod_eq_iInf_prod hle]
    exact iInf_le_of_le ∅ (by simp)
  simpa using mul_le_mul' h1 h2

/-- Conditional single-slot FHMA success probability under bounded path loss
`l_ε(r) = κ (r^α + ε)^{-1}`. -/
@[expose] def boundedFhmaCondSuccessProb (d N : ℕ) (α ε r₀ θ W N₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(θ * (r₀ ^ α + ε) * W * N₀ / (N : ℝ)))) *
    ∏' x : (ω.erasePt x₀).pts, ENNReal.ofReal (boundedFhmaInterfererFactor N α ε r₀ θ x.1)

/-- Definitional expansion of `boundedFhmaCondSuccessProb`. -/
theorem boundedFhmaCondSuccessProb_def (d N : ℕ) (α ε r₀ θ W N₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω =
      ENNReal.ofReal (Real.exp (-(θ * (r₀ ^ α + ε) * W * N₀ / (N : ℝ)))) *
        ∏' x : (ω.erasePt x₀).pts, ENNReal.ofReal (boundedFhmaInterfererFactor N α ε r₀ θ x.1) :=
  rfl

/-- At `ε = 0`, `boundedFhmaCondSuccessProb` reduces to `fhmaCondSuccessProb`. -/
@[simp]
theorem boundedFhmaCondSuccessProb_zero_eps (d N : ℕ) (α r₀ θ W N₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    boundedFhmaCondSuccessProb d N α 0 r₀ θ W N₀ x₀ ω =
      fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω := by
  simp [boundedFhmaCondSuccessProb_def, fhmaCondSuccessProb_def]

/-- `boundedFhmaCondSuccessProb` never exceeds `1` for `N ≥ 1`, `α > 0`, `ε > 0`,
`r₀, θ, W, N₀ ≥ 0`. -/
theorem boundedFhmaCondSuccessProb_le_one {d : ℕ} (N : ℕ) [NeZero N] {α ε r₀ θ W N₀ : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω ≤ 1 := by
  rw [boundedFhmaCondSuccessProb_def]
  have hrp : 0 ≤ r₀ ^ α + ε := add_nonneg (Real.rpow_nonneg hr₀ α) hε.le
  have h1 : ENNReal.ofReal (Real.exp (-(θ * (r₀ ^ α + ε) * W * N₀ / (N : ℝ)))) ≤ 1 := by
    refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr ?_)
    have : 0 ≤ θ * (r₀ ^ α + ε) * W * N₀ / (N : ℝ) := by positivity
    linarith
  have hle : ∀ x : (ω.erasePt x₀).pts,
      ENNReal.ofReal (boundedFhmaInterfererFactor N α ε r₀ θ x.1) ≤ 1 := fun x ↦
    ENNReal.ofReal_le_one.mpr
      (boundedFhmaInterfererFactor_pos_and_le_one N hα hε hr₀ hθ x.1).2
  have h2 : (∏' x : (ω.erasePt x₀).pts,
      ENNReal.ofReal (boundedFhmaInterfererFactor N α ε r₀ θ x.1)) ≤ 1 := by
    rw [ENNReal.tprod_eq_iInf_prod hle]
    exact iInf_le_of_le ∅ (by simp)
  simpa using mul_le_mul' h1 h2

/-! ### 4. Closed-form mean and variance expressions for FHMA, ALOHA, and bounded path loss -/

/-- Closed-form FHMA mean local delay `D(N)` for `N ≥ 2` (Eq. 5). -/
@[expose] def fhmaMeanDelay (N : ℕ) (δ A B : ℝ) : ℝ :=
  (N : ℝ) * Real.exp (A / (((N : ℝ) - 1) ^ (1 - δ) * (N : ℝ) ^ δ) + B / (N : ℝ))

/-- Definitional expansion of `fhmaMeanDelay`. -/
theorem fhmaMeanDelay_def (N : ℕ) (δ A B : ℝ) :
    fhmaMeanDelay N δ A B =
      (N : ℝ) * Real.exp (A / (((N : ℝ) - 1) ^ (1 - δ) * (N : ℝ) ^ δ) + B / (N : ℝ)) :=
  rfl

/-- Strict positivity of `fhmaMeanDelay N δ A B` for `N ≥ 1`. -/
theorem fhmaMeanDelay_pos {N : ℕ} (hN : 1 ≤ N) (δ A B : ℝ) :
    0 < fhmaMeanDelay N δ A B := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [fhmaMeanDelay_def]
  exact mul_pos hNp (Real.exp_pos _)

/-- Closed-form FHMA local delay variance `V(N)` for `N ≥ 2` (Eq. 11). -/
@[expose] def fhmaDelayVariance (N : ℕ) (δ A B : ℝ) : ℝ :=
  (N : ℝ) * ((N : ℝ) + 1) *
      Real.exp ((2 * (N : ℝ) - 1 - δ) * A / ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ)) +
        2 * B / (N : ℝ)) -
    fhmaMeanDelay N δ A B - (fhmaMeanDelay N δ A B) ^ 2

/-- Definitional expansion of `fhmaDelayVariance`. -/
theorem fhmaDelayVariance_def (N : ℕ) (δ A B : ℝ) :
    fhmaDelayVariance N δ A B =
      (N : ℝ) * ((N : ℝ) + 1) *
          Real.exp ((2 * (N : ℝ) - 1 - δ) * A / ((N : ℝ) ^ δ * ((N : ℝ) - 1) ^ (2 - δ)) +
            2 * B / (N : ℝ)) -
        fhmaMeanDelay N δ A B - (fhmaMeanDelay N δ A B) ^ 2 :=
  rfl

/-- Closed-form ALOHA mean local delay `D̃(p)` for `0 < p < 1` (Eq. 14). -/
@[expose] def alohaMeanDelay (p δ A B : ℝ) : ℝ :=
  (1 / p) * Real.exp (p * A / (1 - p) ^ (1 - δ) + B)

/-- Definitional expansion of `alohaMeanDelay`. -/
theorem alohaMeanDelay_def (p δ A B : ℝ) :
    alohaMeanDelay p δ A B = (1 / p) * Real.exp (p * A / (1 - p) ^ (1 - δ) + B) :=
  rfl

/-- Strict positivity of `alohaMeanDelay p δ A B` for `p > 0`. -/
theorem alohaMeanDelay_pos {p : ℝ} (hp : 0 < p) (δ A B : ℝ) :
    0 < alohaMeanDelay p δ A B := by
  rw [alohaMeanDelay_def]
  exact mul_pos (one_div_pos.mpr hp) (Real.exp_pos _)

/-- Closed-form ALOHA local delay variance `Ṽ(p)` for `0 < p < 1` (Eq. 17). -/
@[expose] def alohaDelayVariance (p δ A B : ℝ) : ℝ :=
  (2 / p ^ 2) * Real.exp ((2 - p - δ * p) * p * A / (1 - p) ^ (2 - δ) + 2 * B) -
    alohaMeanDelay p δ A B - (alohaMeanDelay p δ A B) ^ 2

/-- Definitional expansion of `alohaDelayVariance`. -/
theorem alohaDelayVariance_def (p δ A B : ℝ) :
    alohaDelayVariance p δ A B =
      (2 / p ^ 2) * Real.exp ((2 - p - δ * p) * p * A / (1 - p) ^ (2 - δ) + 2 * B) -
        alohaMeanDelay p δ A B - (alohaMeanDelay p δ A B) ^ 2 :=
  rfl

/-- Closed-form bounded-path-loss FHMA mean local delay `D_ε(N)` for `N ≥ 1`, `ε > 0` (Eq. 29). -/
@[expose] def boundedFhmaMeanDelay (d N : ℕ) (lam α ε r₀ θ W N₀ : ℝ) : ℝ :=
  let δ := pathLossRatio d α
  (N : ℝ) * Real.exp ((r₀ ^ α + ε) * θ * W * N₀ / (N : ℝ) +
    lam * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ /
      (((N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)) ^ (1 - δ) * (N : ℝ) ^ δ))

/-- Definitional expansion of `boundedFhmaMeanDelay`. -/
theorem boundedFhmaMeanDelay_def (d N : ℕ) (lam α ε r₀ θ W N₀ : ℝ) :
    boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀ =
      let δ := pathLossRatio d α
      (N : ℝ) * Real.exp ((r₀ ^ α + ε) * θ * W * N₀ / (N : ℝ) +
        lam * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ /
          (((N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)) ^ (1 - δ) * (N : ℝ) ^ δ)) :=
  rfl

/-- Closed-form bounded-path-loss FHMA local delay variance `V_ε(N)` for `N ≥ 1`, `ε > 0`
(Eq. 30, with corrected `(r₀^α + ε)` noise factor). -/
@[expose] def boundedFhmaDelayVariance (d N : ℕ) (lam α ε r₀ θ W N₀ : ℝ) : ℝ :=
  let δ := pathLossRatio d α
  (N : ℝ) * ((N : ℝ) + 1) * Real.exp (2 * θ * (r₀ ^ α + ε) * W * N₀ / (N : ℝ) +
    (2 * (N : ℝ) * ε + (2 * (N : ℝ) - 1 - δ) * θ * (r₀ ^ α + ε)) *
      lam * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ /
      ((N : ℝ) ^ δ * ((N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)) ^ (2 - δ))) -
    boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀ -
    (boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀) ^ 2

/-- Definitional expansion of `boundedFhmaDelayVariance`. -/
theorem boundedFhmaDelayVariance_def (d N : ℕ) (lam α ε r₀ θ W N₀ : ℝ) :
    boundedFhmaDelayVariance d N lam α ε r₀ θ W N₀ =
      let δ := pathLossRatio d α
      (N : ℝ) * ((N : ℝ) + 1) * Real.exp (2 * θ * (r₀ ^ α + ε) * W * N₀ / (N : ℝ) +
        (2 * (N : ℝ) * ε + (2 * (N : ℝ) - 1 - δ) * θ * (r₀ ^ α + ε)) *
          lam * unitBallVolume d * (r₀ ^ α + ε) * θ * sincFactor δ /
          ((N : ℝ) ^ δ * ((N : ℝ) * ε + ((N : ℝ) - 1) * θ * (r₀ ^ α + ε)) ^ (2 - δ))) -
        boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀ -
        (boundedFhmaMeanDelay d N lam α ε r₀ θ W N₀) ^ 2 :=
  rfl

end Papers.arxiv_1304_1851
