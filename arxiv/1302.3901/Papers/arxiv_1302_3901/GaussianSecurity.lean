module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo B. Kish, "Enhanced secure key
   exchange systems based on the Johnson-noise scheme", arXiv:1302.3901,
   https://arxiv.org/abs/1302.3901, DOI: https://doi.org/10.2478/mms-2013-0017. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_1302_3901.Circuit

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Johnson-Noise Model, Passive Security, and iKLJN Independence

This module formalizes the probabilistic Gaussian noise model of the ideal KLJN and iKLJN
schemes from Laszlo B. Kish, *"Enhanced secure key exchange systems based on the Johnson-noise
scheme"* (`arXiv:1302.3901`, Sections 1.2 and 2.1).

## Main definitions

* `kljnNoiseLaw`: zero-mean Gaussian distribution `N(0, 4 k T_eff R Δf)` of a resistor's
  Johnson voltage noise (Eq. (1)).
* `kirchhoffChannelMap`: the continuous linear map `(U_A, U_B) ↦ (U_c, I_c)` on `ℝ × ℝ`
  implementing Kirchhoff's Loop Law (Eqs. (10)–(11)).
* `kljnChannelLaw`: the joint probability measure of `(U_c, I_c)` on `ℝ × ℝ` induced by
  independent Johnson voltage noise generators.

## Main results

* `integral_channelVoltage_sq`, `integral_channelCurrent_sq`: exact mean-square channel voltage
  and current under independent Gaussian Johnson noise (Eqs. (2)–(3), (7)–(8)).
* `integral_singleSource_voltage_sq`: single-source superposition variance (Eqs. (4)–(5)).
* `integral_channelVoltage_mul_channelCurrent`, `indepFun_channelVoltage_channelCurrent`:
  vanishing voltage-current cross-correlation and full statistical independence of `U_c` and `I_c`
  (`paper.md:93`).
* `map_channelPair_eq_prod_gaussianReal`, `kljnChannelLaw_comm`, `klDiv_kljnChannelLaw_swap`,
  `kljnChannelLaw_map_comm`, `passive_eavesdropper_success_prob_eq_half`: exact joint Gaussian
  law, symmetry under `(R_A, R_B) ↔ (R_B, R_A)`, zero KL divergence, indistinguishability under
  all measurable higher-order statistics, and guessing probability `1 / 2` for any passive
  eavesdropper (`paper.md:49, 93`).
* `integral_uB_mul_reducedCurrent_hyp1`, `integral_uB_mul_reducedVoltage_hyp1`,
  `integral_uB_mul_reducedCurrent_hyp2`, `integral_uB_mul_reducedVoltage_hyp2`: exact iKLJN
  cross-correlations (Eqs. (16)–(19)).
* `covariance_uB_reducedCurrent_eq_zero_iff`, `covariance_uB_reducedVoltage_eq_zero_iff`,
  `indepFun_uB_reducedCurrent_iff`, `indepFun_uB_reducedVoltage_iff`: Bob's reduced channel noise
  is uncorrelated with — and statistically independent of — his own noise `U_B` if and only if
  his hypothesized resistance ratio equals Alice's true ratio `α` (`paper.md:121, 169`).
* `kljn_gaussian_nonvacuity_witness`: unconditional joint non-vacuity witness on a canonical
  product Gaussian probability space.
-/

public section

namespace Papers.arxiv_1302_3901

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal ENNReal ProbabilityTheory

/-- Zero-mean Gaussian law `N(0, 4 k T_eff R Δf)` of the Johnson voltage noise across bandwidth
`Δf` for resistor `R` at effective temperature `T_eff` (Eq. (1), `paper.md:52`). -/
@[expose, nolint defsWithUnderscore] noncomputable def kljnNoiseLaw
    (k T_eff Δf R : ℝ) : Measure ℝ :=
  gaussianReal 0 (johnsonVoltageVariance k T_eff R Δf).toNNReal

/-- Continuous linear map `(uA, uB) ↦ (U_c, I_c)` realizing Kirchhoff's Loop Law on `ℝ × ℝ`
(Eqs. (10)–(11), `paper.md:144–145`). -/
@[expose, nolint defsWithUnderscore] noncomputable def kirchhoffChannelMap
    (R_A R_B : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.prod
    ((R_B / (R_A + R_B)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (R_A / (R_A + R_B)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    ((-(1 / (R_A + R_B))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 / (R_A + R_B)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Canonical joint probability distribution of `(U_c, I_c)` on `ℝ × ℝ` produced by independent
Johnson voltage noise generators across resistors `R_A` and `R_B`. -/
@[expose, nolint defsWithUnderscore] noncomputable def kljnChannelLaw
    (k T_eff Δf R_A R_B : ℝ) : Measure (ℝ × ℝ) :=
  ((kljnNoiseLaw k T_eff Δf R_A).prod (kljnNoiseLaw k T_eff Δf R_B)).map
    (kirchhoffChannelMap R_A R_B)

/-- Evaluating `kirchhoffChannelMap` recovers `(channelVoltage, channelCurrent)`. -/
theorem kirchhoffChannelMap_apply (R_A R_B uA uB : ℝ) :
    kirchhoffChannelMap R_A R_B (uA, uB) =
      (channelVoltage R_A R_B uA uB, channelCurrent R_A R_B uA uB) := by
  unfold kirchhoffChannelMap
  ext
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', add_apply, smul_apply, smul_eq_mul]
    exact (channelVoltage_eq_linear_comb R_A R_B uA uB).symm
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', add_apply, smul_apply, smul_eq_mul]
    exact (channelCurrent_eq_linear_comb R_A R_B uA uB).symm

private lemma hasGaussianLaw_of_kljnNoiseLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {k T_eff Δf R : ℝ} {U : Ω → ℝ}
    (hU : HasLaw U (kljnNoiseLaw k T_eff Δf R) P) :
    HasGaussianLaw U P := by
  unfold kljnNoiseLaw at hU
  exact hU.hasGaussianLaw

private lemma integrable_sq_of_hasGaussianLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {U : Ω → ℝ} (hU : HasGaussianLaw U P) :
    Integrable (fun ω ↦ U ω ^ 2) P := by
  have hmul : Integrable (U * U) P := hU.memLp_two.integrable_mul hU.memLp_two
  have heq : (fun ω ↦ U ω ^ 2) = U * U := by
    ext ω
    simp [pow_two]
  rwa [heq]

private lemma integrable_mul_of_hasGaussianLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {U V : Ω → ℝ} (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V P) :
    Integrable (fun ω ↦ U ω * V ω) P :=
  hU.memLp_two.integrable_mul hV.memLp_two

private lemma integral_eq_zero_of_kljnNoiseLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {k T_eff Δf R : ℝ} {U : Ω → ℝ}
    (hU : HasLaw U (kljnNoiseLaw k T_eff Δf R) P) :
    ∫ ω, U ω ∂P = 0 := by
  have h1 : ∫ ω, U ω ∂P = ∫ x, x ∂(P.map U) :=
    (integral_map hU.aemeasurable aestronglyMeasurable_id).symm
  rw [h1, hU.map_eq, kljnNoiseLaw, integral_id_gaussianReal]

private lemma variance_eq_of_kljnNoiseLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {k T_eff Δf R : ℝ} {U : Ω → ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hR : 0 ≤ R)
    (hU : HasLaw U (kljnNoiseLaw k T_eff Δf R) P) :
    Var[U; P] = johnsonVoltageVariance k T_eff R Δf := by
  have h1 : Var[U; P] = Var[id; P.map U] := (variance_id_map hU.aemeasurable).symm
  rw [h1, hU.map_eq, kljnNoiseLaw, variance_id_gaussianReal, Real.coe_toNNReal]
  exact johnsonVoltageVariance_nonneg hk hT hR hΔ

private lemma integral_sq_eq_of_kljnNoiseLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {k T_eff Δf R : ℝ} {U : Ω → ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hR : 0 ≤ R)
    (hU : HasLaw U (kljnNoiseLaw k T_eff Δf R) P) :
    ∫ ω, U ω ^ 2 ∂P = johnsonVoltageVariance k T_eff R Δf := by
  have hG : HasGaussianLaw U P := hasGaussianLaw_of_kljnNoiseLaw hU
  have hvar := variance_eq_sub hG.memLp_two
  rw [variance_eq_of_kljnNoiseLaw hk hT hΔ hR hU,
    integral_eq_zero_of_kljnNoiseLaw hU] at hvar
  simpa [Pi.pow_apply] using hvar.symm

private lemma integral_mul_eq_zero_of_indep_kljnNoiseLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {k T_eff Δf R_A R_B : ℝ} {U_A U_B : Ω → ℝ}
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf R_A) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, U_A ω * U_B ω ∂P = 0 := by
  have hGA := hasGaussianLaw_of_kljnNoiseLaw hA
  have hGB := hasGaussianLaw_of_kljnNoiseLaw hB
  change ∫ ω, (U_A * U_B) ω ∂P = 0
  rw [hind.integral_mul_eq_mul_integral hGA.memLp_two.aestronglyMeasurable
    hGB.memLp_two.aestronglyMeasurable, integral_eq_zero_of_kljnNoiseLaw hA, zero_mul]

private lemma integral_quadratic_kljnNoise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {k T_eff Δf R_A R_B a b c : ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hA_pos : 0 < R_A) (hB_pos : 0 < R_B)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf R_A) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, (a * U_A ω ^ 2 + b * (U_A ω * U_B ω) + c * U_B ω ^ 2) ∂P =
      a * johnsonVoltageVariance k T_eff R_A Δf +
        c * johnsonVoltageVariance k T_eff R_B Δf := by
  have hGA := hasGaussianLaw_of_kljnNoiseLaw hA
  have hGB := hasGaussianLaw_of_kljnNoiseLaw hB
  have hA2 : Integrable (fun ω ↦ U_A ω ^ 2) P := integrable_sq_of_hasGaussianLaw hGA
  have hB2 : Integrable (fun ω ↦ U_B ω ^ 2) P := integrable_sq_of_hasGaussianLaw hGB
  have hAB : Integrable (fun ω ↦ U_A ω * U_B ω) P := integrable_mul_of_hasGaussianLaw hGA hGB
  have h12 : Integrable (fun ω ↦ a * U_A ω ^ 2 + b * (U_A ω * U_B ω)) P :=
    (hA2.const_mul a).add (hAB.const_mul b)
  rw [integral_add h12 (hB2.const_mul c), integral_add (hA2.const_mul a) (hAB.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sq_eq_of_kljnNoiseLaw hk hT hΔ hA_pos.le hA,
    integral_sq_eq_of_kljnNoiseLaw hk hT hΔ hB_pos.le hB,
    integral_mul_eq_zero_of_indep_kljnNoiseLaw hA hB hind, mul_zero, add_zero]

section ChannelMomentsAndSecurity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Mean channel voltage is zero under independent zero-mean Gaussian Johnson noise. -/
theorem integral_channelVoltage_eq_zero {k T_eff Δf R_A R_B : ℝ} {U_A U_B : Ω → ℝ}
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf R_A) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P) :
    ∫ ω, channelVoltage R_A R_B (U_A ω) (U_B ω) ∂P = 0 := by
  have hGA := hasGaussianLaw_of_kljnNoiseLaw hA
  have hGB := hasGaussianLaw_of_kljnNoiseLaw hB
  simp_rw [channelVoltage_eq_linear_comb]
  rw [integral_add (hGA.integrable.const_mul _) (hGB.integrable.const_mul _),
    integral_const_mul, integral_const_mul, integral_eq_zero_of_kljnNoiseLaw hA,
    integral_eq_zero_of_kljnNoiseLaw hB]
  ring

/-- Mean channel current is zero under independent zero-mean Gaussian Johnson noise. -/
theorem integral_channelCurrent_eq_zero {k T_eff Δf R_A R_B : ℝ} {U_A U_B : Ω → ℝ}
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf R_A) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P) :
    ∫ ω, channelCurrent R_A R_B (U_A ω) (U_B ω) ∂P = 0 := by
  have hGA := hasGaussianLaw_of_kljnNoiseLaw hA
  have hGB := hasGaussianLaw_of_kljnNoiseLaw hB
  simp_rw [channelCurrent_eq_linear_comb]
  rw [integral_add (hGA.integrable.const_mul _) (hGB.integrable.const_mul _),
    integral_const_mul, integral_const_mul, integral_eq_zero_of_kljnNoiseLaw hA,
    integral_eq_zero_of_kljnNoiseLaw hB]
  ring

/-- Mean-square channel voltage `⟨U_ch²⟩ = 4 k T_eff (R_A R_B / (R_A + R_B)) Δf`
(Eqs. (2), (7), and (8), `paper.md:59, 98, 104`). -/
theorem integral_channelVoltage_sq [IsProbabilityMeasure P]
    {k T_eff Δf R_A R_B : ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hA_pos : 0 < R_A) (hB_pos : 0 < R_B)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf R_A) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, channelVoltage R_A R_B (U_A ω) (U_B ω) ^ 2 ∂P =
      channelVoltageMeanSq k T_eff Δf R_A R_B := by
  simp_rw [channelVoltage_sq_expansion]
  rw [integral_quadratic_kljnNoise hk hT hΔ hA_pos hB_pos hA hB hind]
  exact channelVoltageMeanSq_eq_variance_comb (by linarith)

/-- Mean-square channel current `⟨I_ch²⟩ = (4 k T_eff / (R_A + R_B)) Δf`
(Eqs. (3), (7), and (8), `paper.md:65, 98, 104`). -/
theorem integral_channelCurrent_sq [IsProbabilityMeasure P]
    {k T_eff Δf R_A R_B : ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hA_pos : 0 < R_A) (hB_pos : 0 < R_B)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf R_A) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, channelCurrent R_A R_B (U_A ω) (U_B ω) ^ 2 ∂P =
      channelCurrentMeanSq k T_eff Δf R_A R_B := by
  simp_rw [channelCurrent_sq_expansion]
  rw [integral_quadratic_kljnNoise hk hT hΔ hA_pos hB_pos hA hB hind]
  exact channelCurrentMeanSq_eq_variance_comb (by linarith)

/-- Single-source channel voltage mean-square `S_{src,u,ch}(f) Δf` when only the noise generator of
`R_src` is active (Eqs. (4) and (5), `paper.md:71, 77`). -/
theorem integral_singleSource_voltage_sq [IsProbabilityMeasure P]
    {k T_eff Δf R_src R_load : ℝ} {U_src : Ω → ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hsrc_pos : 0 ≤ R_src)
    (hU : HasLaw U_src (kljnNoiseLaw k T_eff Δf R_src) P) :
    ∫ ω, channelVoltage R_src R_load (U_src ω) 0 ^ 2 ∂P =
      superpositionVoltageSpectrum k T_eff R_src R_load * Δf := by
  simp_rw [channelVoltage_zero_right, mul_pow]
  rw [integral_const_mul, integral_sq_eq_of_kljnNoiseLaw hk hT hΔ hsrc_pos hU]
  exact superposition_variance_eq k T_eff Δf R_src R_load

/-- Vanishing directional voltage-current cross-correlation `⟨U_ch I_ch⟩ = 0` (`paper.md:93`). -/
theorem integral_channelVoltage_mul_channelCurrent [IsProbabilityMeasure P]
    {k T_eff Δf R_A R_B : ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hA_pos : 0 < R_A) (hB_pos : 0 < R_B)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf R_A) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, channelVoltage R_A R_B (U_A ω) (U_B ω) *
        channelCurrent R_A R_B (U_A ω) (U_B ω) ∂P = 0 := by
  have hsum : R_A + R_B ≠ 0 := by linarith
  simp_rw [channelVoltage_mul_channelCurrent_expansion hsum]
  rw [integral_quadratic_kljnNoise hk hT hΔ hA_pos hB_pos hA hB hind]
  exact channel_cross_variance_cancel k T_eff Δf R_A R_B

/-- The channel voltage-current pair `(U_c, I_c)` is jointly Gaussian whenever `(U_A, U_B)` are
independent Gaussian Johnson voltage noise generators. -/
theorem hasGaussianLaw_channelPair {k T_eff Δf R_A R_B : ℝ} {U_A U_B : Ω → ℝ}
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf R_A) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    HasGaussianLaw
      (fun ω ↦ (channelVoltage R_A R_B (U_A ω) (U_B ω),
        channelCurrent R_A R_B (U_A ω) (U_B ω))) P := by
  have hGA := hasGaussianLaw_of_kljnNoiseLaw hA
  have hGB := hasGaussianLaw_of_kljnNoiseLaw hB
  have hpair : HasGaussianLaw (fun ω ↦ (U_A ω, U_B ω)) P := hind.hasGaussianLaw hGA hGB
  have hmap := hpair.map_fun (kirchhoffChannelMap R_A R_B)
  have heq : (fun ω ↦ kirchhoffChannelMap R_A R_B (U_A ω, U_B ω)) =
      fun ω ↦ (channelVoltage R_A R_B (U_A ω) (U_B ω),
        channelCurrent R_A R_B (U_A ω) (U_B ω)) := by
    ext ω <;> simp [kirchhoffChannelMap_apply]
  rwa [heq] at hmap

/-- The covariance between channel voltage `U_c` and channel current `I_c` vanishes identically. -/
theorem covariance_channelVoltage_channelCurrent [IsProbabilityMeasure P]
    {k T_eff Δf R_A R_B : ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hA_pos : 0 < R_A) (hB_pos : 0 < R_B)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf R_A) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    cov[fun ω ↦ channelVoltage R_A R_B (U_A ω) (U_B ω),
      fun ω ↦ channelCurrent R_A R_B (U_A ω) (U_B ω); P] = 0 := by
  have hpair := hasGaussianLaw_channelPair hA hB hind
  rw [covariance_eq_sub hpair.fst.memLp_two hpair.snd.memLp_two,
    integral_channelVoltage_eq_zero hA hB, zero_mul, sub_zero]
  exact integral_channelVoltage_mul_channelCurrent hk hT hΔ hA_pos hB_pos hA hB hind

/-- Channel voltage `U_c` and channel current `I_c` are statistically independent
(`paper.md:93`). -/
theorem indepFun_channelVoltage_channelCurrent [IsProbabilityMeasure P]
    {k T_eff Δf R_A R_B : ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hA_pos : 0 < R_A) (hB_pos : 0 < R_B)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf R_A) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    IndepFun (fun ω ↦ channelVoltage R_A R_B (U_A ω) (U_B ω))
      (fun ω ↦ channelCurrent R_A R_B (U_A ω) (U_B ω)) P :=
  (hasGaussianLaw_channelPair hA hB hind).indepFun_of_covariance_eq_zero
    (covariance_channelVoltage_channelCurrent hk hT hΔ hA_pos hB_pos hA hB hind)

/-- Exact joint Gaussian distribution of `(U_c, I_c)` as the product of two independent zero-mean
real Gaussians with variances given by Eqs. (2) and (3). -/
theorem map_channelPair_eq_prod_gaussianReal [IsProbabilityMeasure P]
    {k T_eff Δf R_A R_B : ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hA_pos : 0 < R_A) (hB_pos : 0 < R_B)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf R_A) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    P.map (fun ω ↦ (channelVoltage R_A R_B (U_A ω) (U_B ω),
        channelCurrent R_A R_B (U_A ω) (U_B ω))) =
      (gaussianReal 0 (channelVoltageMeanSq k T_eff Δf R_A R_B).toNNReal).prod
        (gaussianReal 0 (channelCurrentMeanSq k T_eff Δf R_A R_B).toNNReal) := by
  have hpair := hasGaussianLaw_channelPair hA hB hind
  have hUI_indep :=
    indepFun_channelVoltage_channelCurrent hk hT hΔ hA_pos hB_pos hA hB hind
  rw [(indepFun_iff_map_prod_eq_prod_map_map hpair.fst.aemeasurable
    hpair.snd.aemeasurable).mp hUI_indep]
  have hU_var : Var[fun ω ↦ channelVoltage R_A R_B (U_A ω) (U_B ω); P] =
      channelVoltageMeanSq k T_eff Δf R_A R_B := by
    rw [variance_eq_sub hpair.fst.memLp_two, integral_channelVoltage_eq_zero hA hB]
    simpa [Pi.pow_apply] using integral_channelVoltage_sq hk hT hΔ hA_pos hB_pos hA hB hind
  have hI_var : Var[fun ω ↦ channelCurrent R_A R_B (U_A ω) (U_B ω); P] =
      channelCurrentMeanSq k T_eff Δf R_A R_B := by
    rw [variance_eq_sub hpair.snd.memLp_two, integral_channelCurrent_eq_zero hA hB]
    simpa [Pi.pow_apply] using integral_channelCurrent_sq hk hT hΔ hA_pos hB_pos hA hB hind
  rw [hpair.fst.map_eq_gaussianReal, hpair.snd.map_eq_gaussianReal,
    integral_channelVoltage_eq_zero hA hB, integral_channelCurrent_eq_zero hA hB,
    hU_var, hI_var]

/-- Closed-form product Gaussian representation of `kljnChannelLaw`. -/
theorem kljnChannelLaw_eq_prod_gaussianReal
    {k T_eff Δf R_A R_B : ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hA_pos : 0 < R_A) (hB_pos : 0 < R_B) :
    kljnChannelLaw k T_eff Δf R_A R_B =
      (gaussianReal 0 (channelVoltageMeanSq k T_eff Δf R_A R_B).toNNReal).prod
        (gaussianReal 0 (channelCurrentMeanSq k T_eff Δf R_A R_B).toNNReal) := by
  let μA := kljnNoiseLaw k T_eff Δf R_A
  let μB := kljnNoiseLaw k T_eff Δf R_B
  have hprobA : IsProbabilityMeasure μA := by
    unfold μA kljnNoiseLaw
    infer_instance
  have hprobB : IsProbabilityMeasure μB := by
    unfold μB kljnNoiseLaw
    infer_instance
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μA (μA.prod μB) :=
    ⟨measurable_fst.aemeasurable, by simp⟩
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μB (μA.prod μB) :=
    ⟨measurable_snd.aemeasurable, by simp⟩
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) (μA.prod μB) :=
    indepFun_prod₀ measurable_id.aemeasurable measurable_id.aemeasurable
  have hmain := map_channelPair_eq_prod_gaussianReal hk hT hΔ hA_pos hB_pos hfst hsnd hind
  have heq : (fun p : ℝ × ℝ ↦
        (channelVoltage R_A R_B p.1 p.2, channelCurrent R_A R_B p.1 p.2)) =
      ⇑(kirchhoffChannelMap R_A R_B) := by
    ext ⟨uA, uB⟩ <;> simp [kirchhoffChannelMap_apply]
  unfold kljnChannelLaw
  change (μA.prod μB).map (⇑(kirchhoffChannelMap R_A R_B)) = _
  rw [← heq]
  exact hmain

/-- Any realization of independent Gaussian Johnson noise induces `kljnChannelLaw`. -/
theorem map_channelPair_eq_kljnChannelLaw [IsProbabilityMeasure P]
    {k T_eff Δf R_A R_B : ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hA_pos : 0 < R_A) (hB_pos : 0 < R_B)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf R_A) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    P.map (fun ω ↦ (channelVoltage R_A R_B (U_A ω) (U_B ω),
        channelCurrent R_A R_B (U_A ω) (U_B ω))) =
      kljnChannelLaw k T_eff Δf R_A R_B := by
  rw [map_channelPair_eq_prod_gaussianReal hk hT hΔ hA_pos hB_pos hA hB hind,
    kljnChannelLaw_eq_prod_gaussianReal hk hT hΔ hA_pos hB_pos]

/-- `kljnChannelLaw` is a probability measure. -/
instance instIsProbabilityMeasureKljnChannelLaw (k T_eff Δf R_A R_B : ℝ) :
    IsProbabilityMeasure (kljnChannelLaw k T_eff Δf R_A R_B) := by
  unfold kljnChannelLaw kljnNoiseLaw
  exact ⟨by
    rw [Measure.map_apply (kirchhoffChannelMap R_A R_B).continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Perfect passive security of ideal KLJN (`paper.md:49, 93`): swapping Alice's and Bob's
resistors `(R_A, R_B) ↔ (R_B, R_A)` leaves the exact joint Gaussian channel measure unchanged. -/
theorem kljnChannelLaw_comm {k T_eff Δf R_A R_B : ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hA_pos : 0 < R_A) (hB_pos : 0 < R_B) :
    kljnChannelLaw k T_eff Δf R_A R_B = kljnChannelLaw k T_eff Δf R_B R_A := by
  rw [kljnChannelLaw_eq_prod_gaussianReal hk hT hΔ hA_pos hB_pos,
    kljnChannelLaw_eq_prod_gaussianReal hk hT hΔ hB_pos hA_pos,
    channelVoltageMeanSq_comm, channelCurrentMeanSq_comm]

/-- Zero Kullback-Leibler divergence between the `LH` and `HL` channel distributions
(`paper.md:49, 93`). -/
theorem klDiv_kljnChannelLaw_swap {k T_eff Δf R_A R_B : ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hA_pos : 0 < R_A) (hB_pos : 0 < R_B) :
    klDiv (kljnChannelLaw k T_eff Δf R_A R_B) (kljnChannelLaw k T_eff Δf R_B R_A) = 0 := by
  rw [kljnChannelLaw_comm hk hT hΔ hA_pos hB_pos, klDiv_self]

/-- Higher-order statistic indistinguishability (`paper.md:93`): every measurable statistic or
distribution functional `φ` of `(U_c, I_c)` has the exact same law under `(R_A, R_B)` and
`(R_B, R_A)`. -/
theorem kljnChannelLaw_map_comm {β : Type*} [MeasurableSpace β]
    {k T_eff Δf R_A R_B : ℝ} (φ : ℝ × ℝ → β)
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hA_pos : 0 < R_A) (hB_pos : 0 < R_B) :
    (kljnChannelLaw k T_eff Δf R_A R_B).map φ = (kljnChannelLaw k T_eff Δf R_B R_A).map φ := by
  rw [kljnChannelLaw_comm hk hT hΔ hA_pos hB_pos]

/-- Optimal passive eavesdropper guessing probability (`paper.md:49, 93`): for any measurable
decision rule `D : ℝ × ℝ → Bool`, Eve's balanced success probability distinguishing `(R_L, R_H)`
from `(R_H, R_L)` equals `1 / 2`. -/
theorem passive_eavesdropper_success_prob_eq_half {k T_eff Δf R_L R_H : ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hL : 0 < R_L) (hH : 0 < R_H)
    {D : ℝ × ℝ → Bool} (hD : Measurable D) :
    (1 / 2 : ℝ) * (kljnChannelLaw k T_eff Δf R_L R_H).real {p | D p = true} +
        (1 / 2 : ℝ) * (kljnChannelLaw k T_eff Δf R_H R_L).real {p | D p = false} =
      1 / 2 := by
  rw [← kljnChannelLaw_comm hk hT hΔ hL hH]
  set μ := kljnChannelLaw k T_eff Δf R_L R_H
  have hs : MeasurableSet {p : ℝ × ℝ | D p = true} := hD (measurableSet_singleton true)
  have hcompl : {p : ℝ × ℝ | D p = false} = {p : ℝ × ℝ | D p = true}ᶜ := by
    ext p
    cases D p <;> simp
  rw [hcompl, probReal_compl_eq_one_sub hs]
  ring

/-- Pairwise distinguishability of the `LL`, `LH`/`HL`, and `HH` channel laws when `0 < R_L < R_H`
(`paper.md:107`): the three Gaussian measures are pairwise distinct, so their KL divergences are
strictly positive. -/
theorem kljnChannelLaw_distinguishable_states {k T_eff Δf R_L R_H : ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hΔ : 0 < Δf) (hL : 0 < R_L) (hlt : R_L < R_H) :
    kljnChannelLaw k T_eff Δf R_L R_L ≠ kljnChannelLaw k T_eff Δf R_L R_H ∧
      kljnChannelLaw k T_eff Δf R_L R_H ≠ kljnChannelLaw k T_eff Δf R_H R_H ∧
      kljnChannelLaw k T_eff Δf R_L R_L ≠ kljnChannelLaw k T_eff Δf R_H R_H := by
  have hH : 0 < R_H := lt_trans hL hlt
  have hord := channelVoltageMeanSq_strict_order hk hT hΔ hL hlt
  have hne : ∀ R₁ R₂ R₃ R₄ : ℝ, 0 < R₁ → 0 < R₂ → 0 < R₃ → 0 < R₄ →
      channelVoltageMeanSq k T_eff Δf R₁ R₂ < channelVoltageMeanSq k T_eff Δf R₃ R₄ →
      kljnChannelLaw k T_eff Δf R₁ R₂ ≠ kljnChannelLaw k T_eff Δf R₃ R₄ := by
    intro R₁ R₂ R₃ R₄ h1 h2 h3 h4 hv heq
    have hfst := congrArg (Measure.map Prod.fst) heq
    rw [kljnChannelLaw_eq_prod_gaussianReal hk.le hT.le hΔ.le h1 h2,
      kljnChannelLaw_eq_prod_gaussianReal hk.le hT.le hΔ.le h3 h4,
      Measure.map_fst_prod, Measure.map_fst_prod, measure_univ, measure_univ, one_smul, one_smul,
      gaussianReal_ext_iff] at hfst
    have hv1 := channelVoltageMeanSq_nonneg hk.le hT.le hΔ.le h1 h2
    have hv2 := channelVoltageMeanSq_nonneg hk.le hT.le hΔ.le h3 h4
    have hcoe := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hfst.2
    rw [Real.coe_toNNReal _ hv1, Real.coe_toNNReal _ hv2] at hcoe
    linarith
  exact ⟨hne R_L R_L R_L R_H hL hL hL hH hord.1,
    hne R_L R_H R_H R_H hL hH hH hH hord.2,
    hne R_L R_L R_H R_H hL hL hH hH (lt_trans hord.1 hord.2)⟩

end ChannelMomentsAndSecurity

section IKLJNCrossCorrelations

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- General iKLJN cross-correlation between Bob's noise `U_B` and his reduced-channel current
`I_c*(αHat)` under `R_A = α R_B` (`paper.md:174, 181`). -/
theorem integral_uB_mul_reducedCurrent_general
    {k T_eff Δf R_B α αHat : ℝ} {U_A U_B : Ω → ℝ}
    (hB_pos : 0 < R_B) (hα : 1 + α ≠ 0) (hαHat : 1 + αHat ≠ 0)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, U_B ω *
        reducedCurrent R_B αHat (channelCurrent (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω) ∂P =
      (∫ ω, U_B ω ^ 2 ∂P) * (αHat - α) / (R_B * (1 + α) * (1 + αHat)) := by
  have hGA := hasGaussianLaw_of_kljnNoiseLaw hA
  have hGB := hasGaussianLaw_of_kljnNoiseLaw hB
  have hB2 : Integrable (fun ω ↦ U_B ω ^ 2) P := integrable_sq_of_hasGaussianLaw hGB
  have hAB : Integrable (fun ω ↦ U_A ω * U_B ω) P := integrable_mul_of_hasGaussianLaw hGA hGB
  have hrew : (fun ω ↦ U_B ω *
        reducedCurrent R_B αHat (channelCurrent (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω)) =
      fun ω ↦ (-(1 / (R_B * (1 + α)))) * (U_A ω * U_B ω) +
        ((αHat - α) / (R_B * (1 + α) * (1 + αHat))) * U_B ω ^ 2 := by
    ext ω
    rw [reducedCurrent_general hB_pos.ne' hα hαHat]
    ring
  rw [hrew, integral_add (hAB.const_mul _) (hB2.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_mul_eq_zero_of_indep_kljnNoiseLaw hA hB hind]
  ring

/-- General iKLJN cross-correlation between Bob's noise `U_B` and his reduced-channel voltage
`U_c*(αHat)` under `R_A = α R_B` (`paper.md:175, 182`). -/
theorem integral_uB_mul_reducedVoltage_general
    {k T_eff Δf R_B α αHat : ℝ} {U_A U_B : Ω → ℝ}
    (hB_pos : 0 < R_B) (hα : 1 + α ≠ 0) (hαHat : 1 + αHat ≠ 0)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, U_B ω *
        reducedVoltage αHat (channelVoltage (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω) ∂P =
      (∫ ω, U_B ω ^ 2 ∂P) * (α - αHat) / ((1 + α) * (1 + αHat)) := by
  have hGA := hasGaussianLaw_of_kljnNoiseLaw hA
  have hGB := hasGaussianLaw_of_kljnNoiseLaw hB
  have hB2 : Integrable (fun ω ↦ U_B ω ^ 2) P := integrable_sq_of_hasGaussianLaw hGB
  have hAB : Integrable (fun ω ↦ U_A ω * U_B ω) P := integrable_mul_of_hasGaussianLaw hGA hGB
  have hrew : (fun ω ↦ U_B ω *
        reducedVoltage αHat (channelVoltage (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω)) =
      fun ω ↦ (1 / (1 + α)) * (U_A ω * U_B ω) +
        ((α - αHat) / ((1 + α) * (1 + αHat))) * U_B ω ^ 2 := by
    ext ω
    rw [reducedVoltage_general hB_pos.ne' hα hαHat]
    ring
  rw [hrew, integral_add (hAB.const_mul _) (hB2.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_mul_eq_zero_of_indep_kljnNoiseLaw hA hB hind]
  ring

/-- Eq. (16) (`paper.md:174`): under Hypothesis-1 (`αHat = 1`),
`⟨U_B I_{c,1}*⟩ = ⟨U_B²⟩ (1 - α) / (2 (1 + α) R_B)`, which is nonzero whenever `α ≠ 1`. -/
theorem integral_uB_mul_reducedCurrent_hyp1
    {k T_eff Δf R_B α : ℝ} {U_A U_B : Ω → ℝ}
    (hB_pos : 0 < R_B) (hα : 1 + α ≠ 0)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, U_B ω *
        reducedCurrent R_B 1 (channelCurrent (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω) ∂P =
      (∫ ω, U_B ω ^ 2 ∂P) * (1 - α) / (2 * (1 + α) * R_B) := by
  rw [integral_uB_mul_reducedCurrent_general hB_pos hα (by norm_num) hA hB hind]
  ring

/-- Nonvanishing of Eq. (16) when `α ≠ 1` and physical parameters are positive (`paper.md:174`). -/
theorem integral_uB_mul_reducedCurrent_hyp1_ne_zero [IsProbabilityMeasure P]
    {k T_eff Δf R_B α : ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hΔ : 0 < Δf)
    (hB_pos : 0 < R_B) (hα_pos : 0 < α) (hα_ne : α ≠ 1)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, U_B ω *
        reducedCurrent R_B 1 (channelCurrent (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω) ∂P ≠ 0 := by
  have h1α : 1 + α ≠ 0 := by linarith
  rw [integral_uB_mul_reducedCurrent_hyp1 hB_pos h1α hA hB hind,
    integral_sq_eq_of_kljnNoiseLaw hk.le hT.le hΔ.le hB_pos.le hB]
  have hv : johnsonVoltageVariance k T_eff R_B Δf ≠ 0 :=
    (johnsonVoltageVariance_pos hk hT hB_pos hΔ).ne'
  have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr hα_ne.symm
  have hden : 2 * (1 + α) * R_B ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero hv hsub) hden

/-- Eq. (17) (`paper.md:175`): under Hypothesis-1 (`αHat = 1`),
`⟨U_B U_{c,1}*⟩ = ⟨U_B²⟩ (α - 1) / (2 (1 + α))`. -/
theorem integral_uB_mul_reducedVoltage_hyp1
    {k T_eff Δf R_B α : ℝ} {U_A U_B : Ω → ℝ}
    (hB_pos : 0 < R_B) (hα : 1 + α ≠ 0)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, U_B ω *
        reducedVoltage 1 (channelVoltage (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω) ∂P =
      (∫ ω, U_B ω ^ 2 ∂P) * (α - 1) / (2 * (1 + α)) := by
  rw [integral_uB_mul_reducedVoltage_general hB_pos hα (by norm_num) hA hB hind]
  ring

/-- Nonvanishing of Eq. (17) when `α ≠ 1` and physical parameters are positive (`paper.md:175`). -/
theorem integral_uB_mul_reducedVoltage_hyp1_ne_zero [IsProbabilityMeasure P]
    {k T_eff Δf R_B α : ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hΔ : 0 < Δf)
    (hB_pos : 0 < R_B) (hα_pos : 0 < α) (hα_ne : α ≠ 1)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, U_B ω *
        reducedVoltage 1 (channelVoltage (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω) ∂P ≠ 0 := by
  have h1α : 1 + α ≠ 0 := by linarith
  rw [integral_uB_mul_reducedVoltage_hyp1 hB_pos h1α hA hB hind,
    integral_sq_eq_of_kljnNoiseLaw hk.le hT.le hΔ.le hB_pos.le hB]
  have hv : johnsonVoltageVariance k T_eff R_B Δf ≠ 0 :=
    (johnsonVoltageVariance_pos hk hT hB_pos hΔ).ne'
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα_ne
  have hden : 2 * (1 + α) ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero hv hsub) hden

/-- Eq. (18) (`paper.md:181`): under Hypothesis-2 (`αHat = α`), `⟨U_B I_{c,2}*⟩ = 0`. -/
theorem integral_uB_mul_reducedCurrent_hyp2
    {k T_eff Δf R_B α : ℝ} {U_A U_B : Ω → ℝ}
    (hB_pos : 0 < R_B) (hα : 1 + α ≠ 0)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, U_B ω *
        reducedCurrent R_B α (channelCurrent (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω) ∂P = 0 := by
  rw [integral_uB_mul_reducedCurrent_general hB_pos hα hα hA hB hind]
  simp

/-- Eq. (19) (`paper.md:182`): under Hypothesis-2 (`αHat = α`), `⟨U_B U_{c,2}*⟩ = 0`. -/
theorem integral_uB_mul_reducedVoltage_hyp2
    {k T_eff Δf R_B α : ℝ} {U_A U_B : Ω → ℝ}
    (hB_pos : 0 < R_B) (hα : 1 + α ≠ 0)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    ∫ ω, U_B ω *
        reducedVoltage α (channelVoltage (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω) ∂P = 0 := by
  rw [integral_uB_mul_reducedVoltage_general hB_pos hα hα hA hB hind]
  simp

private lemma hasGaussianLaw_uB_reducedVoltage {k T_eff Δf R_B α αHat : ℝ} {U_A U_B : Ω → ℝ}
    (hB_pos : 0 < R_B) (hα : 1 + α ≠ 0) (hαHat : 1 + αHat ≠ 0)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    HasGaussianLaw
      (fun ω ↦ (U_B ω,
        reducedVoltage αHat (channelVoltage (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω))) P := by
  have hGA := hasGaussianLaw_of_kljnNoiseLaw hA
  have hGB := hasGaussianLaw_of_kljnNoiseLaw hB
  have hpair := hind.hasGaussianLaw hGA hGB
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((1 / (1 + α)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((α - αHat) / ((1 + α) * (1 + αHat))) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hmap := hpair.map_fun L
  have heq : (fun ω ↦ L (U_A ω, U_B ω)) = fun ω ↦ (U_B ω,
      reducedVoltage αHat (channelVoltage (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω)) := by
    ext ω
    · simp [L]
    · simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', add_apply, smul_apply, smul_eq_mul]
      rw [reducedVoltage_general hB_pos.ne' hα hαHat]
      ring
  rwa [heq] at hmap

private lemma hasGaussianLaw_uB_reducedCurrent {k T_eff Δf R_B α αHat : ℝ} {U_A U_B : Ω → ℝ}
    (hB_pos : 0 < R_B) (hα : 1 + α ≠ 0) (hαHat : 1 + αHat ≠ 0)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    HasGaussianLaw
      (fun ω ↦ (U_B ω,
        reducedCurrent R_B αHat (channelCurrent (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω))) P := by
  have hGA := hasGaussianLaw_of_kljnNoiseLaw hA
  have hGB := hasGaussianLaw_of_kljnNoiseLaw hB
  have hpair := hind.hasGaussianLaw hGA hGB
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((-(1 / (R_B * (1 + α)))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((αHat - α) / (R_B * (1 + α) * (1 + αHat))) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hmap := hpair.map_fun L
  have heq : (fun ω ↦ L (U_A ω, U_B ω)) = fun ω ↦ (U_B ω,
      reducedCurrent R_B αHat (channelCurrent (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω)) := by
    ext ω
    · simp [L]
    · simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', add_apply, smul_apply, smul_eq_mul]
      rw [reducedCurrent_general hB_pos.ne' hα hαHat]
      ring
  rwa [heq] at hmap

/-- Exact iKLJN covariance identification for reduced channel voltage: Bob's covariance with
`U_c*(αHat)` vanishes if and only if `αHat = α` (`paper.md:169–184`). -/
theorem covariance_uB_reducedVoltage_eq_zero_iff [IsProbabilityMeasure P]
    {k T_eff Δf R_B α αHat : ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hΔ : 0 < Δf)
    (hB_pos : 0 < R_B) (hα_pos : 0 < α) (hαHat_pos : 0 < αHat)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    cov[U_B, fun ω ↦ reducedVoltage αHat
        (channelVoltage (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω); P] = 0 ↔
      αHat = α := by
  have h1α : 1 + α ≠ 0 := by linarith
  have h1αHat : 1 + αHat ≠ 0 := by linarith
  have hpair := hasGaussianLaw_uB_reducedVoltage hB_pos h1α h1αHat hA hB hind
  rw [covariance_eq_sub hpair.fst.memLp_two hpair.snd.memLp_two,
    integral_eq_zero_of_kljnNoiseLaw hB, zero_mul, sub_zero]
  change (∫ ω, U_B ω *
      reducedVoltage αHat (channelVoltage (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω) ∂P) = 0 ↔ _
  rw [integral_uB_mul_reducedVoltage_general hB_pos h1α h1αHat hA hB hind,
    integral_sq_eq_of_kljnNoiseLaw hk.le hT.le hΔ.le hB_pos.le hB]
  have hv : johnsonVoltageVariance k T_eff R_B Δf ≠ 0 :=
    (johnsonVoltageVariance_pos hk hT hB_pos hΔ).ne'
  have hden : (1 + α) * (1 + αHat) ≠ 0 := mul_ne_zero h1α h1αHat
  rw [div_eq_zero_iff]
  simp only [mul_eq_zero, hv, false_or, hden, or_false, sub_eq_zero]
  exact eq_comm

/-- Exact iKLJN covariance identification for reduced channel current: Bob's covariance with
`I_c*(αHat)` vanishes if and only if `αHat = α` (`paper.md:169–184`). -/
theorem covariance_uB_reducedCurrent_eq_zero_iff [IsProbabilityMeasure P]
    {k T_eff Δf R_B α αHat : ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hΔ : 0 < Δf)
    (hB_pos : 0 < R_B) (hα_pos : 0 < α) (hαHat_pos : 0 < αHat)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    cov[U_B, fun ω ↦ reducedCurrent R_B αHat
        (channelCurrent (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω); P] = 0 ↔
      αHat = α := by
  have h1α : 1 + α ≠ 0 := by linarith
  have h1αHat : 1 + αHat ≠ 0 := by linarith
  have hpair := hasGaussianLaw_uB_reducedCurrent hB_pos h1α h1αHat hA hB hind
  rw [covariance_eq_sub hpair.fst.memLp_two hpair.snd.memLp_two,
    integral_eq_zero_of_kljnNoiseLaw hB, zero_mul, sub_zero]
  change (∫ ω, U_B ω *
      reducedCurrent R_B αHat (channelCurrent (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω) ∂P) = 0 ↔ _
  rw [integral_uB_mul_reducedCurrent_general hB_pos h1α h1αHat hA hB hind,
    integral_sq_eq_of_kljnNoiseLaw hk.le hT.le hΔ.le hB_pos.le hB]
  have hv : johnsonVoltageVariance k T_eff R_B Δf ≠ 0 :=
    (johnsonVoltageVariance_pos hk hT hB_pos hΔ).ne'
  have hden : R_B * (1 + α) * (1 + αHat) ≠ 0 := mul_ne_zero (mul_ne_zero hB_pos.ne' h1α) h1αHat
  rw [div_eq_zero_iff]
  simp only [mul_eq_zero, hv, false_or, hden, or_false, sub_eq_zero]

/-- Exact iKLJN statistical independence characterization for reduced voltage (`paper.md:121, 169`):
Bob's noise `U_B` is independent of `U_c*(αHat)` if and only if `αHat = α`. -/
theorem indepFun_uB_reducedVoltage_iff [IsProbabilityMeasure P]
    {k T_eff Δf R_B α αHat : ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hΔ : 0 < Δf)
    (hB_pos : 0 < R_B) (hα_pos : 0 < α) (hαHat_pos : 0 < αHat)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    IndepFun U_B (fun ω ↦ reducedVoltage αHat
        (channelVoltage (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω)) P ↔
      αHat = α := by
  have h1α : 1 + α ≠ 0 := by linarith
  have h1αHat : 1 + αHat ≠ 0 := by linarith
  have hpair := hasGaussianLaw_uB_reducedVoltage hB_pos h1α h1αHat hA hB hind
  rw [← covariance_uB_reducedVoltage_eq_zero_iff hk hT hΔ hB_pos hα_pos hαHat_pos hA hB hind]
  exact ⟨fun h ↦ h.covariance_eq_zero hpair.fst.memLp_two hpair.snd.memLp_two,
    fun h ↦ hpair.indepFun_of_covariance_eq_zero h⟩

/-- Exact iKLJN statistical independence characterization for reduced current (`paper.md:121, 169`):
Bob's noise `U_B` is independent of `I_c*(αHat)` if and only if `αHat = α`. -/
theorem indepFun_uB_reducedCurrent_iff [IsProbabilityMeasure P]
    {k T_eff Δf R_B α αHat : ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hΔ : 0 < Δf)
    (hB_pos : 0 < R_B) (hα_pos : 0 < α) (hαHat_pos : 0 < αHat)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P)
    (hind : IndepFun U_A U_B P) :
    IndepFun U_B (fun ω ↦ reducedCurrent R_B αHat
        (channelCurrent (α * R_B) R_B (U_A ω) (U_B ω)) (U_B ω)) P ↔
      αHat = α := by
  have h1α : 1 + α ≠ 0 := by linarith
  have h1αHat : 1 + αHat ≠ 0 := by linarith
  have hpair := hasGaussianLaw_uB_reducedCurrent hB_pos h1α h1αHat hA hB hind
  rw [← covariance_uB_reducedCurrent_eq_zero_iff hk hT hΔ hB_pos hα_pos hαHat_pos hA hB hind]
  exact ⟨fun h ↦ h.covariance_eq_zero hpair.fst.memLp_two hpair.snd.memLp_two,
    fun h ↦ hpair.indepFun_of_covariance_eq_zero h⟩

end IKLJNCrossCorrelations

section NonVacuity

/-- Unconditional joint non-vacuity witness for the KLJN/iKLJN Gaussian probability hypotheses:
exhibits a non-degenerate product Gaussian probability space with positive physical parameters
`k = 1`, `T_eff = 1`, `Δf = 1`, `R_B = 1`, `α = 3` (`R_A = 3 ≠ R_B`), independent Johnson voltage
noise generators `(U_A, U_B)`, and verified channel/iKLJN properties. -/
theorem kljn_gaussian_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U_A U_B : Ω → ℝ) (k T_eff Δf R_B α : ℝ),
      0 < k ∧ 0 < T_eff ∧ 0 < Δf ∧ 0 < R_B ∧ 0 < α ∧ α ≠ 1 ∧
      HasLaw U_A (kljnNoiseLaw k T_eff Δf (α * R_B)) P ∧
      HasLaw U_B (kljnNoiseLaw k T_eff Δf R_B) P ∧
      IndepFun U_A U_B P := by
  let μA : Measure ℝ := kljnNoiseLaw 1 1 1 (3 * 1)
  let μB : Measure ℝ := kljnNoiseLaw 1 1 1 1
  have hprobA : IsProbabilityMeasure μA := by
    unfold μA kljnNoiseLaw
    infer_instance
  have hprobB : IsProbabilityMeasure μB := by
    unfold μB kljnNoiseLaw
    infer_instance
  refine ⟨ℝ × ℝ, inferInstance, μA.prod μB, inferInstance, Prod.fst, Prod.snd,
    1, 1, 1, 1, 3, by positivity, by positivity, by positivity, by positivity, by positivity,
    by norm_num, ⟨measurable_fst.aemeasurable, by simp [μA]⟩,
    ⟨measurable_snd.aemeasurable, by simp [μB]⟩,
    indepFun_prod₀ measurable_id.aemeasurable measurable_id.aemeasurable⟩

end NonVacuity

end Papers.arxiv_1302_3901
