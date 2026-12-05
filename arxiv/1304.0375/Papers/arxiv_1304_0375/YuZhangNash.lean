module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Existence of equilibrium
   for an abstract economy with private information and a countable space of actions",
   arXiv:1304.0375, https://arxiv.org/abs/1304.0375. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import PaperLib.MeasureTheory.Measure.Atomless
public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import PaperLib.Topology.FixedPoint.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Metrizable.Uniformity
public import Papers.arxiv_1304_0375.AbstractEconomy
public import Papers.arxiv_1304_0375.SelectionDistributions

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Yu–Zhang Nash Equilibrium Existence Theorem

This module formalizes Section 3 (Theorem 2 [19]) of Monica Patriche, *Existence of equilibrium for
an abstract economy with private information and a countable space of actions* (`arXiv:1304.0375`):
existence of a pure-strategy Nash equilibrium for a finite game with private information and
countable complete metric action spaces
(`Papers.«arxiv-1304.0375».yuZhang_nash_equilibrium_exists`).
-/

public section

namespace Papers.arxiv_1304_0375

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction Papers.arxiv_1304_0375

section RadonNikodymConditionalUtility

private noncomputable def rnPushforward {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) (τ : Ω → Z) (f : Ω → ℝ) (z : Z) : ℝ :=
  (((μ.withDensity (fun ω ↦ ENNReal.ofReal (f ω))).map τ).rnDeriv (μ.map τ) z).toReal

private lemma measurable_rnPushforward {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) (τ : Ω → Z) (f : Ω → ℝ) :
    Measurable (rnPushforward μ τ f) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

private lemma rnPushforward_nonneg {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) (τ : Ω → Z) (f : Ω → ℝ) (z : Z) :
    0 ≤ rnPushforward μ τ f z :=
  ENNReal.toReal_nonneg

private lemma isFiniteMeasure_withDensity_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf_int : Integrable f μ) :
    IsFiniteMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal (f ω)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hf_int.2
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self (f ω))

private lemma integrable_rnPushforward_and_setIntegral {Ω Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] {τ : Ω → Z} (hτ : Measurable τ)
    {f : Ω → ℝ} (hf_nonneg : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f μ) :
    Integrable (rnPushforward μ τ f) (μ.map τ) ∧
      ∀ S : Set Z, MeasurableSet S →
        ∫ z in S, rnPushforward μ τ f z ∂(μ.map τ) = ∫ ω in τ ⁻¹' S, f ω ∂μ := by
  let ν : Measure Z := μ.map τ
  let μf : Measure Ω := μ.withDensity fun ω ↦ ENNReal.ofReal (f ω)
  let σ : Measure Z := μf.map τ
  have : IsFiniteMeasure μf := isFiniteMeasure_withDensity_ofReal hf_int
  have : IsFiniteMeasure σ := Measure.isFiniteMeasure_map μf τ
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ τ
  have h_eq_σ : ν.withDensity (σ.rnDeriv ν) = σ :=
    Measure.withDensity_rnDeriv_eq σ ν ((withDensity_absolutelyContinuous μ _).map hτ)
  have h_lin_top : ∫⁻ z, σ.rnDeriv ν z ∂ν ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, h_eq_σ]
    exact measure_ne_top σ Set.univ
  have hd_int : Integrable (rnPushforward μ τ f) ν :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv σ ν).aemeasurable h_lin_top
  refine ⟨hd_int, fun S hS ↦ ?_⟩
  have h_lin_lhs : ENNReal.ofReal (∫ z in S, rnPushforward μ τ f z ∂ν) =
      ∫⁻ z in S, ENNReal.ofReal (rnPushforward μ τ f z) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal hd_int.integrableOn
      (Eventually.of_forall fun z ↦ rnPushforward_nonneg μ τ f z)
  have h_lin_rhs : ENNReal.ofReal (∫ ω in τ ⁻¹' S, f ω ∂μ) =
      ∫⁻ ω in τ ⁻¹' S, ENNReal.ofReal (f ω) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (Eventually.of_forall hf_nonneg)
  have h_lin_eq : ∫⁻ z in S, ENNReal.ofReal (rnPushforward μ τ f z) ∂ν =
      ∫⁻ ω in τ ⁻¹' S, ENNReal.ofReal (f ω) ∂μ := by
    have h1 : ∫⁻ z in S, ENNReal.ofReal (rnPushforward μ τ f z) ∂ν =
        ∫⁻ z in S, σ.rnDeriv ν z ∂ν :=
      lintegral_congr_ae (ae_restrict_of_ae
        ((Measure.rnDeriv_lt_top σ ν).mono fun z hz ↦ ENNReal.ofReal_toReal hz.ne))
    rw [h1, ← withDensity_apply _ hS, h_eq_σ]
    dsimp [σ, μf]
    rw [Measure.map_apply hτ hS, withDensity_apply _ (hτ hS)]
  refine (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg hS fun z _ ↦ rnPushforward_nonneg μ τ f z)
    (setIntegral_nonneg (hτ hS) fun ω _ ↦ hf_nonneg ω)).mp ?_
  rw [h_lin_lhs, h_lin_rhs, h_lin_eq]

private lemma ae_le_of_forall_setIntegral_le {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} {f g : Z → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_int : Integrable f ν) (hg_int : Integrable g ν)
    (hle : ∀ S : Set Z, MeasurableSet S → ∫ z in S, f z ∂ν ≤ ∫ z in S, g z ∂ν) :
    f ≤ᵐ[ν] g := by
  let S : Set Z := {z | g z < f z}
  have hS : MeasurableSet S := measurableSet_lt hg_meas hf_meas
  have hdiff_le : ∫ z in S, (f z - g z) ∂ν ≤ 0 := by
    rw [integral_sub hf_int.integrableOn hg_int.integrableOn]
    linarith [hle S hS]
  have hdiff_nn : 0 ≤ᵐ[ν.restrict S] fun z ↦ f z - g z := by
    rw [EventuallyLE, ae_restrict_iff' hS]
    exact Eventually.of_forall fun z hz ↦ sub_nonneg.mpr (le_of_lt hz)
  have hdiff_eq : ∫ z in S, (f z - g z) ∂ν = 0 :=
    le_antisymm hdiff_le (integral_nonneg_of_ae hdiff_nn)
  have hae_zero : ∀ᵐ z ∂(ν.restrict S), f z - g z = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hf_int.sub hg_int).integrableOn).mp hdiff_eq
  rw [ae_restrict_iff' hS] at hae_zero
  filter_upwards [hae_zero] with z hz
  by_contra hlt
  push Not at hlt
  linarith [hz hlt]

private lemma ae_abs_le_of_setIntegral_abs_ae {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} {τ : Ω → Z} {ν : Measure Z} {f g : Z → ℝ} {φ ψ : Ω → ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g) (hf_i : Integrable f ν) (hg_i : Integrable g ν)
    (hφ_i : Integrable φ μ) (hψ_i : Integrable ψ μ)
    (hf_eq : ∀ S, MeasurableSet S → ∫ z in S, f z ∂ν = ∫ ω in τ ⁻¹' S, φ ω ∂μ)
    (hg_eq : ∀ S, MeasurableSet S → ∫ z in S, g z ∂ν = ∫ ω in τ ⁻¹' S, ψ ω ∂μ)
    (h_ae : ∀ᵐ ω ∂μ, |φ ω| ≤ ψ ω) :
    ∀ᵐ z ∂ν, |f z| ≤ g z := by
  have h1 : f ≤ᵐ[ν] g := ae_le_of_forall_setIntegral_le hf_m hg_m hf_i hg_i fun S hS ↦ by
    rw [hf_eq S hS, hg_eq S hS]
    exact setIntegral_mono_ae hφ_i.integrableOn hψ_i.integrableOn
      (h_ae.mono fun ω hω ↦ (le_abs_self _).trans hω)
  have h2 : (fun z ↦ -g z) ≤ᵐ[ν] f :=
    ae_le_of_forall_setIntegral_le hg_m.neg hf_m hg_i.neg hf_i fun S hS ↦ by
      rw [integral_neg, hg_eq S hS, hf_eq S hS, ← integral_neg]
      exact setIntegral_mono_ae hψ_i.neg.integrableOn hφ_i.integrableOn
        (h_ae.mono fun ω hω ↦ by linarith [abs_le.mp hω])
  filter_upwards [h1, h2] with z hz1 hz2
  exact abs_le.mpr ⟨hz2, hz1⟩

private lemma exists_condExpUtility_raw {I : Type*} [Fintype I] (Γ : FiniteGameWithPrivateInfo I)
    [IsProbabilityMeasure Γ.μ] (i : I) (hc_meas : ∀ a : ∀ j, Γ.A j, Measurable (Γ.u i a))
    (h_pos : (∀ j, Γ.Z j × Γ.X j) → ℝ) (hh_pos_nn : ∀ ω, 0 ≤ h_pos ω)
    (hh_pos_int : Integrable h_pos Γ.μ)
    (hh_pos_ae : ∀ᵐ ω ∂Γ.μ, ∀ a : ∀ j, Γ.A j, |Γ.u i a (ω i).2| ≤ h_pos ω) :
    ∃ (w : (∀ j, Γ.A j) → Γ.Z i → ℝ) (H : Γ.Z i → ℝ),
      (∀ a, Measurable (w a)) ∧ Measurable H ∧
      Integrable H (Γ.μ.map fun ω ↦ (ω i).1) ∧ (∀ z, 0 ≤ H z) ∧
      (∀ a, Integrable (w a) (Γ.μ.map fun ω ↦ (ω i).1)) ∧
      (∀ a, ∀ᵐ z ∂(Γ.μ.map fun ω ↦ (ω i).1), |w a z| ≤ H z) ∧
      (∀ a (S : Set (Γ.Z i)), MeasurableSet S →
        ∫ z in S, w a z ∂(Γ.μ.map fun ω ↦ (ω i).1) =
          ∫ ω in (fun ω ↦ (ω i).1) ⁻¹' S, Γ.u i a (ω i).2 ∂Γ.μ) := by
  let τ : (∀ j, Γ.Z j × Γ.X j) → Γ.Z i := fun ω ↦ (ω i).1
  have hτ : Measurable τ := measurable_fst.comp (measurable_pi_apply i)
  let ν : Measure (Γ.Z i) := Γ.μ.map τ
  let H : Γ.Z i → ℝ := rnPushforward Γ.μ τ h_pos
  have hH_meas : Measurable H := measurable_rnPushforward Γ.μ τ h_pos
  have hH_nn : ∀ z, 0 ≤ H z := rnPushforward_nonneg Γ.μ τ h_pos
  obtain ⟨hH_int, hH_setInt⟩ := integrable_rnPushforward_and_setIntegral hτ hh_pos_nn hh_pos_int
  let uPos : (∀ j, Γ.A j) → (∀ j, Γ.Z j × Γ.X j) → ℝ := fun a ω ↦ max 0 (Γ.u i a (ω i).2)
  let uNeg : (∀ j, Γ.A j) → (∀ j, Γ.Z j × Γ.X j) → ℝ := fun a ω ↦ max 0 (-Γ.u i a (ω i).2)
  have hu_meas : ∀ a, Measurable (fun ω : ∀ j, Γ.Z j × Γ.X j ↦ Γ.u i a (ω i).2) := fun a ↦
    (hc_meas a).comp (measurable_snd.comp (measurable_pi_apply i))
  have hu_int : ∀ a, Integrable (fun ω : ∀ j, Γ.Z j × Γ.X j ↦ Γ.u i a (ω i).2) Γ.μ := fun a ↦
    hh_pos_int.mono' (hu_meas a).aestronglyMeasurable (hh_pos_ae.mono fun ω hω ↦ hω a)
  have huPos_int : ∀ a, Integrable (uPos a) Γ.μ := fun a ↦ hh_pos_int.mono'
    (measurable_const.max (hu_meas a)).aestronglyMeasurable (hh_pos_ae.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (le_max_left 0 _)]
      exact max_le (hh_pos_nn ω) ((le_abs_self _).trans (hω a)))
  have huNeg_int : ∀ a, Integrable (uNeg a) Γ.μ := fun a ↦ hh_pos_int.mono'
    (measurable_const.max (hu_meas a).neg).aestronglyMeasurable (hh_pos_ae.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (le_max_left 0 _)]
      exact max_le (hh_pos_nn ω) ((neg_le_abs _).trans (hω a)))
  let w : (∀ j, Γ.A j) → Γ.Z i → ℝ := fun a z ↦
    rnPushforward Γ.μ τ (uPos a) z - rnPushforward Γ.μ τ (uNeg a) z
  have hw_meas : ∀ a, Measurable (w a) := fun a ↦
    (measurable_rnPushforward Γ.μ τ (uPos a)).sub (measurable_rnPushforward Γ.μ τ (uNeg a))
  have hw_props : ∀ a, Integrable (w a) ν ∧ ∀ S : Set (Γ.Z i), MeasurableSet S →
      ∫ z in S, w a z ∂ν = ∫ ω in τ ⁻¹' S, Γ.u i a (ω i).2 ∂Γ.μ := fun a ↦ by
    obtain ⟨hp_int, hp_eq⟩ :=
      integrable_rnPushforward_and_setIntegral hτ (fun _ ↦ le_max_left 0 _) (huPos_int a)
    obtain ⟨hn_int, hn_eq⟩ :=
      integrable_rnPushforward_and_setIntegral hτ (fun _ ↦ le_max_left 0 _) (huNeg_int a)
    refine ⟨hp_int.sub hn_int, fun S hS ↦ ?_⟩
    rw [integral_sub hp_int.integrableOn hn_int.integrableOn, hp_eq S hS, hn_eq S hS,
      ← integral_sub (huPos_int a).integrableOn (huNeg_int a).integrableOn]
    refine setIntegral_congr_fun (hτ hS) fun ω _ ↦ ?_
    dsimp [uPos, uNeg]
    rcases le_total 0 (Γ.u i a (ω i).2) with h | h <;>
      [rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero];
       rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]]
  exact ⟨w, H, hw_meas, hH_meas, hH_int, hH_nn, fun a ↦ (hw_props a).1,
    fun a ↦ ae_abs_le_of_setIntegral_abs_ae (hw_meas a) hH_meas (hw_props a).1 hH_int (hu_int a)
      hh_pos_int (hw_props a).2 hH_setInt (hh_pos_ae.mono fun ω hω ↦ hω a),
    fun a ↦ (hw_props a).2⟩

private noncomputable def actionOscENN {I : Type*} [Fintype I] (Γ : FiniteGameWithPrivateInfo I)
    (i : I) (a : ∀ j, Γ.A j) (k : ℕ) (ω : ∀ j, Γ.Z j × Γ.X j) : ℝ≥0∞ :=
  ⨆ b : {b : ∀ j, Γ.A j // dist b a < 1 / (k + 1 : ℝ)},
    ENNReal.ofReal |Γ.u i b.1 (ω i).2 - Γ.u i a (ω i).2|

private noncomputable def actionOsc {I : Type*} [Fintype I] (Γ : FiniteGameWithPrivateInfo I)
    (i : I) (a : ∀ j, Γ.A j) (k : ℕ) (ω : ∀ j, Γ.Z j × Γ.X j) : ℝ :=
  (actionOscENN Γ i a k ω).toReal

private lemma measurable_actionOsc {I : Type*} [Fintype I] (Γ : FiniteGameWithPrivateInfo I)
    (i : I) (hc_meas : ∀ a : ∀ j, Γ.A j, Measurable (Γ.u i a)) (a : ∀ j, Γ.A j) (k : ℕ) :
    Measurable (actionOsc Γ i a k) := by
  have h1 : ∀ b : ∀ j, Γ.A j,
      Measurable fun ω : ∀ j, Γ.Z j × Γ.X j ↦
        ENNReal.ofReal |Γ.u i b (ω i).2 - Γ.u i a (ω i).2| := fun b ↦
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (((hc_meas b).comp (measurable_snd.comp (measurable_pi_apply i))).sub
        ((hc_meas a).comp (measurable_snd.comp (measurable_pi_apply i)))))
  unfold actionOsc actionOscENN
  refine Measurable.ennreal_toReal (Measurable.iSup
    (f := fun (b : {b : ∀ j, Γ.A j // dist b a < 1 / (k + 1 : ℝ)})
      (ω : ∀ j, Γ.Z j × Γ.X j) ↦ ENNReal.ofReal |Γ.u i b.1 (ω i).2 - Γ.u i a (ω i).2|)
    fun b ↦ h1 b.1)

private lemma actionOsc_le_of_forall {I : Type*} [Fintype I] (Γ : FiniteGameWithPrivateInfo I)
    (i : I) (a : ∀ j, Γ.A j) (k : ℕ) (ω : ∀ j, Γ.Z j × Γ.X j) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ b : ∀ j, Γ.A j, dist b a < 1 / (k + 1 : ℝ) →
      |Γ.u i b (ω i).2 - Γ.u i a (ω i).2| ≤ C) : actionOsc Γ i a k ω ≤ C := by
  have h1 : actionOscENN Γ i a k ω ≤ ENNReal.ofReal C := by
    unfold actionOscENN; exact iSup_le fun b ↦ ENNReal.ofReal_le_ofReal (h b.1 b.2)
  simpa [actionOsc, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h1

private lemma le_actionOsc {I : Type*} [Fintype I] (Γ : FiniteGameWithPrivateInfo I)
    (i : I) (a b : ∀ j, Γ.A j) (k : ℕ) (ω : ∀ j, Γ.Z j × Γ.X j)
    (hdist : dist b a < 1 / (k + 1 : ℝ)) {C : ℝ}
    (hC : ∀ b' : ∀ j, Γ.A j, dist b' a < 1 / (k + 1 : ℝ) →
      |Γ.u i b' (ω i).2 - Γ.u i a (ω i).2| ≤ C) :
    |Γ.u i b (ω i).2 - Γ.u i a (ω i).2| ≤ actionOsc Γ i a k ω := by
  have hlt : actionOscENN Γ i a k ω < ⊤ := by
    unfold actionOscENN
    exact lt_of_le_of_lt (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (hC x.1 x.2))
      ENNReal.ofReal_lt_top
  have hENN : ENNReal.ofReal |Γ.u i b (ω i).2 - Γ.u i a (ω i).2| ≤ actionOscENN Γ i a k ω := by
    unfold actionOscENN
    exact le_iSup (fun b' : {b' : ∀ j, Γ.A j // dist b' a < 1 / (k + 1 : ℝ)} ↦
      ENNReal.ofReal |Γ.u i b'.1 (ω i).2 - Γ.u i a (ω i).2|) ⟨b, hdist⟩
  simpa [actionOsc, ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hlt.ne hENN

private lemma actionOsc_antitone {I : Type*} [Fintype I] (Γ : FiniteGameWithPrivateInfo I)
    (i : I) (a : ∀ j, Γ.A j) (k : ℕ) (ω : ∀ j, Γ.Z j × Γ.X j) {C : ℝ}
    (hC : ∀ b' : ∀ j, Γ.A j, dist b' a < 1 / (k + 1 : ℝ) →
      |Γ.u i b' (ω i).2 - Γ.u i a (ω i).2| ≤ C) :
    actionOsc Γ i a (k + 1) ω ≤ actionOsc Γ i a k ω := by
  have hlt : actionOscENN Γ i a k ω < ⊤ := by
    unfold actionOscENN
    exact lt_of_le_of_lt (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (hC x.1 x.2))
      ENNReal.ofReal_lt_top
  refine ENNReal.toReal_mono hlt.ne ?_
  unfold actionOscENN
  exact iSup_le fun b ↦ le_iSup (fun b' : {b' : ∀ j, Γ.A j // dist b' a < 1 / (k + 1 : ℝ)} ↦
    ENNReal.ofReal |Γ.u i b'.1 (ω i).2 - Γ.u i a (ω i).2|)
    ⟨b.1, b.2.trans_le (by gcongr; norm_num)⟩

private lemma exists_condExpUtility_osc {I : Type*} [Fintype I] (Γ : FiniteGameWithPrivateInfo I)
    [IsProbabilityMeasure Γ.μ] (i : I)
    (hc_cont : ∀ x_i : Γ.X i, Continuous (fun a : ∀ j, Γ.A j ↦ Γ.u i a x_i))
    (hc_meas : ∀ a : ∀ j, Γ.A j, Measurable (Γ.u i a))
    (h_pos : (∀ j, Γ.Z j × Γ.X j) → ℝ) (hh_pos_nn : ∀ ω, 0 ≤ h_pos ω)
    (hh_pos_int : Integrable h_pos Γ.μ)
    (hh_pos_ae : ∀ᵐ ω ∂Γ.μ, ∀ a : ∀ j, Γ.A j, |Γ.u i a (ω i).2| ≤ h_pos ω)
    (w : (∀ j, Γ.A j) → Γ.Z i → ℝ) (hw_meas : ∀ a, Measurable (w a))
    (hw_int : ∀ a, Integrable (w a) (Γ.μ.map fun ω ↦ (ω i).1))
    (hw_setInt : ∀ a (S : Set (Γ.Z i)), MeasurableSet S →
      ∫ z in S, w a z ∂(Γ.μ.map fun ω ↦ (ω i).1) =
        ∫ ω in (fun ω ↦ (ω i).1) ⁻¹' S, Γ.u i a (ω i).2 ∂Γ.μ) :
    ∃ O : (∀ j, Γ.A j) → ℕ → Γ.Z i → ℝ,
      (∀ a, ∀ᵐ z ∂(Γ.μ.map fun ω ↦ (ω i).1), Tendsto (fun k ↦ O a k z) atTop (𝓝 0)) ∧
      (∀ (a b : ∀ j, Γ.A j) (k : ℕ), dist b a < 1 / (k + 1 : ℝ) →
        ∀ᵐ z ∂(Γ.μ.map fun ω ↦ (ω i).1), |w b z - w a z| ≤ O a k z) := by
  let τ : (∀ j, Γ.Z j × Γ.X j) → Γ.Z i := fun ω ↦ (ω i).1
  have hτ : Measurable τ := measurable_fst.comp (measurable_pi_apply i)
  let ν : Measure (Γ.Z i) := Γ.μ.map τ
  have hu_int : ∀ a, Integrable (fun ω : ∀ j, Γ.Z j × Γ.X j ↦ Γ.u i a (ω i).2) Γ.μ := fun a ↦
    hh_pos_int.mono' ((hc_meas a).comp (measurable_snd.comp
      (measurable_pi_apply i))).aestronglyMeasurable (hh_pos_ae.mono fun ω hω ↦ hω a)
  have hnn : ∀ a k ω, 0 ≤ actionOsc Γ i a k ω := fun _ _ _ ↦ ENNReal.toReal_nonneg
  have hosc_bound : ∀ a k, ∀ᵐ ω ∂Γ.μ, actionOsc Γ i a k ω ≤ 2 * h_pos ω := fun a k ↦
    hh_pos_ae.mono fun ω hω ↦ actionOsc_le_of_forall Γ i a k ω (by linarith [hh_pos_nn ω])
      fun b _ ↦ (abs_sub _ _).trans <| (add_le_add (hω b) (hω a)).trans (two_mul _).symm.le
  have hosc_int : ∀ a k, Integrable (actionOsc Γ i a k) Γ.μ := fun a k ↦
    (hh_pos_int.const_mul 2).mono' (measurable_actionOsc Γ i hc_meas a k).aestronglyMeasurable
      ((hosc_bound a k).mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (hnn a k ω)])
  have hosc_tendsto_pt : ∀ a ω, Tendsto (fun k ↦ actionOsc Γ i a k ω) atTop (𝓝 0) := fun a ω ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (hc_cont (ω i).2).continuousAt (ε / 2) (half_pos hε)
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨K, fun k hk ↦ ?_⟩
    have h2 := actionOsc_le_of_forall Γ i a k ω (half_pos hε).le fun b hb ↦
      (hδ ((hb.trans_le (by gcongr)).trans hK)).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn a k ω)]; linarith
  have hosc_int_tendsto : ∀ a, Tendsto (fun k ↦ ∫ ω, actionOsc Γ i a k ω ∂Γ.μ) atTop (𝓝 0) :=
    fun a ↦ by
      rw [← integral_zero (∀ j, Γ.Z j × Γ.X j) ℝ (μ := Γ.μ)]
      exact tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * h_pos ω)
        (fun k ↦ (measurable_actionOsc Γ i hc_meas a k).aestronglyMeasurable)
        (hh_pos_int.const_mul 2)
        (fun k ↦ (hosc_bound a k).mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (hnn a k ω)])
        (Eventually.of_forall fun ω ↦ hosc_tendsto_pt a ω)
  let O : (∀ j, Γ.A j) → ℕ → Γ.Z i → ℝ := fun a k ↦ rnPushforward Γ.μ τ (actionOsc Γ i a k)
  have hO_meas : ∀ a k, Measurable (O a k) := fun a k ↦
    measurable_rnPushforward Γ.μ τ (actionOsc Γ i a k)
  have hO_nn : ∀ a k z, 0 ≤ O a k z := fun a k z ↦ rnPushforward_nonneg Γ.μ τ (actionOsc Γ i a k) z
  have hO_props : ∀ a k, Integrable (O a k) ν ∧ ∀ S : Set (Γ.Z i), MeasurableSet S →
      ∫ z in S, O a k z ∂ν = ∫ ω in τ ⁻¹' S, actionOsc Γ i a k ω ∂Γ.μ := fun a k ↦
    integrable_rnPushforward_and_setIntegral hτ (fun _ ↦ ENNReal.toReal_nonneg) (hosc_int a k)
  have hO_anti : ∀ a k, O a (k + 1) ≤ᵐ[ν] O a k := fun a k ↦ by
    refine ae_le_of_forall_setIntegral_le (hO_meas a (k + 1)) (hO_meas a k)
      (hO_props a (k + 1)).1 (hO_props a k).1 fun S hS ↦ ?_
    rw [(hO_props a (k + 1)).2 S hS, (hO_props a k).2 S hS]
    exact setIntegral_mono_ae (hosc_int a (k + 1)).integrableOn (hosc_int a k).integrableOn <|
      hh_pos_ae.mono fun ω hω ↦ actionOsc_antitone Γ i a k ω fun b' _ ↦
        (abs_sub _ _).trans <| (add_le_add (hω b') (hω a)).trans (two_mul _).symm.le
  have hO_tendsto_ae : ∀ a, ∀ᵐ z ∂ν, Tendsto (fun k ↦ O a k z) atTop (𝓝 0) := fun a ↦ by
    have hae_anti : ∀ᵐ z ∂ν, ∀ k, O a (k + 1) z ≤ O a k z := ae_all_iff.mpr (hO_anti a)
    let L : Γ.Z i → ℝ := fun z ↦ ⨅ k : ℕ, O a k z
    have hL_nn : ∀ z, 0 ≤ L z := fun z ↦ le_ciInf fun k ↦ hO_nn a k z
    have hO_le0 : ∀ k, ∀ᵐ z ∂ν, ‖O a k z‖ ≤ O a 0 z := fun k ↦ hae_anti.mono fun z hz ↦ by
      rw [Real.norm_of_nonneg (hO_nn a k z)]
      exact antitone_nat_of_succ_le (f := fun n ↦ O a n z) hz (Nat.zero_le k)
    have hL_lim_ae : ∀ᵐ z ∂ν, Tendsto (fun k ↦ O a k z) atTop (𝓝 (L z)) := hae_anti.mono fun z hz ↦
      tendsto_atTop_ciInf (antitone_nat_of_succ_le (f := fun n ↦ O a n z) hz)
        ⟨0, Set.forall_mem_range.mpr (hO_nn a · z)⟩
    have hL_int_lim := tendsto_integral_of_dominated_convergence (O a 0)
      (fun k ↦ (hO_meas a k).aestronglyMeasurable) (hO_props a 0).1 hO_le0 hL_lim_ae
    have hO_int_lim : Tendsto (fun k ↦ ∫ z, O a k z ∂ν) atTop (𝓝 0) := by
      rw [show (fun k ↦ ∫ z, O a k z ∂ν) = fun k ↦ ∫ ω, actionOsc Γ i a k ω ∂Γ.μ from
        funext fun k ↦ by simpa using (hO_props a k).2 Set.univ MeasurableSet.univ]
      exact hosc_int_tendsto a
    have hL_int : Integrable L ν := (hO_props a 0).1.mono'
      (Measurable.iInf (hO_meas a)).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (hL_nn z)]
        exact ciInf_le ⟨0, Set.forall_mem_range.mpr (hO_nn a · z)⟩ 0)
    have hL_ae0 : L =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hL_nn) hL_int).mp
        (tendsto_nhds_unique hL_int_lim hO_int_lim)
    filter_upwards [hL_lim_ae, hL_ae0] with z hlim hzero; simpa [hzero] using hlim
  refine ⟨O, hO_tendsto_ae, fun a b k hdist ↦ ?_⟩
  have hdiff_ae : ∀ᵐ ω ∂Γ.μ, |Γ.u i b (ω i).2 - Γ.u i a (ω i).2| ≤ actionOsc Γ i a k ω :=
    hh_pos_ae.mono fun ω hω ↦ le_actionOsc Γ i a b k ω hdist fun b' _ ↦
      (abs_sub _ _).trans <| (add_le_add (hω b') (hω a)).trans (two_mul _).symm.le
  refine ae_abs_le_of_setIntegral_abs_ae ((hw_meas b).sub (hw_meas a)) (hO_meas a k)
    ((hw_int b).sub (hw_int a)) (hO_props a k).1 ((hu_int b).sub (hu_int a))
    (hosc_int a k) (fun S hS ↦ ?_) (hO_props a k).2 hdiff_ae
  rw [integral_sub (hw_int b).integrableOn (hw_int a).integrableOn,
    hw_setInt b S hS, hw_setInt a S hS,
    ← integral_sub (hu_int b).integrableOn (hu_int a).integrableOn]; rfl

private lemma exists_condExpUtility {I : Type*} [Fintype I] (Γ : FiniteGameWithPrivateInfo I)
    [IsProbabilityMeasure Γ.μ]
    (hc_cont : ∀ i (x_i : Γ.X i), Continuous (fun a : ∀ j, Γ.A j ↦ Γ.u i a x_i))
    (hc_meas : ∀ i (a : ∀ j, Γ.A j), Measurable (Γ.u i a))
    (hd_ui : ∀ i, ∃ h : (∀ j, Γ.Z j × Γ.X j) → ℝ, Integrable h Γ.μ ∧
      ∀ᵐ ω ∂Γ.μ, ∀ a : ∀ j, Γ.A j, |Γ.u i a (ω i).2| ≤ h ω)
    (i : I) :
    ∃ (uBar : (∀ j, Γ.A j) → Γ.Z i → ℝ) (HBar : Γ.Z i → ℝ),
      (∀ a, Measurable (uBar a)) ∧ Measurable HBar ∧
      (Integrable HBar (Γ.μ.map fun ω ↦ (ω i).1)) ∧ (∀ z_i, 0 ≤ HBar z_i) ∧
      (∀ a z_i, |uBar a z_i| ≤ HBar z_i) ∧ (∀ z_i, Continuous (fun a ↦ uBar a z_i)) ∧
      (∀ a (S : Set (Γ.Z i)), MeasurableSet S →
        ∫ z_i in S, uBar a z_i ∂(Γ.μ.map fun ω ↦ (ω i).1) =
          ∫ ω in (fun ω : ∀ j, Γ.Z j × Γ.X j ↦ (ω i).1) ⁻¹' S,
            Γ.u i a (ω i).2 ∂Γ.μ) := by
  let ν : Measure (Γ.Z i) := Γ.μ.map fun ω ↦ (ω i).1
  obtain ⟨h₀, hh₀_int, hh₀_ae⟩ := hd_ui i
  let h_pos : (∀ j, Γ.Z j × Γ.X j) → ℝ := fun ω ↦ max 0 (h₀ ω)
  have hh_pos_int : Integrable h_pos Γ.μ := (integrable_zero _ _ _).sup hh₀_int
  have hh_pos_nn : ∀ ω, 0 ≤ h_pos ω := fun ω ↦ le_max_left 0 _
  have hh_pos_ae : ∀ᵐ ω ∂Γ.μ, ∀ a : ∀ j, Γ.A j, |Γ.u i a (ω i).2| ≤ h_pos ω :=
    hh₀_ae.mono fun ω hω a ↦ (hω a).trans (le_max_right 0 _)
  obtain ⟨w, H, hw_meas, hH_meas, hH_int, hH_nn, hw_int, hw_bound, hw_setInt⟩ :=
    exists_condExpUtility_raw Γ i (hc_meas i) h_pos hh_pos_nn hh_pos_int hh_pos_ae
  obtain ⟨O, hO_tendsto_ae, hw_osc⟩ := exists_condExpUtility_osc Γ i (hc_cont i) (hc_meas i)
    h_pos hh_pos_nn hh_pos_int hh_pos_ae w hw_meas hw_int hw_setInt
  let N₁ : Set (Γ.Z i) := ⋃ a : ∀ j, Γ.A j, {z | ¬(|w a z| ≤ H z)}
  let N₂ : Set (Γ.Z i) := ⋃ a : ∀ j, Γ.A j, {z | ¬Tendsto (fun k ↦ O a k z) atTop (𝓝 0)}
  let N₃ : Set (Γ.Z i) := ⋃ p : (∀ j, Γ.A j) × (∀ j, Γ.A j) × ℕ,
    if dist p.2.1 p.1 < 1 / (p.2.2 + 1 : ℝ) then {z | ¬(|w p.2.1 z - w p.1 z| ≤ O p.1 p.2.2 z)}
    else ∅
  have hN_null : ν (N₁ ∪ N₂ ∪ N₃) = 0 := by
    refine measure_union_null (measure_union_null (measure_iUnion_null fun a ↦ ae_iff.mp
      (hw_bound a)) (measure_iUnion_null fun a ↦ ae_iff.mp (hO_tendsto_ae a)))
      (measure_iUnion_null fun p ↦ ?_)
    split_ifs with hdist <;> [exact ae_iff.mp (hw_osc p.1 p.2.1 p.2.2 hdist); exact measure_empty]
  classical
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hN_null
  have hae_N : ∀ᵐ z ∂ν, z ∉ N := ae_iff.mpr (by simpa using hN_zero)
  let uBar : (∀ j, Γ.A j) → Γ.Z i → ℝ := fun a z ↦ if z ∈ N then 0 else w a z
  let HBar : Γ.Z i → ℝ := fun z ↦ if z ∈ N then 0 else H z
  refine ⟨uBar, HBar, fun a ↦ Measurable.ite hN_meas measurable_const (hw_meas a),
    Measurable.ite hN_meas measurable_const hH_meas,
    hH_int.congr (hae_N.mono fun z hz ↦ by simp only [HBar, hz, ↓reduceIte]),
    fun z ↦ by dsimp [HBar]; split_ifs <;> [exact le_rfl; exact hH_nn z], ?_, ?_, ?_⟩
  · intro a z
    by_cases hz : z ∈ N
    · simp [uBar, HBar, hz]
    · have hz1' : |w a z| ≤ H z := by
        by_contra hnot; exact hz (hN_sub (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨a, hnot⟩))))
      dsimp [uBar, HBar]; simpa [hz] using hz1'
  · intro z
    by_cases hz : z ∈ N
    · simp only [uBar, hz, ↓reduceIte]; exact continuous_const
    · rw [continuous_iff_continuousAt]; intro a; rw [Metric.continuousAt_iff]; intro ε hε
      have hlim : Tendsto (fun k ↦ O a k z) atTop (𝓝 0) := by
        by_contra hnot; exact hz (hN_sub (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a, hnot⟩))))
      obtain ⟨k, hk⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
      refine ⟨1 / (k + 1 : ℝ), by positivity, fun {b} hb ↦ ?_⟩
      have hbound : |w b z - w a z| ≤ O a k z := by
        by_contra hnot
        refine hz (hN_sub (Or.inr (Set.mem_iUnion.mpr ⟨(a, b, k), ?_⟩)))
        simp only [hb, ↓reduceIte, Set.mem_ofPred_eq]; exact hnot
      dsimp [uBar]; simpa [hz, Real.dist_eq] using hbound.trans_lt (hk k le_rfl)
  · intro a S hS
    have hae_eq : uBar a =ᵐ[ν] w a := hae_N.mono fun z hz ↦ by dsimp [uBar]; simp [hz]
    rw [setIntegral_congr_ae hS (hae_eq.mono fun z hz _ ↦ hz), hw_setInt a S hS]

end RadonNikodymConditionalUtility

section ConditionalPayoff

private lemma secondCountable_of_countable_metric (Y : Type*) [MetricSpace Y] [Countable Y] :
    SecondCountableTopology Y := by
  have : TopologicalSpace.SeparableSpace Y := ⟨⟨Set.univ, Set.countable_univ, dense_univ⟩⟩
  exact UniformSpace.secondCountable_of_separable Y

private noncomputable def diracProb (Y : Type*) [MeasurableSpace Y]
    (y : Y) : ProbabilityMeasure Y :=
  ⟨Measure.dirac y, inferInstance⟩

private lemma continuous_diracProb (Y : Type*) [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [MeasurableSingletonClass Y] : Continuous (diracProb Y) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  simpa [diracProb, integral_dirac] using f.continuous

private noncomputable def condPay {I : Type*} [Fintype I] [DecidableEq I]
    (Γ : FiniteGameWithPrivateInfo I) (i : I)
    (uBar : (∀ j, Γ.A j) → Γ.Z i → ℝ) (z_i : Γ.Z i)
    (lam : ∀ j, ProbabilityMeasure (Γ.A j)) (a_i : Γ.A i) : ℝ :=
  ∫ a : ∀ j, Γ.A j, uBar a z_i ∂((ProbabilityMeasure.pi
    (Function.update lam i (diracProb (Γ.A i) a_i)) :
      ProbabilityMeasure (∀ j, Γ.A j)) : Measure (∀ j, Γ.A j))

private lemma continuous_condPay {I : Type*} [Fintype I] [DecidableEq I]
    (Γ : FiniteGameWithPrivateInfo I) (i : I)
    (uBar : (∀ j, Γ.A j) → Γ.Z i → ℝ) (z_i : Γ.Z i)
    (hu_bound : ∃ C : ℝ, ∀ a : ∀ j, Γ.A j, |uBar a z_i| ≤ C)
    (hu_cont : Continuous (fun a : ∀ j, Γ.A j ↦ uBar a z_i)) :
    Continuous (fun p : (∀ j, ProbabilityMeasure (Γ.A j)) × Γ.A i ↦
      condPay Γ i uBar z_i p.1 p.2) := by
  have : ∀ j, SecondCountableTopology (Γ.A j) := fun j ↦ secondCountable_of_countable_metric _
  have hmap_cont : Continuous (fun p : (∀ j, ProbabilityMeasure (Γ.A j)) × Γ.A i ↦
      ProbabilityMeasure.pi (Function.update p.1 i (diracProb (Γ.A i) p.2))) := by
    refine ProbabilityMeasure.continuous_pi.comp (continuous_pi fun j ↦ ?_)
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
      exact (continuous_diracProb (Γ.A j)).comp continuous_snd
    · simp only [Function.update_of_ne hj]; exact (continuous_apply j).comp continuous_fst
  obtain ⟨C, hC⟩ := hu_bound
  let f : (∀ j, Γ.A j) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun a ↦ uBar a z_i) hu_cont C fun a ↦ by simpa [Real.norm_eq_abs] using hC a
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hmap_cont

private lemma condPay_hasSum {I : Type*} [Fintype I] [DecidableEq I]
    (Γ : FiniteGameWithPrivateInfo I) (i : I)
    (uBar : (∀ j, Γ.A j) → Γ.Z i → ℝ) (z_i : Γ.Z i)
    (hu_bound : ∃ C : ℝ, ∀ a : ∀ j, Γ.A j, |uBar a z_i| ≤ C)
    (hu_cont : Continuous (fun a : ∀ j, Γ.A j ↦ uBar a z_i))
    (lam : ∀ j, ProbabilityMeasure (Γ.A j)) (a_i : Γ.A i) :
    HasSum (fun a : ∀ j, Γ.A j ↦
      ((ProbabilityMeasure.pi (Function.update lam i (diracProb (Γ.A i) a_i)) :
        ProbabilityMeasure (∀ j, Γ.A j)) : Measure (∀ j, Γ.A j)).real {a} * uBar a z_i)
      (condPay Γ i uBar z_i lam a_i) := by
  have : ∀ j, SecondCountableTopology (Γ.A j) := fun j ↦ secondCountable_of_countable_metric _
  have : BorelSpace (∀ j, Γ.A j) := Pi.borelSpace
  have : MeasurableSingletonClass (∀ j, Γ.A j) := inferInstance
  let μp : Measure (∀ j, Γ.A j) := (ProbabilityMeasure.pi
    (Function.update lam i (diracProb (Γ.A i) a_i)) : ProbabilityMeasure (∀ j, Γ.A j))
  obtain ⟨C, hC⟩ := hu_bound
  have hint : Integrable (fun a : ∀ j, Γ.A j ↦ uBar a z_i) μp :=
    Integrable.of_bound hu_cont.aestronglyMeasurable C
      (Eventually.of_forall fun a ↦ by simpa [Real.norm_eq_abs] using hC a)
  have hsum := hasSum_integral_iUnion (fun a : ∀ j, Γ.A j ↦ measurableSet_singleton a)
    (fun a b hab ↦ Set.disjoint_singleton.mpr hab) hint.integrableOn
  rw [show (⋃ a : ∀ j, Γ.A j, ({a} : Set (∀ j, Γ.A j))) = Set.univ from by ext x; simp,
    setIntegral_univ] at hsum
  simp only [integral_singleton, smul_eq_mul] at hsum; exact hsum

private lemma measurable_condPay {I : Type*} [Fintype I] [DecidableEq I]
    (Γ : FiniteGameWithPrivateInfo I) (i : I)
    (uBar : (∀ j, Γ.A j) → Γ.Z i → ℝ) (HBar : Γ.Z i → ℝ)
    (hu_meas : ∀ a, Measurable (uBar a))
    (hu_bound : ∀ a z_i, |uBar a z_i| ≤ HBar z_i)
    (hu_cont : ∀ z_i, Continuous (fun a ↦ uBar a z_i))
    (lam : ∀ j, ProbabilityMeasure (Γ.A j)) (a_i : Γ.A i) :
    Measurable (fun z_i : Γ.Z i ↦ condPay Γ i uBar z_i lam a_i) := by
  classical
  let e : Encodable (∀ j, Γ.A j) := Encodable.ofCountable (∀ j, Γ.A j)
  let μp : Measure (∀ j, Γ.A j) := (ProbabilityMeasure.pi
    (Function.update lam i (diracProb (Γ.A i) a_i)) : ProbabilityMeasure (∀ j, Γ.A j))
  let term : ℕ → Γ.Z i → ℝ := fun n z_i ↦
    match @Encodable.decode₂ (∀ j, Γ.A j) e n with
    | some a => μp.real {a} * uBar a z_i
    | none => 0
  have hterm_meas : ∀ n : ℕ, Measurable (term n) := fun n ↦ by
    dsimp [term]; cases @Encodable.decode₂ (∀ j, Γ.A j) e n with
    | some a => exact measurable_const.mul (hu_meas a)
    | none => exact measurable_const
  refine measurable_of_tendsto_metrizable
    (f := fun N z_i ↦ ∑ n ∈ Finset.range N, term n z_i)
    (fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦ hterm_meas n)
    (tendsto_pi_nhds.mpr fun z_i ↦ ?_)
  have hhas_nat : HasSum (fun n ↦ term n z_i) (condPay Γ i uBar z_i lam a_i) := by
    refine (Function.Injective.hasSum_iff (@Encodable.encode_injective _ e) fun n hn ↦ ?_).mp ?_
    · dsimp [term]; cases hdec : @Encodable.decode₂ (∀ j, Γ.A j) e n with
      | none => rfl
      | some a => exact absurd ⟨a, (@Encodable.mem_decode₂ _ e n a).mp hdec⟩ hn
    · rw [show (fun n ↦ term n z_i) ∘ (@Encodable.encode _ e) =
          fun a ↦ μp.real {a} * uBar a z_i from by
        ext a; dsimp [term]; rw [@Encodable.decode₂_encode _ e]]
      exact condPay_hasSum Γ i uBar z_i ⟨HBar z_i, fun a ↦ hu_bound a z_i⟩ (hu_cont z_i) lam a_i
  exact hhas_nat.tendsto_sum_nat

private lemma measurable_condPay_comp {I : Type*} [Fintype I] [DecidableEq I]
    (Γ : FiniteGameWithPrivateInfo I) (i : I)
    (uBar : (∀ j, Γ.A j) → Γ.Z i → ℝ) (HBar : Γ.Z i → ℝ)
    (hu_meas : ∀ a, Measurable (uBar a))
    (hu_bound : ∀ a z_i, |uBar a z_i| ≤ HBar z_i)
    (hu_cont : ∀ z_i, Continuous (fun a ↦ uBar a z_i))
    (lam : ∀ j, ProbabilityMeasure (Γ.A j)) {f : Γ.Z i → Γ.A i} (hf : Measurable f) :
    Measurable (fun z_i ↦ condPay Γ i uBar z_i lam (f z_i)) := by
  intro S hS
  have heq : (fun z_i ↦ condPay Γ i uBar z_i lam (f z_i)) ⁻¹' S =
      ⋃ a_i : Γ.A i, (f ⁻¹' {a_i}) ∩ (fun z_i ↦ condPay Γ i uBar z_i lam a_i) ⁻¹' S := by
    ext z_i
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hz ↦ ⟨f z_i, rfl, hz⟩, fun ⟨a_i, ha, hz⟩ ↦ ha ▸ hz⟩
  rw [heq]
  exact MeasurableSet.iUnion fun a_i ↦ (hf (measurableSet_singleton a_i)).inter
    ((measurable_condPay Γ i uBar HBar hu_meas hu_bound hu_cont lam a_i) hS)

end ConditionalPayoff

section TubeAndBestResponse

private lemma isOpen_univ_pi_tube_fin :
    ∀ (n : ℕ) {Y : Fin n → Type*} [∀ i, TopologicalSpace (Y i)]
      {C : ∀ i, Set (Y i)} {U : Set (∀ i, Y i)},
      (∀ i, IsCompact (C i)) → IsOpen U → Set.univ.pi C ⊆ U →
      ∃ W : ∀ i, Set (Y i), (∀ i, IsOpen (W i)) ∧ (∀ i, C i ⊆ W i) ∧ Set.univ.pi W ⊆ U
  | 0, _, _, _, U, _, _, hsub => by
    have hU : U = Set.univ := Set.eq_univ_of_forall fun _ ↦ hsub fun i _ ↦ Fin.elim0 i
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by
      rw [hU]; exact Set.subset_univ _⟩
  | n + 1, Y, _, C, U, hC, hU, hsub => by
    let e : (∀ i : Fin (n + 1), Y i) ≃ₜ Y 0 × (∀ j : Fin n, Y j.succ) :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        invFun := fun p ↦ Fin.cases p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun _ ↦ Prod.ext rfl rfl
        continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun j ↦ continuous_apply _)
        continuous_invFun := continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i }
    have hsub' : C 0 ×ˢ (Set.univ.pi fun j : Fin n ↦ C j.succ) ⊆ e.symm ⁻¹' U := by
      rintro ⟨y₀, y'⟩ ⟨hy₀, hy'⟩
      exact hsub fun i _ ↦ Fin.cases hy₀ (fun j ↦ hy' j (Set.mem_univ j)) i
    obtain ⟨W₀, V, hW₀_open, hV_open, hC₀W₀, hCV, hWV_sub⟩ :=
      generalized_tube_lemma (hC 0) (isCompact_univ_pi fun j ↦ hC j.succ)
        (hU.preimage e.symm.continuous) hsub'
    obtain ⟨W', hW'_open, hCW', hW'V⟩ :=
      isOpen_univ_pi_tube_fin n (fun j ↦ hC j.succ) hV_open hCV
    refine ⟨Fin.cases W₀ W', fun i ↦ Fin.cases hW₀_open hW'_open i,
      fun i ↦ Fin.cases hC₀W₀ hCW' i, fun y hy ↦ ?_⟩
    rw [← e.left_inv y]
    exact hWV_sub ⟨hy 0 (Set.mem_univ 0), hW'V fun j _ ↦ hy j.succ (Set.mem_univ j.succ)⟩

private lemma isOpen_univ_pi_tube {I : Type*} [Finite I] {Y : I → Type*}
    [∀ i, TopologicalSpace (Y i)] {C : ∀ i, Set (Y i)} {U : Set (∀ i, Y i)}
    (hC : ∀ i, IsCompact (C i)) (hU : IsOpen U) (hsub : Set.univ.pi C ⊆ U) :
    ∃ W : ∀ i, Set (Y i), (∀ i, IsOpen (W i)) ∧ (∀ i, C i ⊆ W i) ∧ Set.univ.pi W ⊆ U := by
  classical
  let _ := Fintype.ofFinite I
  let eqv : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let e : (∀ k, Y (eqv k)) ≃ₜ (∀ i, Y i) := Homeomorph.piCongrLeft eqv
  obtain ⟨W', hW'_open, hCW', hW'U⟩ := isOpen_univ_pi_tube_fin (Fintype.card I)
    (fun k ↦ hC (eqv k)) (hU.preimage e.continuous) fun g hg ↦ hsub fun i _ ↦ by
      have h_eq : e g (eqv (eqv.symm i)) = g (eqv.symm i) := by
        have hinv := congrFun (e.left_inv g) (eqv.symm i)
        change e.symm (e g) (eqv.symm i) = g (eqv.symm i) at hinv
        rwa [Homeomorph.piCongrLeft_symm_apply] at hinv
      rw [← eqv.apply_symm_apply i, h_eq]; exact hg (eqv.symm i) (Set.mem_univ _)
  let pre : Fin (Fintype.card I) → ∀ i, Set (Y i) := fun k i ↦
    {x : Y i | ∀ h : eqv k = i, h.symm ▸ x ∈ W' k}
  let W : ∀ i, Set (Y i) := fun i ↦ ⋂ k : Fin (Fintype.card I), pre k i
  refine ⟨W, fun i ↦ isOpen_iInter_of_finite fun k ↦ ?_, fun i x hx ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hex : eqv k = i
    · rw [show pre k i = {x : Y i | hex.symm ▸ x ∈ W' k} from by
        ext x; exact ⟨fun h ↦ h hex, fun h _ ↦ h⟩]
      subst hex; exact hW'_open k
    · rw [show pre k i = Set.univ from by ext x; simp [pre, hex]]; exact isOpen_univ
  · refine Set.mem_iInter.mpr fun k h ↦ ?_; subst h; exact hCW' k hx
  · rw [← e.apply_symm_apply y]
    exact hW'U fun k _ ↦ by
      simpa [e, Homeomorph.piCongrLeft_symm_apply, pre] using
        Set.mem_iInter.mp (hy (eqv k) (Set.mem_univ _)) k rfl

private lemma upperHemicontinuousOn_univ_pi {X I : Type*} [Finite I] [TopologicalSpace X]
    {Y : I → Type*} [∀ i, TopologicalSpace (Y i)] {K : Set X} {Φ : ∀ i, X → Set (Y i)}
    (hΦ : ∀ i, UpperHemicontinuousOn (Φ i) K)
    (hcpt : ∀ i, ∀ x ∈ K, IsCompact (Φ i x)) :
    UpperHemicontinuousOn (fun x ↦ Set.univ.pi fun i ↦ Φ i x) K := by
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  intro x hxK U hU hsub
  obtain ⟨W, hW_open, hW_sup, hW_sub⟩ :=
    isOpen_univ_pi_tube (fun i ↦ hcpt i x hxK) hU hsub
  have hnhds : ∀ i : I, ∀ᶠ x' in 𝓝[K] x, Φ i x' ⊆ W i := fun i ↦
    upperHemicontinuousOn_iff_forall_isOpen.mp (hΦ i) x hxK (W i) (hW_open i) (hW_sup i)
  filter_upwards [Filter.eventually_all.mpr hnhds] with x' hx'
  exact (Set.pi_mono fun i _ ↦ hx' i).trans hW_sub

end TubeAndBestResponse

section PayoffIdentityAndNash

private noncomputable def stratDist {I : Type*} [Fintype I]
    (Γ : FiniteGameWithPrivateInfo I) [IsProbabilityMeasure Γ.μ]
    (j : I) (g_j : Γ.Z j → Γ.A j) (hg_j : Measurable g_j) : ProbabilityMeasure (Γ.A j) :=
  ⟨(Γ.μ.map fun ω : ∀ k, Γ.Z k × Γ.X k ↦ (ω j).1).map g_j,
    (Measure.isProbabilityMeasure_map_iff hg_j.aemeasurable).mpr
      ((Measure.isProbabilityMeasure_map_iff
        (measurable_fst.comp (measurable_pi_apply j)).aemeasurable).mpr inferInstance)⟩

private lemma coe_stratDist {I : Type*} [Fintype I]
    (Γ : FiniteGameWithPrivateInfo I) [IsProbabilityMeasure Γ.μ]
    (j : I) (g_j : Γ.Z j → Γ.A j) (hg_j : Measurable g_j) :
    (stratDist Γ j g_j hg_j : Measure (Γ.A j)) =
      (Γ.μ.map fun ω : ∀ k, Γ.Z k × Γ.X k ↦ (ω j).1).map g_j :=
  rfl

private lemma expectedPayoff_term_eq {I : Type*} [Fintype I] [DecidableEq I]
    (Γ : FiniteGameWithPrivateInfo I) [IsProbabilityMeasure Γ.μ]
    (hb : ∀ i, ProbabilityTheory.iIndep
      (fun j : I ↦ if j = i then
        MeasurableSpace.comap (fun ω : ∀ k, Γ.Z k × Γ.X k ↦ ω i) inferInstance
      else
        MeasurableSpace.comap (fun ω : ∀ k, Γ.Z k × Γ.X k ↦ (ω j).1) inferInstance) Γ.μ)
    (hc_meas : ∀ i (a : ∀ j, Γ.A j), Measurable (Γ.u i a))
    (i : I) (uBar : (∀ j, Γ.A j) → Γ.Z i → ℝ)
    (hu_setInt : ∀ a (S : Set (Γ.Z i)), MeasurableSet S →
      ∫ z_i in S, uBar a z_i ∂(Γ.μ.map fun ω ↦ (ω i).1) =
        ∫ ω in (fun ω : ∀ j, Γ.Z j × Γ.X j ↦ (ω i).1) ⁻¹' S, Γ.u i a (ω i).2 ∂Γ.μ)
    (g : ∀ j, Γ.Z j → Γ.A j) (hg : ∀ j, Measurable (g j)) (a : ∀ j, Γ.A j) :
    ∫ ω in {ω : ∀ k, Γ.Z k × Γ.X k | ∀ j, g j (ω j).1 = a j}, Γ.u i a (ω i).2 ∂Γ.μ =
      ∫ z_i, (g i ⁻¹' {a i}).indicator
        (fun z_i ↦ (∏ j ∈ Finset.univ.erase i,
          (stratDist Γ j (g j) (hg j) : Measure (Γ.A j)).real {a j}) * uBar a z_i)
        z_i ∂(Γ.μ.map fun ω : ∀ k, Γ.Z k × Γ.X k ↦ (ω i).1) := by
  let τ : ∀ j : I, (∀ k, Γ.Z k × Γ.X k) → Γ.Z j := fun j ω ↦ (ω j).1
  have hτ : ∀ j, Measurable (τ j) := fun j ↦ measurable_fst.comp (measurable_pi_apply j)
  let m : I → MeasurableSpace (∀ k, Γ.Z k × Γ.X k) := fun j ↦
    if j = i then MeasurableSpace.comap (fun ω : ∀ k, Γ.Z k × Γ.X k ↦ ω i) inferInstance
    else MeasurableSpace.comap (fun ω : ∀ k, Γ.Z k × Γ.X k ↦ (ω j).1) inferInstance
  have hm_le : ∀ j, m j ≤ MeasurableSpace.pi := fun j ↦ by
    dsimp [m]; split_ifs <;> [exact (measurable_pi_apply i).comap_le; exact (hτ j).comap_le]
  have h_ind : Indep (m i) (⨆ j ∈ ({i}ᶜ : Set I), m j) Γ.μ := by
    simpa only [iSup_singleton] using indep_iSup_of_disjoint hm_le (hb i)
      (Set.disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr (Set.mem_singleton i)))
  have hm_rest_le : (⨆ j ∈ ({i}ᶜ : Set I), m j) ≤ MeasurableSpace.pi := iSup₂_le fun j _ ↦ hm_le j
  let Ea : Set (∀ k, Γ.Z k × Γ.X k) := {ω | ∀ j, g j (τ j ω) = a j}
  have hEa_meas : MeasurableSet Ea := by
    rw [show Ea = ⋂ j : I, (fun ω ↦ g j (τ j ω)) ⁻¹' {a j} from by ext ω; simp [Ea]]
    exact MeasurableSet.iInter fun j ↦ ((hg j).comp (hτ j)) (measurableSet_singleton (a j))
  let S_i : Set (Γ.Z i) := g i ⁻¹' {a i}
  have hS_i : MeasurableSet S_i := (hg i) (measurableSet_singleton (a i))
  let E_i : Set (∀ k, Γ.Z k × Γ.X k) := τ i ⁻¹' S_i
  let E_rest : Set (∀ k, Γ.Z k × Γ.X k) := ⋂ j ∈ ({i}ᶜ : Set I), {ω | g j (τ j ω) = a j}
  have hEa_eq : Ea = E_i ∩ E_rest := by
    ext ω
    simp only [Ea, E_i, E_rest, S_i, τ, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨h i, fun j _ ↦ h j⟩, fun ⟨hi, hrest⟩ j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj; exact hi
    · exact hrest j hj
  have hE_rest_m : MeasurableSet[⨆ j ∈ ({i}ᶜ : Set I), m j] E_rest := by
    refine MeasurableSet.biInter (Set.to_countable _) fun j hj ↦ ?_
    have hne : j ≠ i := by simpa using hj
    have hmj : MeasurableSet[m j] {ω | g j (τ j ω) = a j} := by
      rw [show m j = MeasurableSpace.comap (fun ω : ∀ k, Γ.Z k × Γ.X k ↦ (ω j).1) inferInstance by
        simp [m, hne]]
      exact ⟨g j ⁻¹' {a j}, (hg j) (measurableSet_singleton (a j)), rfl⟩
    exact le_iSup₂ (f := fun j _ ↦ m j) j hj _ hmj
  let X₁ : (∀ k, Γ.Z k × Γ.X k) → ℝ := E_i.indicator (fun ω ↦ Γ.u i a (ω i).2)
  let X₂ : (∀ k, Γ.Z k × Γ.X k) → ℝ := E_rest.indicator (fun _ ↦ (1 : ℝ))
  have hX₁_mi : Measurable[m i] X₁ := by
    rw [show m i = MeasurableSpace.comap (fun ω : ∀ k, Γ.Z k × Γ.X k ↦ ω i) inferInstance by
      simp [m]]
    let φ : Γ.Z i × Γ.X i → ℝ := (S_i ×ˢ Set.univ).indicator fun p ↦ Γ.u i a p.2
    have hX₁_eq : X₁ = φ ∘ fun ω : ∀ k, Γ.Z k × Γ.X k ↦ ω i := by
      ext ω; by_cases hω : (ω i).1 ∈ S_i <;> simp [X₁, φ, E_i, τ, hω]
    rw [hX₁_eq]
    exact (((hc_meas i a).comp measurable_snd).indicator (hS_i.prod MeasurableSet.univ)).comp
      (Measurable.of_comap_le le_rfl)
  have hX₂_m : Measurable[⨆ j ∈ ({i}ᶜ : Set I), m j] X₂ :=
    measurable_const.indicator hE_rest_m
  have h_indFun : X₁ ⟂ᵢ[Γ.μ] X₂ := indep_of_indep_of_le_left
    (indep_of_indep_of_le_right h_ind (measurable_iff_comap_le.mp hX₂_m))
    (measurable_iff_comap_le.mp hX₁_mi)
  have hprod_eq : (fun ω ↦ X₁ ω * X₂ ω) = Ea.indicator (fun ω ↦ Γ.u i a (ω i).2) := by
    ext ω; rw [hEa_eq]; by_cases h1 : ω ∈ E_i <;> by_cases h2 : ω ∈ E_rest <;> simp [X₁, X₂, h1, h2]
  have hX_mul := h_indFun.integral_fun_mul_eq_mul_integral
    (hX₁_mi.mono (hm_le i) le_rfl).aestronglyMeasurable
    (hX₂_m.mono hm_rest_le le_rfl).aestronglyMeasurable
  have hX₂_int : ∫ ω, X₂ ω ∂Γ.μ = Γ.μ.real E_rest := by
    simp [X₂, integral_indicator (hm_rest_le _ hE_rest_m), measureReal_def]
  let cProd : ℝ := ∏ j ∈ Finset.univ.erase i,
    (stratDist Γ j (g j) (hg j) : Measure (Γ.A j)).real {a j}
  have hE_rest_meas : Γ.μ.real E_rest = cProd := by
    let B : I → Set (∀ k, Γ.Z k × Γ.X k) := fun j ↦
      if j = i then Set.univ else {ω | g j (τ j ω) = a j}
    have hB_meas : ∀ j, MeasurableSet[m j] (B j) := fun j ↦ by
      by_cases hj : j = i
      · simp [B, hj]
      · simp only [B, hj, ↓reduceIte]
        rw [show m j = MeasurableSpace.comap (fun ω : ∀ k, Γ.Z k × Γ.X k ↦ (ω j).1)
          inferInstance by simp [m, hj]]
        exact ⟨g j ⁻¹' {a j}, (hg j) (measurableSet_singleton (a j)), rfl⟩
    have hE_rest_eq : E_rest = ⋂ j : I, B j := by
      ext ω
      simp only [E_rest, Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, B]
      refine ⟨fun h j ↦ ?_, fun h j hj ↦ by simpa [hj] using h j⟩
      split_ifs with hj <;> [exact Set.mem_univ _; exact h j hj]
    have hreal_inter : Γ.μ.real E_rest = ∏ j : I, Γ.μ.real (B j) := by
      simp [measureReal_def, hE_rest_eq, (hb i).meas_iInter hB_meas, ENNReal.toReal_prod]
    rw [hreal_inter, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      show Γ.μ.real (B i) = 1 by simp [B, measureReal_def], one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [B, hne, ↓reduceIte, measureReal_def, coe_stratDist,
      Measure.map_apply (hg j) (measurableSet_singleton (a j))]
    rw [Measure.map_apply (hτ j) ((hg j) (measurableSet_singleton (a j)))]; rfl
  have hX₁_int : ∫ ω, X₁ ω ∂Γ.μ = ∫ z_i in S_i, uBar a z_i ∂(Γ.μ.map fun ω ↦ (ω i).1) := by
    dsimp [X₁, E_i, τ]; rw [integral_indicator ((hτ i) hS_i), hu_setInt a S_i hS_i]
  calc ∫ ω in Ea, Γ.u i a (ω i).2 ∂Γ.μ
      = ∫ ω, Ea.indicator (fun ω ↦ Γ.u i a (ω i).2) ω ∂Γ.μ := (integral_indicator hEa_meas).symm
    _ = ∫ ω, X₁ ω * X₂ ω ∂Γ.μ := by simp [hprod_eq]
    _ = (∫ ω, X₁ ω ∂Γ.μ) * (∫ ω, X₂ ω ∂Γ.μ) := hX_mul
    _ = cProd * ∫ z_i in S_i, uBar a z_i ∂(Γ.μ.map fun ω ↦ (ω i).1) := by
        rw [hX₁_int, hX₂_int, hE_rest_meas, mul_comm]
    _ = ∫ z_i in S_i, cProd * uBar a z_i ∂(Γ.μ.map fun ω ↦ (ω i).1) :=
        (integral_const_mul _ _).symm
    _ = ∫ z_i, S_i.indicator (fun z_i ↦ cProd * uBar a z_i) z_i
          ∂(Γ.μ.map fun ω ↦ (ω i).1) := (integral_indicator hS_i).symm

private lemma expectedPayoff_eq_integral_condPay {I : Type*} [Fintype I] [DecidableEq I]
    (Γ : FiniteGameWithPrivateInfo I) [IsProbabilityMeasure Γ.μ]
    (hb : ∀ i, ProbabilityTheory.iIndep
      (fun j : I ↦ if j = i then
        MeasurableSpace.comap (fun ω : ∀ k, Γ.Z k × Γ.X k ↦ ω i) inferInstance
      else
        MeasurableSpace.comap (fun ω : ∀ k, Γ.Z k × Γ.X k ↦ (ω j).1) inferInstance) Γ.μ)
    (hc_meas : ∀ i (a : ∀ j, Γ.A j), Measurable (Γ.u i a))
    (hd_ui : ∀ i, ∃ h : (∀ j, Γ.Z j × Γ.X j) → ℝ, Integrable h Γ.μ ∧
      ∀ᵐ ω ∂Γ.μ, ∀ a : ∀ j, Γ.A j, |Γ.u i a (ω i).2| ≤ h ω)
    (i : I) (uBar : (∀ j, Γ.A j) → Γ.Z i → ℝ) (HBar : Γ.Z i → ℝ)
    (hu_meas : ∀ a, Measurable (uBar a)) (hH_meas : Measurable HBar)
    (hH_int : Integrable HBar (Γ.μ.map fun ω ↦ (ω i).1))
    (hu_bound : ∀ a z_i, |uBar a z_i| ≤ HBar z_i)
    (hu_cont : ∀ z_i, Continuous (fun a ↦ uBar a z_i))
    (hu_setInt : ∀ a (S : Set (Γ.Z i)), MeasurableSet S →
      ∫ z_i in S, uBar a z_i ∂(Γ.μ.map fun ω ↦ (ω i).1) =
        ∫ ω in (fun ω : ∀ j, Γ.Z j × Γ.X j ↦ (ω i).1) ⁻¹' S, Γ.u i a (ω i).2 ∂Γ.μ)
    (g : ∀ j, Γ.Z j → Γ.A j) (hg : ∀ j, Measurable (g j)) :
    expectedPayoff Γ i g =
      ∫ z_i, condPay Γ i uBar z_i (fun j ↦ stratDist Γ j (g j) (hg j)) (g i z_i)
        ∂(Γ.μ.map fun ω : ∀ k, Γ.Z k × Γ.X k ↦ (ω i).1) := by
  classical
  let ν_i : Measure (Γ.Z i) := Γ.μ.map fun ω : ∀ k, Γ.Z k × Γ.X k ↦ (ω i).1
  let lam : ∀ j, ProbabilityMeasure (Γ.A j) := fun j ↦ stratDist Γ j (g j) (hg j)
  have : ∀ j, SecondCountableTopology (Γ.A j) := fun j ↦
    secondCountable_of_countable_metric (Γ.A j)
  have : BorelSpace (∀ j, Γ.A j) := Pi.borelSpace
  have : MeasurableSingletonClass (∀ j, Γ.A j) := inferInstance
  let τ : ∀ j : I, (∀ k, Γ.Z k × Γ.X k) → Γ.Z j := fun j ω ↦ (ω j).1
  have hτ : ∀ j, Measurable (τ j) := fun j ↦ measurable_fst.comp (measurable_pi_apply j)
  let E : (∀ j, Γ.A j) → Set (∀ k, Γ.Z k × Γ.X k) := fun a ↦ {ω | ∀ j, g j (τ j ω) = a j}
  have hE_meas : ∀ a, MeasurableSet (E a) := fun a ↦ by
    rw [show E a = ⋂ j : I, (fun ω ↦ g j (τ j ω)) ⁻¹' {a j} from by ext ω; simp [E]]
    exact MeasurableSet.iInter fun j ↦ ((hg j).comp (hτ j)) (measurableSet_singleton (a j))
  have hE_disj : Pairwise fun a b ↦ Disjoint (E a) (E b) := fun a b hab ↦
    Set.disjoint_left.mpr fun ω hwa hwb ↦ hab (funext fun j ↦ (hwa j).symm.trans (hwb j))
  have hE_cover : (⋃ a : ∀ j, Γ.A j, E a) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨fun j ↦ g j (τ j ω), fun _ ↦ rfl⟩
  let F : (∀ k, Γ.Z k × Γ.X k) → ℝ := fun ω ↦ Γ.u i (fun j ↦ g j (τ j ω)) (ω i).2
  have hF_meas : Measurable F := fun S hS ↦ by
    have heq : F ⁻¹' S = ⋃ a : ∀ j, Γ.A j,
        E a ∩ (fun ω : ∀ k, Γ.Z k × Γ.X k ↦ Γ.u i a (ω i).2) ⁻¹' S := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, F, E]
      exact ⟨fun hω ↦ ⟨fun j ↦ g j (τ j ω), fun _ ↦ rfl, hω⟩,
        fun ⟨a, ha, hω⟩ ↦ by simpa [show (fun j ↦ g j (τ j ω)) = a from funext ha] using hω⟩
    rw [heq]
    exact MeasurableSet.iUnion fun a ↦ (hE_meas a).inter
      (((hc_meas i a).comp (measurable_snd.comp (measurable_pi_apply i))) hS)
  obtain ⟨h₀, hh₀_int, hh₀_ae⟩ := hd_ui i
  have hF_int : Integrable F Γ.μ := hh₀_int.mono' hF_meas.aestronglyMeasurable
    (hh₀_ae.mono fun ω hω ↦ hω (fun j ↦ g j (τ j ω)))
  have h_part : expectedPayoff Γ i g = ∑' a : ∀ j, Γ.A j, ∫ ω in E a, Γ.u i a (ω i).2 ∂Γ.μ := by
    rw [expectedPayoff_def]
    change ∫ ω, F ω ∂Γ.μ = _
    rw [← setIntegral_univ, ← hE_cover, integral_iUnion hE_meas hE_disj hF_int.integrableOn]
    exact tsum_congr fun a ↦ setIntegral_congr_fun (hE_meas a) fun ω hω ↦ by
      simp [F, show (fun j ↦ g j (τ j ω)) = a from funext hω]
  let cProd : (∀ j, Γ.A j) → ℝ := fun a ↦
    ∏ j ∈ Finset.univ.erase i, (lam j : Measure (Γ.A j)).real {a j}
  let fTerm : (∀ j, Γ.A j) → Γ.Z i → ℝ := fun a z_i ↦
    ((ProbabilityMeasure.pi (Function.update lam i (diracProb (Γ.A i) (g i z_i))) :
      ProbabilityMeasure (∀ j, Γ.A j)) : Measure (∀ j, Γ.A j)).real {a} * uBar a z_i
  have hreal_meas : ∀ a z_i,
      ((ProbabilityMeasure.pi (Function.update lam i (diracProb (Γ.A i) (g i z_i))) :
        ProbabilityMeasure (∀ j, Γ.A j)) : Measure (∀ j, Γ.A j)).real {a} =
        if g i z_i = a i then cProd a else 0 := fun a z_i ↦ by
    have hsing : ({a} : Set (∀ j, Γ.A j)) = Set.univ.pi fun j ↦ {a j} := by ext x; simp [funext_iff]
    rw [measureReal_def, hsing, ProbabilityMeasure.toMeasure_pi, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ENNReal.toReal_mul,
      ENNReal.toReal_prod, show (Function.update lam i (diracProb (Γ.A i) (g i z_i)) i :
        Measure (Γ.A i)) = Measure.dirac (g i z_i) by rw [Function.update_self]; rfl,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hprod_eq : (∏ j ∈ Finset.univ.erase i, ((Function.update lam i
        (diracProb (Γ.A i) (g i z_i)) j : Measure (Γ.A j)) {a j}).toReal) = cProd a :=
      Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj, measureReal_def]
    rw [hprod_eq]; by_cases hgi : g i z_i = a i <;> simp [hgi]
  have hfTerm_eq : ∀ a z_i, fTerm a z_i =
      (g i ⁻¹' {a i}).indicator (fun z_i ↦ cProd a * uBar a z_i) z_i := fun a z_i ↦ by
    simp only [fTerm, hreal_meas a z_i]; by_cases hgi : g i z_i = a i <;> simp [hgi]
  have hfTerm_meas : ∀ a, Measurable (fTerm a) := fun a ↦ by
    rw [show fTerm a = (g i ⁻¹' {a i}).indicator (fun z_i ↦ cProd a * uBar a z_i) from
      funext (hfTerm_eq a)]
    exact (measurable_const.mul (hu_meas a)).indicator ((hg i) (measurableSet_singleton (a i)))
  let gBound : (∀ j, Γ.A j) → Γ.Z i → ℝ≥0∞ := fun a z_i ↦
    (g i ⁻¹' {a i}).indicator (fun z_i ↦ ENNReal.ofReal (cProd a) * ENNReal.ofReal (HBar z_i)) z_i
  have hgBound_meas : ∀ a, Measurable (gBound a) := fun a ↦
    (measurable_const.mul (ENNReal.measurable_ofReal.comp hH_meas)).indicator
      ((hg i) (measurableSet_singleton (a i)))
  have hcProd_nn : ∀ a, 0 ≤ cProd a := fun a ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hle : ∀ a z_i, ‖fTerm a z_i‖ₑ ≤ gBound a z_i := fun a z_i ↦ by
    rw [hfTerm_eq a z_i, Real.eNorm_eq_ofReal_abs]
    by_cases hgi : g i z_i = a i
    · have hz : z_i ∈ g i ⁻¹' {a i} := hgi
      simp only [gBound, Set.indicator_of_mem hz, abs_mul, abs_of_nonneg (hcProd_nn a),
        ENNReal.ofReal_mul (hcProd_nn a)]
      gcongr; exact hu_bound a z_i
    · simp [gBound, hgi]
  have hgBound_tsum : ∀ z_i, ∑' a : ∀ j, Γ.A j, gBound a z_i = ENNReal.ofReal (HBar z_i) := by
    intro z_i
    let μz : Measure (∀ j, Γ.A j) := (ProbabilityMeasure.pi
      (Function.update lam i (diracProb (Γ.A i) (g i z_i))) : ProbabilityMeasure (∀ j, Γ.A j))
    have hterm_eq : ∀ a, gBound a z_i = μz {a} * ENNReal.ofReal (HBar z_i) := fun a ↦ by
      rw [show μz {a} = ENNReal.ofReal (μz.real {a}) from by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μz _)]]
      simp only [μz, hreal_meas a z_i]; by_cases hgi : g i z_i = a i <;> simp [gBound, hgi]
    rw [tsum_congr hterm_eq, ENNReal.tsum_mul_right, show (∑' a : ∀ j, Γ.A j, μz {a}) = 1 from by
      rw [← measure_iUnion (fun a b hab ↦ Set.disjoint_singleton.mpr hab)
        fun a ↦ measurableSet_singleton a,
        show (⋃ a : ∀ j, Γ.A j, ({a} : Set (∀ j, Γ.A j))) = Set.univ from by ext x; simp,
        measure_univ], one_mul]
  have hfTerm_sum : ∑' a : ∀ j, Γ.A j, ∫⁻ z_i, ‖fTerm a z_i‖ₑ ∂ν_i ≠ ∞ := by
    refine ne_top_of_le_ne_top (lt_of_le_of_lt ?_ hH_int.2).ne
      (tsum_le_tsum fun a ↦ lintegral_mono fun z_i ↦ hle a z_i)
    rw [← lintegral_tsum fun a ↦ (hgBound_meas a).aemeasurable]
    refine lintegral_mono fun z_i ↦ ?_
    rw [hgBound_tsum z_i, Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hint_tsum := integral_tsum (fun a ↦ (hfTerm_meas a).aestronglyMeasurable) hfTerm_sum
  have hcond_eq : (fun z_i ↦ condPay Γ i uBar z_i lam (g i z_i)) =
      fun z_i ↦ ∑' a : ∀ j, Γ.A j, fTerm a z_i := funext fun z_i ↦
    (condPay_hasSum Γ i uBar z_i ⟨HBar z_i, fun a ↦ hu_bound a z_i⟩
      (hu_cont z_i) lam (g i z_i)).tsum_eq.symm
  rw [h_part, show (fun z_i ↦ condPay Γ i uBar z_i lam (g i z_i)) = _ from hcond_eq, hint_tsum]
  refine tsum_congr fun a ↦ ?_
  rw [expectedPayoff_term_eq Γ hb hc_meas i uBar hu_setInt g hg a]
  congr 1; exact funext fun z_i ↦ (hfTerm_eq a z_i).symm

/-- **Theorem 2 (Yu and Zhang [19], Section 3)**: Every finite game with private information
$\Gamma$ satisfying:
- nonempty compact closed-set measurable feasible action correspondences $D_i$;
- atomless marginal signal distributions $\nu_i = \mu \circ \tau_i^{-1}$;
- independence across players of $(\tau_i, \chi_i)$ and $(\tau_j)_{j \ne i}$;
- continuity in actions, measurability in private types, and uniform integrability of utilities;
admits a pure-strategy Nash equilibrium $g^* \in \prod_{i \in I} \mathrm{Meas}(Z_i, D_i)$. -/
theorem yuZhang_nash_equilibrium_exists {I : Type*} [Fintype I] [DecidableEq I]
    (Γ : FiniteGameWithPrivateInfo I) [IsProbabilityMeasure Γ.μ]
    (hD_ne : ∀ i (z_i : Γ.Z i), (Γ.D i z_i).Nonempty)
    (hD_cpt : ∀ i (z_i : Γ.Z i), IsCompact (Γ.D i z_i))
    (hD_meas : ∀ i, IsClosedMeasurable (Γ.D i))
    (ha : ∀ i, IsAtomless (Γ.μ.map fun ω : ∀ j, Γ.Z j × Γ.X j ↦ (ω i).1))
    (hb : ∀ i, ProbabilityTheory.iIndep
      (fun j : I ↦ if j = i then
        MeasurableSpace.comap (fun ω : ∀ k, Γ.Z k × Γ.X k ↦ ω i) inferInstance
      else
        MeasurableSpace.comap (fun ω : ∀ k, Γ.Z k × Γ.X k ↦ (ω j).1) inferInstance) Γ.μ)
    (hc_cont : ∀ i (x_i : Γ.X i), Continuous (fun a : ∀ j, Γ.A j ↦ Γ.u i a x_i))
    (hc_meas : ∀ i (a : ∀ j, Γ.A j), Measurable (Γ.u i a))
    (hd_ui : ∀ i, ∃ h : (∀ j, Γ.Z j × Γ.X j) → ℝ, Integrable h Γ.μ ∧
      ∀ᵐ ω ∂Γ.μ, ∀ a : ∀ j, Γ.A j, |Γ.u i a (ω i).2| ≤ h ω) :
    ∃ g : ∀ i, Γ.Z i → Γ.A i, IsPureNashEquilibrium Γ g := by
  let ν : ∀ i : I, Measure (Γ.Z i) := fun i ↦ Γ.μ.map fun ω : ∀ j, Γ.Z j × Γ.X j ↦ (ω i).1
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.comp (measurable_pi_apply i)).aemeasurable).mpr inferInstance
  have : ∀ i, IsAtomless (ν i) := ha
  choose uBar HBar hu_meas hH_meas hH_int _ hu_bound hu_cont hu_setInt using
    fun i : I ↦ exists_condExpUtility Γ hc_cont hc_meas hd_ui i
  let P := ∀ j : I, ProbabilityMeasure (Γ.A j)
  have : ∀ j, SecondCountableTopology (Γ.A j) := fun j ↦ secondCountable_of_countable_metric _
  have : ∀ j, TopologicalSpace.SeparableSpace (Γ.A j) := fun _ ↦
    ⟨⟨Set.univ, Set.countable_univ, dense_univ⟩⟩
  have : ∀ j, TopologicalSpace.MetrizableSpace (ProbabilityMeasure (Γ.A j)) := fun j ↦
    MeasureTheory.instMetrizableSpaceProbabilityMeasure (Γ.A j)
  have : TopologicalSpace.MetrizableSpace P := TopologicalSpace.metrizableSpace_pi
  let _ : MetricSpace P := TopologicalSpace.metrizableSpaceMetric P
  let BR : ∀ i : I, Γ.Z i → P → Set (Γ.A i) := fun i z_i lam ↦
    argmaxCorrespondence (fun _ : P ↦ Γ.D i z_i)
      (fun lam' a_i ↦ condPay Γ i (uBar i) z_i lam' a_i) lam
  have hD_cont : ∀ i z_i, IsContinuousCorrespondence (fun _ : P ↦ Γ.D i z_i) := fun i z_i ↦
    ⟨fun _ ↦ hD_ne i z_i, fun _ ↦ hD_cpt i z_i,
      UpperHemicontinuous.of_forall_isOpen fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h,
      lowerHemicontinuous_iff.mpr fun _ ↦
        lowerHemicontinuousAt_iff.mpr fun _ _ h ↦ Eventually.of_forall fun _ ↦ h⟩
  have hpay_cont : ∀ i z_i,
      Continuous (Function.uncurry fun lam' a_i ↦ condPay Γ i (uBar i) z_i lam' a_i) :=
    fun i z_i ↦ continuous_condPay Γ i (uBar i) z_i
      ⟨HBar i z_i, fun a ↦ hu_bound i a z_i⟩ (hu_cont i z_i)
  have hBR_ne : ∀ i z_i lam, (BR i z_i lam).Nonempty := fun i z_i lam ↦
    argmaxCorrespondence_nonempty (hD_cont i z_i) (hpay_cont i z_i).continuousOn lam
  have hBR_cpt : ∀ i z_i lam, IsCompact (BR i z_i lam) := fun i z_i lam ↦
    isCompact_argmaxCorrespondence (hD_cont i z_i) (hpay_cont i z_i).continuousOn lam
  have hBR_sub : ∀ i z_i lam, BR i z_i lam ⊆ Γ.D i z_i := fun _ _ _ ↦ argmaxCorrespondence_subset
  have hBR_uhc : ∀ i z_i, UpperHemicontinuous (BR i z_i) := fun i z_i ↦
    upperHemicontinuous_argmaxCorrespondence (hD_cont i z_i) (hpay_cont i z_i)
  have hBR_meas : ∀ i lam, IsClosedMeasurable (fun z_i ↦ BR i z_i lam) := fun i lam ↦ by
    refine isClosedMeasurable_of_forall_mem_countable fun a_i ↦ ?_
    have heq : {z_i : Γ.Z i | a_i ∈ BR i z_i lam} = lowerInverse (Γ.D i) {a_i} ∩ ⋂ b_i : Γ.A i,
        (lowerInverse (Γ.D i) {b_i})ᶜ ∪
          {z_i : Γ.Z i | condPay Γ i (uBar i) z_i lam b_i ≤ condPay Γ i (uBar i) z_i lam a_i} := by
      ext z_i
      simp only [BR, mem_argmaxCorrespondence_iff, isMaxOn_iff, Set.mem_ofPred_eq,
        Set.mem_inter_iff, mem_lowerInverse_iff, Set.inter_singleton_nonempty, Set.mem_iInter,
        Set.mem_union, Set.mem_compl_iff]
      refine ⟨fun ⟨haD, hmax⟩ ↦ ⟨haD, fun b_i ↦ ?_⟩, fun ⟨haD, hle⟩ ↦ ⟨haD, fun b_i hbD ↦ ?_⟩⟩
      · by_cases hbD : b_i ∈ Γ.D i z_i <;> [exact Or.inr (hmax b_i hbD); exact Or.inl hbD]
      · exact (hle b_i).resolve_left fun hnot ↦ hnot hbD
    rw [heq]
    exact (hD_meas i {a_i} isClosed_singleton).inter (MeasurableSet.iInter fun b_i ↦
      (hD_meas i {b_i} isClosed_singleton).compl.union (measurableSet_le
        (measurable_condPay Γ i (uBar i) (HBar i) (hu_meas i) (hu_bound i) (hu_cont i) lam b_i)
        (measurable_condPay Γ i (uBar i) (HBar i) (hu_meas i) (hu_bound i) (hu_cont i) lam a_i)))
  let K_i : ∀ i : I, Set (ProbabilityMeasure (Γ.A i)) := fun i ↦ selectionDistSet (ν i) (Γ.D i)
  let K : Set P := Set.univ.pi K_i
  let Φ_i : ∀ i : I, P → Set (ProbabilityMeasure (Γ.A i)) := fun i lam ↦
    selectionDistSet (ν i) (fun z_i ↦ BR i z_i lam)
  let Φ : P → Set P := fun lam ↦ Set.univ.pi fun i ↦ Φ_i i lam
  have hK_ne : K.Nonempty :=
    let hne i := selectionDistSet_nonempty (ν i) (hD_ne i) (hD_meas i)
    ⟨fun i ↦ (hne i).some, fun i _ ↦ (hne i).some_mem⟩
  have hK_cpt : IsCompact K := isCompact_univ_pi fun i ↦
    isCompact_selectionDistSet (ν i) (hD_cpt i) (hD_meas i)
  let E := ∀ j : I, WeakDual ℝ (Γ.A j →ᵇ ℝ)
  have : ∀ j, LocallyConvexSpace ℝ (WeakDual ℝ (Γ.A j →ᵇ ℝ)) := fun j ↦
    weakDual_locallyConvexSpace (Γ.A j →ᵇ ℝ)
  let ι : P → E := fun lam j ↦ (lam j).toWeakDualBCF
  have hι_cont : ContinuousOn ι K :=
    (continuous_pi fun j ↦ continuous_toWeakDualBCF.comp (continuous_apply j)).continuousOn
  have hι_inj : Set.InjOn ι K := fun _ _ _ _ h ↦
    funext fun j ↦ injective_toWeakDualBCF (congrFun h j)
  have himg_conv : ∀ {S : ∀ i : I, Set (ProbabilityMeasure (Γ.A i))},
      (∀ i, Convex ℝ (ProbabilityMeasure.toWeakDualBCF '' S i)) →
      Convex ℝ (ι '' Set.univ.pi S) := fun {S} hS_conv ↦ by
    have heq : ι '' Set.univ.pi S =
        Set.univ.pi fun i ↦ ProbabilityMeasure.toWeakDualBCF '' S i := by
      ext f; refine ⟨?_, fun hf ↦ ?_⟩
      · rintro ⟨lam, hlam, rfl⟩ i _; exact ⟨lam i, hlam i (Set.mem_univ i), rfl⟩
      · choose lam hlam hlam_eq using fun i ↦ hf i (Set.mem_univ i)
        exact ⟨lam, fun i _ ↦ hlam i, funext hlam_eq⟩
    rw [heq]; exact fun x hx y hy a b ha hb hab i hi ↦ hS_conv i (hx i hi) (hy i hi) ha hb hab
  have hK_conv : Convex ℝ (ι '' K) := himg_conv fun i ↦
    convex_image_toWeakDualBCF_selectionDistSet (ν i) (hD_meas i)
  have hΦ_uhc_i : ∀ i : I, UpperHemicontinuousOn (Φ_i i) K := fun i ↦
    upperHemicontinuousOn_selectionDistSet (ν i)
      (fun _ _ z ↦ hBR_cpt i z _) (fun lam _ ↦ hBR_meas i lam)
      (fun z ↦ (hBR_uhc i z).upperHemicontinuousOn K) (hD_cpt i)
      (fun lam _ z ↦ hBR_sub i z lam)
  have hΦ_uhc : UpperHemicontinuousOn Φ K := upperHemicontinuousOn_univ_pi hΦ_uhc_i
    fun i lam _ ↦ isCompact_selectionDistSet (ν i) (fun z ↦ hBR_cpt i z lam) (hBR_meas i lam)
  have hΦ_closed : ∀ lam ∈ K, IsClosed (Φ lam) := fun lam _ ↦
    isClosed_set_pi fun i _ ↦ isClosed_selectionDistSet (ν i)
      (fun z ↦ hBR_cpt i z lam) (hBR_meas i lam)
  have hΦ_ne : ∀ lam ∈ K, (Φ lam).Nonempty := fun lam _ ↦
    let hne i := selectionDistSet_nonempty (ν i) (fun z ↦ hBR_ne i z lam) (hBR_meas i lam)
    ⟨fun i ↦ (hne i).some, fun i _ ↦ (hne i).some_mem⟩
  have hΦ_sub : ∀ lam ∈ K, Φ lam ⊆ K := fun lam _ ↦
    Set.pi_mono fun i _ ↦ selectionDistSet_mono (fun z ↦ hBR_sub i z lam)
  have hΦ_conv : ∀ lam ∈ K, Convex ℝ (ι '' Φ lam) := fun lam _ ↦
    himg_conv fun i ↦ convex_image_toWeakDualBCF_selectionDistSet (ν i) (hBR_meas i lam)
  obtain ⟨lamStar, hlamStar⟩ :=
    exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn_of_continuousOn_injOn
      hK_ne hK_cpt hι_cont hι_inj hK_conv hΦ_uhc hΦ_closed hΦ_ne hΦ_sub hΦ_conv
  choose gStar hgStar_sel hgStar_map using fun i : I ↦
    (mem_selectionDistSet_iff_exists_everywhereMeasurableSelection
      (fun z ↦ hBR_ne i z lamStar) (hBR_meas i lamStar) (lamStar i)).mp
      (hlamStar.mem_apply i (Set.mem_univ i))
  refine ⟨gStar, fun i ↦ ⟨(hgStar_sel i).1, fun z_i ↦ hBR_sub i z_i lamStar ((hgStar_sel i).2 z_i)⟩,
    fun i g_i hg_i ↦ ?_⟩
  let g' := Function.update gStar i g_i
  have hg'_meas : ∀ j, Measurable (g' j) := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [g'] using hg_i.1
    · simpa [g', hj] using (hgStar_sel j).1
  have hpay_gStar := expectedPayoff_eq_integral_condPay Γ hb hc_meas hd_ui i (uBar i) (HBar i)
    (hu_meas i) (hH_meas i) (hH_int i) (hu_bound i) (hu_cont i) (hu_setInt i)
    gStar (fun j ↦ (hgStar_sel j).1)
  have hpay_g' := expectedPayoff_eq_integral_condPay Γ hb hc_meas hd_ui i (uBar i) (HBar i)
    (hu_meas i) (hH_meas i) (hH_int i) (hu_bound i) (hu_cont i) (hu_setInt i) g' hg'_meas
  let lamStar_g : P := fun j ↦ stratDist Γ j (gStar j) (hgStar_sel j).1
  let lam'_g : P := fun j ↦ stratDist Γ j (g' j) (hg'_meas j)
  have hlamStar_eq : lamStar_g = lamStar := funext fun j ↦ Subtype.ext (hgStar_map j).symm
  have hupd_eq : ∀ a_i : Γ.A i, Function.update lam'_g i (diracProb (Γ.A i) a_i) =
      Function.update lamStar i (diracProb (Γ.A i) a_i) := fun a_i ↦ funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp
    · simp only [Function.update_of_ne hj, ← hlamStar_eq]
      exact Subtype.ext (by simp [lam'_g, lamStar_g, coe_stratDist, g', hj])
  have hcond_eq : ∀ z_i : Γ.Z i, condPay Γ i (uBar i) z_i lam'_g (g' i z_i) =
      condPay Γ i (uBar i) z_i lamStar (g_i z_i) := fun z_i ↦ by
    simp only [condPay, hupd_eq, g', Function.update_self]
  have hcondStar_eq : ∀ z_i : Γ.Z i, condPay Γ i (uBar i) z_i lamStar_g (gStar i z_i) =
      condPay Γ i (uBar i) z_i lamStar (gStar i z_i) := fun z_i ↦ by simp [hlamStar_eq]
  have hint_bound : ∀ (f : Γ.Z i → Γ.A i), Measurable f →
      Integrable (fun z_i ↦ condPay Γ i (uBar i) z_i lamStar (f z_i)) (ν i) := fun f hf ↦ by
    refine (hH_int i).mono' (measurable_condPay_comp Γ i (uBar i) (HBar i) (hu_meas i)
      (hu_bound i) (hu_cont i) lamStar hf).aestronglyMeasurable (Eventually.of_forall fun z_i ↦ ?_)
    have hbound : ‖condPay Γ i (uBar i) z_i lamStar (f z_i)‖ ≤ HBar i z_i *
        ((ProbabilityMeasure.pi (Function.update lamStar i (diracProb (Γ.A i) (f z_i))) :
          ProbabilityMeasure (∀ j, Γ.A j)) : Measure (∀ j, Γ.A j)).real Set.univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun a ↦ by
        simpa [Real.norm_eq_abs] using hu_bound i a z_i)
    simpa [Real.norm_eq_abs] using hbound
  rw [hpay_g', hpay_gStar]
  change (∫ z_i, condPay Γ i (uBar i) z_i lam'_g (g' i z_i) ∂(ν i)) ≤
    ∫ z_i, condPay Γ i (uBar i) z_i lamStar_g (gStar i z_i) ∂(ν i)
  simp_rw [hcond_eq, hcondStar_eq]
  refine integral_mono (hint_bound g_i hg_i.1) (hint_bound (gStar i) (hgStar_sel i).1)
    fun z_i ↦ ((mem_argmaxCorrespondence_iff.mp ((hgStar_sel i).2 z_i)).2) (hg_i.2 z_i)

end PayoffIdentityAndNash

end Papers.arxiv_1304_0375
