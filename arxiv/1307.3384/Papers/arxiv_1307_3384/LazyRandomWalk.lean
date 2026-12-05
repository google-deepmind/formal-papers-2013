module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutaka Shikano, "From Discrete Time Quantum
   Walk to Continuous Time Quantum Walk in Limit Distribution", arXiv:1307.3384 (v1),
   https://arxiv.org/abs/1307.3384v1, DOI: https://doi.org/10.1166/jctn.2013.3097. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_1307_3384.AppendixStochastic
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Final-Time Dependent Lazy Random Walk, CTRW Limit, and Crossover Regimes

Formalization of Section 5.2 (`shikano3.tex:541-635`) of Yutaka Shikano (`arXiv:1307.3384v1`)
under standard Lean axioms: lazy random walk `lazyRWProb` (Equation (38)) and i.i.d. ternary
realization (`exists_lazyRW_space`), CTRW kernel `ctrwProb` (`e^{-t} I_{|x|}(t)`), ODE
(Equation (43), `hasDerivAt_ctrwProb`, `ctrwProb_ode`), continuum limit (Equation (41)), lazy
CLT (Equation (44)) without `r(n) → 0` (`lazyRW_central_limit`), and `r(n) ~ r₀ / n^α`
crossovers (Equations (45)–(46), `α > 1` localization). Minor source typos: lines 566, 581 write
`x ∈ ℕ` for `x ∈ ℤ`; line 609 writes `\tilde{t} r(\tilde{t}) → 0`; Equation (48) (line 627) writes
`y^{1-z} e^{-t}`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1307_3384

/-! ### Lazy Random Walk Transition Kernel and I.I.D. Ternary Realization -/

/-- Transition probability `p_m(x)` of the lazy random walk. -/
def lazyRWProb (r : ℝ) : ℕ → ℤ → ℝ
  | 0, x => if x = 0 then 1 else 0
  | m + 1, x => (1 - r) * lazyRWProb r m x +
      (r / 2) * (lazyRWProb r m (x - 1) + lazyRWProb r m (x + 1))

/-- Base value `p_0(x) = δ_{x, 0}` of `lazyRWProb`. -/
@[simp] theorem lazyRWProb_zero (r : ℝ) (x : ℤ) :
    lazyRWProb r 0 x = if x = 0 then 1 else 0 := by rfl
/-- One-step recurrence for `lazyRWProb`. -/
@[simp] theorem lazyRWProb_succ (r : ℝ) (m : ℕ) (x : ℤ) :
    lazyRWProb r (m + 1) x = (1 - r) * lazyRWProb r m x +
      (r / 2) * (lazyRWProb r m (x - 1) + lazyRWProb r m (x + 1)) := by rfl

/-- Nonnegativity of `lazyRWProb r m x` whenever `0 ≤ r ≤ 1`. -/
theorem lazyRWProb_nonneg {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    ∀ (m : ℕ) (x : ℤ), 0 ≤ lazyRWProb r m x
  | 0, x => by simp only [lazyRWProb_zero]; split_ifs <;> positivity
  | m + 1, x => add_nonneg (mul_nonneg (sub_nonneg.mpr hr₁) (lazyRWProb_nonneg hr₀ hr₁ m x))
      (mul_nonneg (by positivity) (add_nonneg (lazyRWProb_nonneg hr₀ hr₁ m (x - 1))
        (lazyRWProb_nonneg hr₀ hr₁ m (x + 1))))

/-- Finite propagation speed: `lazyRWProb r m x = 0` whenever `|x| > m`. -/
theorem lazyRWProb_eq_zero_of_abs_gt (r : ℝ) :
    ∀ {m : ℕ} {x : ℤ}, (m : ℤ) < |x| → lazyRWProb r m x = 0
  | 0, x, hx => by simp [show x ≠ 0 from fun h => by subst h; simp at hx]
  | m + 1, x, hx => by
      have hsub (y : ℤ) (hy : |x - y| ≤ 1) : (m : ℤ) < |y| := by
        have := abs_sub_abs_le_abs_sub x y; omega
      rw [lazyRWProb_succ, lazyRWProb_eq_zero_of_abs_gt r (hsub x (by simp)),
        lazyRWProb_eq_zero_of_abs_gt r (hsub _ (by rw [sub_sub_cancel]; norm_num)),
        lazyRWProb_eq_zero_of_abs_gt r (hsub _ (by rw [sub_add_cancel_left, abs_neg]; norm_num))]
      ring

/-- Probability normalization `∑_{x ∈ ℤ} p_m(x) = 1`. -/
theorem hasSum_lazyRWProb_eq_one (r : ℝ) : ∀ m : ℕ, HasSum (lazyRWProb r m) 1
  | 0 => (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).congr_fun fun x => (lazyRWProb_zero r x).symm
  | m + 1 => by
      have ih := hasSum_lazyRWProb_eq_one r m
      have hcomb := (ih.mul_left (1 - r)).add ((((Equiv.subRight (1 : ℤ)).hasSum_iff.mpr ih).add
        ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr ih)).mul_left (r / 2))
      rw [show (1 - r) * 1 + (r / 2) * (1 + 1) = (1 : ℝ) by ring] at hcomb
      exact hcomb.congr_fun fun x => (lazyRWProb_succ r m x).symm

/-- Finite-support sum identity `∑_{x ∈ [-m, m]} p_m(x) = 1`. -/
theorem sum_Icc_lazyRWProb_eq_one (r : ℝ) (m : ℕ) :
    ∑ x ∈ Finset.Icc (-(m : ℤ)) m, lazyRWProb r m x = 1 := by
  rw [← (hasSum_lazyRWProb_eq_one r m).tsum_eq]; symm
  exact tsum_eq_sum fun x hx => lazyRWProb_eq_zero_of_abs_gt r <| lt_abs.mpr <| by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hx; rcases hx with h | h <;> omega

/-- One-step ternary increment law on `ℤ`. -/
def lazyStepMeasureZ (r : ℝ) : Measure ℤ :=
  (ENNReal.ofReal (1 - r)) • Measure.dirac 0 + (ENNReal.ofReal (r / 2)) • Measure.dirac 1 +
    (ENNReal.ofReal (r / 2)) • Measure.dirac (-1)
/-- Unfolding formula for `lazyStepMeasureZ`. -/
theorem lazyStepMeasureZ_def (r : ℝ) : lazyStepMeasureZ r =
    (ENNReal.ofReal (1 - r)) • Measure.dirac 0 + (ENNReal.ofReal (r / 2)) • Measure.dirac 1 +
    (ENNReal.ofReal (r / 2)) • Measure.dirac (-1) := by rfl
/-- `lazyStepMeasureZ r` is a probability measure for `0 ≤ r ≤ 1`. -/
theorem isProbabilityMeasure_lazyStepMeasureZ {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    IsProbabilityMeasure (lazyStepMeasureZ r) := ⟨by
  simp only [lazyStepMeasureZ_def, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hr₁) (by positivity),
    ← ENNReal.ofReal_add (by linarith) (by positivity),
    show 1 - r + r / 2 + r / 2 = (1 : ℝ) by ring, ENNReal.ofReal_one]⟩

/-- One-step ternary increment law on `ℝ`. -/
def lazyStepMeasure (r : ℝ) : Measure ℝ := (lazyStepMeasureZ r).map Int.cast
/-- Unfolding formula for `lazyStepMeasure`. -/
theorem lazyStepMeasure_def (r : ℝ) :
    lazyStepMeasure r = (lazyStepMeasureZ r).map Int.cast := by rfl
/-- `lazyStepMeasure r` is a probability measure for `0 ≤ r ≤ 1`. -/
theorem isProbabilityMeasure_lazyStepMeasure {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    IsProbabilityMeasure (lazyStepMeasure r) :=
  have := isProbabilityMeasure_lazyStepMeasureZ hr₀ hr₁
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Predicate that a `ℤ`-valued process `Z` obeys the lazy RW recurrence with parameter `r`. -/
def IsLazyRWLaw {Ω : Type*} [MeasurableSpace Ω] (r : ℝ) (Z : ℕ → Ω → ℤ) (P : Measure Ω) : Prop :=
  (∀ m x, (P.map (Z (m + 1))).real {x} = (1 - r) * (P.map (Z m)).real {x} +
    (r / 2) * ((P.map (Z m)).real {x - 1} + (P.map (Z m)).real {x + 1})) ∧
  (∀ x, (P.map (Z 0)).real {x} = if x = 0 then 1 else 0)
/-- Unfolding formula for `IsLazyRWLaw`. -/
theorem isLazyRWLaw_def {Ω : Type*} [MeasurableSpace Ω] (r : ℝ) (Z : ℕ → Ω → ℤ) (P : Measure Ω) :
    IsLazyRWLaw r Z P = ((∀ m x, (P.map (Z (m + 1))).real {x} = (1 - r) * (P.map (Z m)).real {x} +
      (r / 2) * ((P.map (Z m)).real {x - 1} + (P.map (Z m)).real {x + 1})) ∧
      (∀ x, (P.map (Z 0)).real {x} = if x = 0 then 1 else 0)) := by rfl

/-- Uniqueness of single-site probabilities for any process satisfying `IsLazyRWLaw`. -/
theorem IsLazyRWLaw.map_singleton_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℝ}
    {Z : ℕ → Ω → ℤ} (h : IsLazyRWLaw r Z P) :
    ∀ (m : ℕ) (x : ℤ), (P.map (Z m)).real {x} = lazyRWProb r m x
  | 0, x => by rw [h.2 x, lazyRWProb_zero]
  | m + 1, x => by rw [h.1 m x, lazyRWProb_succ, h.map_singleton_eq m x,
      h.map_singleton_eq m (x - 1), h.map_singleton_eq m (x + 1)]

private lemma lazySumZ_map_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (W : ℕ → Ω → ℤ) (x : ℤ) :
    (P.map (rwSumZ W 0)).real {x} = if x = 0 then 1 else 0 := by
  rw [show rwSumZ W 0 = fun _ => (0 : ℤ) from funext (rwSumZ_zero W), Measure.map_const,
    measure_univ, one_smul, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton x)]
  by_cases hx : x = 0 <;> simp [hx, Set.mem_singleton_iff, eq_comm]

private lemma lazySumZ_map_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) {W : ℕ → Ω → ℤ}
    (hindep : iIndepFun W P) (hW : ∀ k, HasLaw (W k) (lazyStepMeasureZ r) P) (m : ℕ) (x : ℤ) :
    (P.map (rwSumZ W (m + 1))).real {x} = (1 - r) * (P.map (rwSumZ W m)).real {x} +
      (r / 2) * ((P.map (rwSumZ W m)).real {x - 1} + (P.map (rwSumZ W m)).real {x + 1}) := by
  have := isProbabilityMeasure_lazyStepMeasureZ hr₀ hr₁
  let S : Ω → ℤ := rwSumZ W m
  have hS : AEMeasurable S P := (Finset.aemeasurable_fun_sum (Finset.range m) fun k _ =>
    (hW k).aemeasurable).congr (.of_forall fun ω => (rwSumZ_apply W m ω).symm)
  have hSW : IndepFun S (W m) P := (show S = ∑ k ∈ Finset.range m, W k from
    funext fun ω => by simp [S, rwSumZ_apply]) ▸
      hindep.indepFun_sum_range_succ₀ (fun k => (hW k).aemeasurable) m
  have := (Measure.isProbabilityMeasure_map_iff hS).mpr inferInstance
  have hp (c : ℤ) : (fun y : ℤ => c + y) ⁻¹' {x} = {x - c} := by ext y; simp; omega
  have h_eval : P.map (rwSumZ W (m + 1)) {x} = ENNReal.ofReal (1 - r) * (P.map S) {x} +
      ENNReal.ofReal (r / 2) * (P.map S) {x - 1} + ENNReal.ofReal (r / 2) * (P.map S) {x + 1} := by
    rw [show rwSumZ W (m + 1) = fun ω => S ω + W m ω from funext (rwSumZ_succ W m),
      (hSW.hasLaw_fun_add (hasLaw_map hS) (hW m)).map_eq, Measure.conv_comm, lazyStepMeasureZ_def]
    simp only [Measure.add_conv, Measure.conv_smul_left, Measure.dirac_conv, add_apply, smul_apply,
      smul_eq_mul, Measure.map_apply (measurable_const_add _) (measurableSet_singleton x),
      hp 0, hp 1, hp (-1), sub_zero, sub_neg_eq_add]
  have hnt (a : ℝ) (y : ℤ) : ENNReal.ofReal a * (P.map S) {y} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  simp only [measureReal_def, h_eval, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hnt _ _, hnt _ _⟩)
    (hnt _ _), ENNReal.toReal_add (hnt _ _) (hnt _ _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hr₁), ENNReal.toReal_ofReal (by positivity : 0 ≤ r / 2)]
  ring

/-- Partial sums of i.i.d. ternary increments satisfy `IsLazyRWLaw`. -/
theorem isLazyRWLaw_rwSumZ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) {W : ℕ → Ω → ℤ}
    (hindep : iIndepFun W P) (hW : ∀ k, HasLaw (W k) (lazyStepMeasureZ r) P) :
    IsLazyRWLaw r (rwSumZ W) P := ⟨lazySumZ_map_succ hr₀ hr₁ hindep hW, lazySumZ_map_zero W⟩
/-- Exact singleton mass of i.i.d. ternary partial sums equals `lazyRWProb r m x`. -/
theorem rwSumZ_map_lazyRWProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) {W : ℕ → Ω → ℤ}
    (hindep : iIndepFun W P) (hW : ∀ k, HasLaw (W k) (lazyStepMeasureZ r) P) (m : ℕ) (x : ℤ) :
    (P.map (rwSumZ W m)).real {x} = lazyRWProb r m x :=
  (isLazyRWLaw_rwSumZ hr₀ hr₁ hindep hW).map_singleton_eq m x

/-- Non-vacuity witness for `IsLazyRWLaw` realized by i.i.d. ternary increments on `ℕ → ℤ`. -/
theorem exists_lazyRW_space {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W : ℕ → Ω → ℤ) (Z : ℕ → Ω → ℤ),
      iIndepFun W P ∧ (∀ k, HasLaw (W k) (lazyStepMeasureZ r) P) ∧ IsLazyRWLaw r Z P ∧
      (∀ m x, (P.map (Z m)).real {x} = lazyRWProb r m x) ∧
      ∀ m ω, (Z m ω : ℝ) = rwSum (fun k ω => (W k ω : ℝ)) m ω := by
  let P : Measure (ℕ → ℤ) := Measure.infinitePi (fun _ => lazyStepMeasureZ r)
  have := isProbabilityMeasure_lazyStepMeasureZ hr₀ hr₁
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => lazyStepMeasureZ r)
    (X := fun _ (z : ℤ) => z) (fun _ => measurable_id)
  have hW : ∀ k, HasLaw (fun ω : ℕ → ℤ => ω k) (lazyStepMeasureZ r) P :=
    fun k => ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  exact ⟨ℕ → ℤ, inferInstance, P, inferInstance, fun k ω => ω k, rwSumZ _, hind, hW,
    isLazyRWLaw_rwSumZ hr₀ hr₁ hind hW, rwSumZ_map_lazyRWProb hr₀ hr₁ hind hW,
    fun m ω => by simp [rwSumZ_apply, rwSum_apply]⟩

/-! ### Lazy RW Probability Measure, Characteristic Function, and Fourier Integral -/

private lemma hasSum_ofReal_of_nonneg {q : ℤ → ℝ} (hq : ∀ x, 0 ≤ q x) (hsum : HasSum q 1) :
    HasSum (fun x : ℤ => ENNReal.ofReal (q x)) 1 := by
  have hnn : HasSum (fun x : ℤ => (q x).toNNReal) 1 := by
    rw [← NNReal.hasSum_coe]; simpa only [Real.coe_toNNReal _ (hq _), NNReal.coe_one] using hsum
  simpa only [ENNReal.ofReal, ENNReal.coe_one] using ENNReal.hasSum_coe.mpr hnn

private lemma pmf_map_intCast_singleton_real (μ : PMF ℤ) (q : ℤ → ℝ) (hq : ∀ y, 0 ≤ q y)
    (hμ : ∀ y, μ y = ENNReal.ofReal (q y)) (x : ℤ) :
    (μ.toMeasure.map Int.cast).real {(x : ℝ)} = q x := by
  rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _),
    show (Int.cast : ℤ → ℝ) ⁻¹' {(x : ℝ)} = {x} from by ext y; simp, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton x), hμ x,
    ENNReal.toReal_ofReal (hq x)]

private lemma charFun_pmf_map_intCast (μ : PMF ℤ) (q : ℤ → ℝ) (hq : ∀ x, (μ x).toReal = q x)
    {ξ : ℝ} {L : ℂ}
    (hcf : HasSum (fun x : ℤ => (q x : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) L) :
    charFun (μ.toMeasure.map Int.cast) ξ = L := by
  rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  simp only [Complex.ofReal_intCast]
  rw [PMF.integral_eq_tsum _ _ (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]))]
  exact (hcf.congr_fun fun x => by rw [hq x, Complex.real_smul]; congr 2; ring).tsum_eq

private lemma cexp_add_cexp_neg_div_two (ξ : ℝ) :
    (Complex.exp (I * ξ) + Complex.exp (-I * ξ)) / 2 = (Real.cos ξ : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos, mul_comm (ξ : ℂ) I, show -(ξ : ℂ) * I = -I * ξ by ring]

/-- Position probability mass function of the `m`-step lazy random walk on `ℤ`. -/
def lazyRWPMF (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (m : ℕ) : PMF ℤ :=
  ⟨fun x => ENNReal.ofReal (lazyRWProb r m x),
    hasSum_ofReal_of_nonneg (lazyRWProb_nonneg hr₀ hr₁ m) (hasSum_lazyRWProb_eq_one r m)⟩
/-- Unfolding formula for `lazyRWPMF`. -/
theorem lazyRWPMF_def (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (m : ℕ) :
    (lazyRWPMF r hr₀ hr₁ m : ℤ → ℝ≥0∞) = fun x => ENNReal.ofReal (lazyRWProb r m x) := by rfl
/-- Evaluation formula for `lazyRWPMF`. -/
@[simp] theorem lazyRWPMF_apply (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (m : ℕ) (x : ℤ) :
    lazyRWPMF r hr₀ hr₁ m x = ENNReal.ofReal (lazyRWProb r m x) := by rfl

/-- Real Borel probability measure of the `m`-step lazy random walk `Z_m^{(F)}` on `ℝ`. -/
def lazyRWRealMeasure (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (m : ℕ) : Measure ℝ :=
  (lazyRWPMF r hr₀ hr₁ m).toMeasure.map Int.cast
/-- Unfolding formula for `lazyRWRealMeasure`. -/
theorem lazyRWRealMeasure_def (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (m : ℕ) :
    lazyRWRealMeasure r hr₀ hr₁ m = (lazyRWPMF r hr₀ hr₁ m).toMeasure.map Int.cast := by rfl
/-- `lazyRWRealMeasure r hr₀ hr₁ m` is a probability measure. -/
instance isProbabilityMeasure_lazyRWRealMeasure (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (m : ℕ) :
    IsProbabilityMeasure (lazyRWRealMeasure r hr₀ hr₁ m) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Exact single-site probability `(lazyRWRealMeasure r hr₀ hr₁ m).real {x} = lazyRWProb r m x`. -/
theorem lazyRWRealMeasure_singleton_int (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (m : ℕ) (x : ℤ) :
    (lazyRWRealMeasure r hr₀ hr₁ m).real {(x : ℝ)} = lazyRWProb r m x :=
  pmf_map_intCast_singleton_real _ _ (lazyRWProb_nonneg hr₀ hr₁ m) (lazyRWPMF_apply r hr₀ hr₁ m) x

/-- Partial sums of i.i.d. ternary steps have law `lazyRWRealMeasure r hr₀ hr₁ m` on `ℝ`. -/
theorem hasLaw_rwSumZ_lazyRWRealMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) {W : ℕ → Ω → ℤ}
    (hindep : iIndepFun W P) (hW : ∀ k, HasLaw (W k) (lazyStepMeasureZ r) P) (m : ℕ) :
    HasLaw (fun ω => (rwSumZ W m ω : ℝ)) (lazyRWRealMeasure r hr₀ hr₁ m) P := by
  have hmZ : AEMeasurable (rwSumZ W m) P := (Finset.aemeasurable_fun_sum (Finset.range m)
    fun k _ => (hW k).aemeasurable).congr (.of_forall fun ω => (rwSumZ_apply W m ω).symm)
  have := (Measure.isProbabilityMeasure_map_iff hmZ).mpr inferInstance
  refine ⟨Measurable.comp_aemeasurable Measurable.of_discrete hmZ, ?_⟩
  rw [lazyRWRealMeasure_def, show (fun ω => (rwSumZ W m ω : ℝ)) = Int.cast ∘ rwSumZ W m from rfl,
    ← AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable hmZ]
  congr 1; refine Measure.ext_of_measureReal_singleton fun x => ?_
  simp [rwSumZ_map_lazyRWProb hr₀ hr₁ hindep hW m x, measureReal_def,
    PMF.toMeasure_apply_singleton, ENNReal.toReal_ofReal (lazyRWProb_nonneg hr₀ hr₁ m x)]

/-- Discrete Fourier transform `∑_{x ∈ ℤ} p_m(x) e^{i ξ x} = (1 - r + r cos ξ)^m`. -/
theorem hasSum_lazyRWProb_cexp (r : ℝ) :
    ∀ (m : ℕ) (ξ : ℝ),
      HasSum (fun x : ℤ => (lazyRWProb r m x : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)))
        ((1 - (r : ℂ) + (r : ℂ) * (Real.cos ξ : ℂ)) ^ m)
  | 0, ξ => (hasSum_ite_eq (0 : ℤ) (1 : ℂ)).congr_fun fun x => by
      rw [lazyRWProb_zero]; split_ifs <;> simp_all
  | m + 1, ξ => by
      let c : ℂ := 1 - (r : ℂ) + (r : ℂ) * (Real.cos ξ : ℂ)
      have ih := hasSum_lazyRWProb_cexp r m ξ
      have hsh (d : ℤ) : HasSum (fun x : ℤ => (lazyRWProb r m (x + d) : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * x)) (Complex.exp (-I * ξ * d) * c ^ m) :=
        ((Equiv.addRight d).hasSum_iff.mpr (ih.mul_left (Complex.exp (-I * ξ * d)))).congr_fun
          fun x => by dsimp only [Function.comp_apply, Equiv.coe_addRight]
                      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      have hce : Complex.exp (-I * ξ * ((-1 : ℤ) : ℂ)) +
          Complex.exp (-I * ξ * ((1 : ℤ) : ℂ)) = 2 * (Real.cos ξ : ℂ) := by
        rw [Int.cast_neg, Int.cast_one, mul_neg_one, mul_one, ← neg_mul (-I) ξ, neg_neg,
          ← cexp_add_cexp_neg_div_two ξ]; ring
      have hcomb :=
        (ih.mul_left (1 - (r : ℂ))).add (((hsh (-1)).add (hsh 1)).mul_left ((r : ℂ) / 2))
      rw [show (1 - (r : ℂ)) * c ^ m + (r : ℂ) / 2 * (Complex.exp (-I * ξ * ((-1 : ℤ) : ℂ)) *
          c ^ m + Complex.exp (-I * ξ * ((1 : ℤ) : ℂ)) * c ^ m) = c ^ (m + 1) by
        rw [← add_mul, ← mul_assoc, mul_comm ((r : ℂ) / 2), hce, pow_succ']; ring] at hcomb
      exact hcomb.congr_fun fun x => by simp only [lazyRWProb_succ, sub_eq_add_neg]; push_cast; ring

/-- Exact characteristic function `𝔼[e^{i ξ Z_m^{(F)}}] = (1 - r + r cos ξ)^m`. -/
theorem charFun_lazyRWRealMeasure (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (m : ℕ) (ξ : ℝ) :
    charFun (lazyRWRealMeasure r hr₀ hr₁ m) ξ =
      (1 - (r : ℂ) + (r : ℂ) * (Real.cos ξ : ℂ)) ^ m :=
  charFun_pmf_map_intCast (lazyRWPMF r hr₀ hr₁ m) (lazyRWProb r m)
    (fun x => by simp [ENNReal.toReal_ofReal (lazyRWProb_nonneg hr₀ hr₁ m x)])
    (hasSum_lazyRWProb_cexp r m ξ)

/-- Exact Fourier integral `p_m(x) = (2π)⁻¹ ∫_{-π}^{π} (1 - r + r cos k)^m cos(x k) dk`. -/
theorem lazyRWProb_eq_fourierIntegral (r : ℝ) (m : ℕ) (x : ℤ) :
    lazyRWProb r m x = (2 * Real.pi)⁻¹ *
      ∫ k in (-Real.pi)..Real.pi, (1 - r + r * Real.cos k) ^ m * Real.cos ((x : ℝ) * k) := by
  induction m generalizing x with
  | zero =>
      have hc := congrArg Complex.re (TauCeti.integral_cexp_intCast_mul_mul_I x)
      rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re ((by fun_prop :
          Continuous fun k : ℝ => Complex.exp ((x : ℂ) * k * I)).intervalIntegrable _ _),
        intervalIntegral.integral_congr (g := fun k => Real.cos ((x : ℝ) * k)) fun k _ => by
          rw [RCLike.re_to_complex, show (x : ℂ) * k * I = (((x : ℝ) * k : ℝ) : ℂ) * I by
            push_cast; ring, Complex.exp_ofReal_mul_I_re]] at hc
      simp only [lazyRWProb_zero, pow_zero, one_mul, hc]
      split_ifs <;> simp; field_simp [(by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  | succ m ih =>
      let p : ℝ → ℝ := fun k => 1 - r + r * Real.cos k
      have hI (c : ℤ) : IntervalIntegrable (fun k => p k ^ m * Real.cos ((c : ℝ) * k))
          volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [lazyRWProb_succ, intervalIntegral.integral_congr (g := fun k => (1 - r) * (p k ^ m *
          Real.cos ((x : ℝ) * k)) + (r / 2) * (p k ^ m * Real.cos (((x - 1 : ℤ) : ℝ) * k) +
          p k ^ m * Real.cos (((x + 1 : ℤ) : ℝ) * k))) fun k _ => by
        dsimp only [p]; rw [show (((x - 1 : ℤ) : ℝ) * k) = (x : ℝ) * k - k by push_cast; ring,
          show (((x + 1 : ℤ) : ℝ) * k) = (x : ℝ) * k + k by push_cast; ring,
          Real.cos_sub, Real.cos_add, pow_succ']; ring,
        intervalIntegral.integral_add ((hI x).const_mul (1 - r))
          (((hI (x - 1)).add (hI (x + 1))).const_mul (r / 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hI (x - 1)) (hI (x + 1)), ih x, ih (x - 1), ih (x + 1)]
      ring

/-! ### Continuous-Time Random Walk (CTRW) Kernel and Differential Equation (Equation (43)) -/

/-- Continuous-time random walk probability kernel `m_t(x) = e^{-t} I_{|x|}(t)`. -/
def ctrwProb (t : ℝ) (x : ℤ) : ℝ := Real.exp (-t) * Real.besselI x.natAbs t
/-- Unfolding formula for `ctrwProb`. -/
theorem ctrwProb_def :
    ctrwProb = fun (t : ℝ) (x : ℤ) => Real.exp (-t) * Real.besselI x.natAbs t := by rfl
/-- Evaluation formula for `ctrwProb`. -/
@[simp] theorem ctrwProb_apply (t : ℝ) (x : ℤ) :
    ctrwProb t x = Real.exp (-t) * Real.besselI x.natAbs t := by rfl
/-- Initial condition `m_0(x) = δ_{x, 0}` for `ctrwProb`. -/
theorem ctrwProb_zero (x : ℤ) : ctrwProb 0 x = if x = 0 then 1 else 0 := by
  rw [ctrwProb_apply, neg_zero, Real.exp_zero, one_mul, Real.besselI_zero]; simp
/-- Spatial parity `m_t(-x) = m_t(x)` of `ctrwProb`. -/
theorem ctrwProb_neg (t : ℝ) (x : ℤ) : ctrwProb t (-x) = ctrwProb t x := by simp [ctrwProb_apply]
/-- Continuity of `t ↦ ctrwProb t x` on `ℝ`. -/
theorem continuous_ctrwProb (x : ℤ) : Continuous (fun t : ℝ => ctrwProb t x) :=
  (Real.continuous_exp.comp continuous_neg).mul (Real.continuous_besselI_natCast x.natAbs)
/-- Strict positivity `0 < ctrwProb t x` for all `t > 0` and `x : ℤ`. -/
theorem ctrwProb_pos {t : ℝ} (ht : 0 < t) (x : ℤ) : 0 < ctrwProb t x :=
  mul_pos (Real.exp_pos (-t))
    (Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) x.natAbs]) ht)
/-- Nonnegativity `0 ≤ ctrwProb t x` for all `t ≥ 0` and `x : ℤ`. -/
theorem ctrwProb_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℤ) : 0 ≤ ctrwProb t x := by
  rcases ht.eq_or_lt with rfl | ht'
  · rw [ctrwProb_zero]; split_ifs <;> positivity
  · exact (ctrwProb_pos ht' x).le

private def natProdEquivIntNat : ℕ × ℕ ≃ ℤ × ℕ where
  toFun p := ((p.1 : ℤ) - (p.2 : ℤ), min p.1 p.2)
  invFun q := if 0 ≤ q.1 then (q.2 + q.1.natAbs, q.2) else (q.2, q.2 + q.1.natAbs)
  left_inv := fun ⟨j, k⟩ => by dsimp only; split_ifs <;> [rw [min_eq_right (by omega)];
    rw [min_eq_left (by omega)]] <;> ext <;> omega
  right_inv := fun ⟨x, m⟩ => by dsimp only; have := Int.natAbs_eq x; split_ifs <;>
    [rw [min_eq_right (Nat.le_add_right m _)]; rw [min_eq_left (Nat.le_add_right m _)]] <;>
    ext <;> omega

private lemma hasSum_exp_norm_pair (u : ℂ) {f : ℕ → ℂ}
    (hf : f = fun n => u ^ n / (n.factorial : ℂ)) :
    HasSum f (Complex.exp u) ∧ Summable fun n : ℕ => ‖f n‖ :=
  ⟨by rw [hf, Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp u,
    (Real.summable_pow_div_factorial ‖u‖).congr fun n => by
      rw [hf, norm_div, norm_pow, Complex.norm_natCast]⟩

/-- Characteristic sum `∑_{x ∈ ℤ} m_t(x) e^{i ξ x} = exp(t(cos ξ - 1))` for all `t, ξ : ℝ`. -/
theorem hasSum_ctrwProb_cexp (t ξ : ℝ) :
    HasSum (fun x : ℤ => (ctrwProb t x : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)))
      (Complex.exp ((t : ℂ) * ((Real.cos ξ : ℂ) - 1))) := by
  obtain ⟨z, hz_eq⟩ : ∃ z : ℂ, z = ((t / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ξ) := ⟨_, rfl⟩
  obtain ⟨w, hw_eq⟩ : ∃ w : ℂ, w = ((t / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ξ) := ⟨_, rfl⟩
  obtain ⟨f, hf_eq⟩ : ∃ f : ℕ → ℂ, f = fun n => z ^ n / (n.factorial : ℂ) := ⟨_, rfl⟩
  obtain ⟨g, hg_eq⟩ : ∃ g : ℕ → ℂ, g = fun n => w ^ n / (n.factorial : ℂ) := ⟨_, rfl⟩
  obtain ⟨hz, hfn⟩ := hasSum_exp_norm_pair z hf_eq
  obtain ⟨hw, hgn⟩ := hasSum_exp_norm_pair w hg_eq
  have hzw := (Equiv.hasSum_iff natProdEquivIntNat.symm).mpr
    (hz.mul hw (summable_mul_of_summable_norm hfn hgn))
  obtain ⟨F, hF_eq⟩ : ∃ F : ℤ × ℕ → ℂ, F = fun q => (((t / 2) ^ (2 * q.2 + q.1.natAbs) /
      ((q.2.factorial * (q.2 + q.1.natAbs).factorial : ℕ) : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (ξ : ℂ) * (q.1 : ℂ)) := ⟨_, rfl⟩
  have hzw' : HasSum F (Complex.exp z * Complex.exp w) := hzw.congr_fun fun ⟨x, m⟩ => by
    have hstep (j k : ℕ) (hjk : j + k = 2 * m + x.natAbs) (hsub : (j : ℤ) - k = x)
        (hfac : j.factorial * k.factorial = m.factorial * (m + x.natAbs).factorial) :
        f j * g k = F (x, m) := by
      have hexp : Complex.exp (I * ξ) ^ j * Complex.exp (-I * ξ) ^ k = Complex.exp (I * ξ * x) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; rw [← hsub]; push_cast; ring
      rw [hf_eq, hg_eq, hF_eq, hz_eq, hw_eq]; dsimp only
      rw [mul_pow, mul_pow, div_mul_div_comm, ← Nat.cast_mul, hfac,
        show (((t / 2 : ℝ) : ℂ) ^ j * Complex.exp (I * ξ) ^ j) *
            (((t / 2 : ℝ) : ℂ) ^ k * Complex.exp (-I * ξ) ^ k) = ((t / 2 : ℝ) : ℂ) ^ (j + k) *
            (Complex.exp (I * ξ) ^ j * Complex.exp (-I * ξ) ^ k) by rw [pow_add]; ring,
        hjk, hexp, mul_div_right_comm]; push_cast; rfl
    dsimp only [Function.comp_apply, natProdEquivIntNat, Equiv.coe_fn_symm_mk]; split_ifs
    · exact (hstep (m + x.natAbs) m (by omega) (by omega) (mul_comm _ _)).symm
    · exact (hstep m (m + x.natAbs) (by omega) (by omega) rfl).symm
  have hfib (x : ℤ) : HasSum (fun m : ℕ => F (x, m))
      ((Real.besselI x.natAbs t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) :=
    ((Complex.hasSum_ofReal.mpr (Real.hasSum_besselI_natCast x.natAbs t)).mul_right _).congr_fun
      fun m => by rw [hF_eq]; simp [Nat.cast_mul]
  have hZ := HasSum.prod_fiberwise hzw' hfib
  rw [← Complex.exp_add, hz_eq, hw_eq, show ((t / 2 : ℝ) : ℂ) * Complex.exp (I * ξ) +
      ((t / 2 : ℝ) : ℂ) * Complex.exp (-I * ξ) = (t : ℂ) *
      ((Complex.exp (I * ξ) + Complex.exp (-I * ξ)) / 2) by push_cast; ring,
    cexp_add_cexp_neg_div_two ξ] at hZ
  rw [show (t : ℂ) * ((Real.cos ξ : ℂ) - 1) = ((-t : ℝ) : ℂ) + (t : ℂ) * (Real.cos ξ : ℂ) by
    push_cast; ring, Complex.exp_add]
  exact (hZ.mul_left (Complex.exp ((-t : ℝ) : ℂ))).congr_fun fun x => by
    rw [← Complex.ofReal_exp]; simp [ctrwProb_apply]; ring

/-- Probability normalization `∑_{x ∈ ℤ} m_t(x) = 1` for every `t : ℝ`. -/
theorem hasSum_ctrwProb (t : ℝ) : HasSum (ctrwProb t) 1 :=
  Complex.hasSum_ofReal.mp <| by simpa using hasSum_ctrwProb_cexp t 0

/-- Position probability mass function of the CTRW on `ℤ` at time `t ≥ 0`. -/
def ctrwPMF (t : ℝ) (ht : 0 ≤ t) : PMF ℤ :=
  ⟨fun x => ENNReal.ofReal (ctrwProb t x),
    hasSum_ofReal_of_nonneg (ctrwProb_nonneg ht) (hasSum_ctrwProb t)⟩
/-- Unfolding formula for `ctrwPMF`. -/
theorem ctrwPMF_def (t : ℝ) (ht : 0 ≤ t) :
    (ctrwPMF t ht : ℤ → ℝ≥0∞) = fun x => ENNReal.ofReal (ctrwProb t x) := by rfl
/-- Evaluation formula for `ctrwPMF`. -/
@[simp] theorem ctrwPMF_apply (t : ℝ) (ht : 0 ≤ t) (x : ℤ) :
    ctrwPMF t ht x = ENNReal.ofReal (ctrwProb t x) := by rfl

/-- Real Borel probability measure of the CTRW on `ℝ` at time `t ≥ 0`. -/
def ctrwRealMeasure (t : ℝ) (ht : 0 ≤ t) : Measure ℝ := (ctrwPMF t ht).toMeasure.map Int.cast
/-- Unfolding formula for `ctrwRealMeasure`. -/
theorem ctrwRealMeasure_def (t : ℝ) (ht : 0 ≤ t) :
    ctrwRealMeasure t ht = (ctrwPMF t ht).toMeasure.map Int.cast := by rfl
/-- `ctrwRealMeasure t ht` is a probability measure. -/
instance isProbabilityMeasure_ctrwRealMeasure (t : ℝ) (ht : 0 ≤ t) :
    IsProbabilityMeasure (ctrwRealMeasure t ht) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
/-- Initial CTRW measure `ctrwRealMeasure 0 _ = Measure.dirac 0`. -/
theorem ctrwRealMeasure_zero : ctrwRealMeasure 0 le_rfl = Measure.dirac (0 : ℝ) := by
  have hpmf : ctrwPMF 0 le_rfl = PMF.pure (0 : ℤ) := by
    ext x; simp only [ctrwPMF_apply, ctrwProb_zero, PMF.pure_apply]; split_ifs <;> simp
  rw [ctrwRealMeasure_def, hpmf, PMF.toMeasure_pure,
    Measure.map_dirac' Measurable.of_discrete, Int.cast_zero]
/-- Exact single-site probability `(ctrwRealMeasure t ht).real {x} = ctrwProb t x`. -/
theorem ctrwRealMeasure_singleton_int (t : ℝ) (ht : 0 ≤ t) (x : ℤ) :
    (ctrwRealMeasure t ht).real {(x : ℝ)} = ctrwProb t x :=
  pmf_map_intCast_singleton_real _ _ (ctrwProb_nonneg ht) (ctrwPMF_apply t ht) x

/-- Characteristic function `𝔼[e^{i ξ Z_t^{(C)}}] = exp(t(cos ξ - 1))`. -/
theorem charFun_ctrwRealMeasure (t : ℝ) (ht : 0 ≤ t) (ξ : ℝ) :
    charFun (ctrwRealMeasure t ht) ξ = Complex.exp ((t : ℂ) * ((Real.cos ξ : ℂ) - 1)) :=
  charFun_pmf_map_intCast (ctrwPMF t ht) (ctrwProb t)
    (fun x => by rw [ctrwPMF_apply, ENNReal.toReal_ofReal (ctrwProb_nonneg ht x)])
    (hasSum_ctrwProb_cexp t ξ)

/-- Fourier integral representation `m_t(x) = (2π)⁻¹ ∫_{-π}^{π} e^{t(cos k - 1)} cos(x k) dk`. -/
theorem ctrwProb_eq_fourierIntegral (t : ℝ) (x : ℤ) :
    ctrwProb t x = (2 * Real.pi)⁻¹ *
      ∫ k in (-Real.pi)..Real.pi, Real.exp (t * (Real.cos k - 1)) * Real.cos ((x : ℝ) * k) := by
  have hint : (∫ k in (-Real.pi)..Real.pi, Real.exp (t * (Real.cos k - 1)) *
        Real.cos ((x : ℝ) * k)) = Real.exp (-t) * ∫ k in (-Real.pi)..Real.pi,
        Real.exp (t * Real.cos k) * Real.cos ((x.natAbs : ℝ) * k) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun k _ => ?_
    have hcos : Real.cos ((x.natAbs : ℝ) * k) = Real.cos ((x : ℝ) * k) := by
      rcases Int.natAbs_eq x with hx | hx <;>
        [rw [← Int.cast_natCast x.natAbs, ← hx];
          (conv_rhs => rw [hx, Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg])]
    rw [hcos, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hint, Real.integral_exp_mul_cos_mul_cos t x.natAbs, ctrwProb_apply]
  field_simp [(by positivity : (2 * Real.pi : ℝ) ≠ 0)]

/-- Exact CTRW differential equation for all `s : ℝ` and `x : ℤ`:
`∂_s m_s(x) = (m_s(x + 1) + m_s(x - 1)) / 2 - m_s(x)`. -/
theorem hasDerivAt_ctrwProb (s : ℝ) (x : ℤ) :
    HasDerivAt (fun τ : ℝ => ctrwProb τ x)
      ((ctrwProb s (x + 1) + ctrwProb s (x - 1)) / 2 - ctrwProb s x) s := by
  let F : ℝ → ℝ → ℝ := fun τ θ => Real.exp (τ * (Real.cos θ - 1)) * Real.cos ((x : ℝ) * θ)
  let F' : ℝ → ℝ → ℝ :=
    fun τ θ => (Real.cos θ - 1) * Real.exp (τ * (Real.cos θ - 1)) * Real.cos ((x : ℝ) * θ)
  have hI (c : ℤ) : IntervalIntegrable (fun θ => Real.exp (s * (Real.cos θ - 1)) *
      Real.cos ((c : ℝ) * θ)) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hderiv_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -Real.pi) (b := Real.pi) (bound := fun _ => 2 * Real.exp (2 * (|s| + 1)))
    (Ioo_mem_nhds (by linarith : s - 1 < s) (by linarith : s < s + 1))
    (Eventually.of_forall fun τ => (by fun_prop : Continuous (F τ)).aestronglyMeasurable)
    (hI x) ((by fun_prop : Continuous (F' s)).aestronglyMeasurable)
    (ae_of_all _ fun θ _ τ hτ => by
      have hsub : |Real.cos θ - 1| ≤ 2 :=
        abs_le.mpr ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩
      have hexp : τ * (Real.cos θ - 1) ≤ 2 * (|s| + 1) := (le_abs_self _).trans <| by
        have : |τ| ≤ |s| + 1 := abs_le.mpr ⟨by linarith [hτ.1, neg_abs_le s],
          by linarith [hτ.2, le_abs_self s]⟩
        rw [abs_mul]; nlinarith [abs_nonneg τ, abs_nonneg (Real.cos θ - 1)]
      dsimp only [F']; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (mul_le_mul hsub (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le
        (by norm_num)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _))
    intervalIntegrable_const (ae_of_all _ fun θ _ τ _ =>
      ((((hasDerivAt_id' τ).mul_const (Real.cos θ - 1)).exp).mul_const
        (Real.cos ((x : ℝ) * θ))).congr_deriv (by dsimp only [F']; ring))).2
  refine ((hderiv_int.const_mul (2 * Real.pi)⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun τ => ctrwProb_eq_fourierIntegral τ x)).congr_deriv ?_
  rw [intervalIntegral.integral_congr (g := fun θ => (Real.exp (s * (Real.cos θ - 1)) *
      Real.cos (((x + 1 : ℤ) : ℝ) * θ) + Real.exp (s * (Real.cos θ - 1)) *
      Real.cos (((x - 1 : ℤ) : ℝ) * θ)) / 2 - F s θ) fun θ _ => by
    dsimp only [F', F]; rw [show (((x + 1 : ℤ) : ℝ) * θ) = (x : ℝ) * θ + θ by push_cast; ring,
      show (((x - 1 : ℤ) : ℝ) * θ) = (x : ℝ) * θ - θ by push_cast; ring,
      Real.cos_add, Real.cos_sub]; ring,
    intervalIntegral.integral_sub (((hI (x + 1)).add (hI (x - 1))).div_const 2) (hI x),
    intervalIntegral.integral_div, intervalIntegral.integral_add (hI (x + 1)) (hI (x - 1)),
    ctrwProb_eq_fourierIntegral s (x + 1), ctrwProb_eq_fourierIntegral s (x - 1),
    ctrwProb_eq_fourierIntegral s x]; ring
/-- Derivative formula for `ctrwProb`. -/
theorem ctrwProb_ode (s : ℝ) (x : ℤ) :
    deriv (fun τ : ℝ => ctrwProb τ x) s =
      (ctrwProb s (x + 1) + ctrwProb s (x - 1)) / 2 - ctrwProb s x :=
  (hasDerivAt_ctrwProb s x).deriv

/-! ### CTRW Continuum Approximation (Equation (41)) and Weak Convergence -/

private lemma exp_neg_sub_one_sub_le {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) - (1 - u) ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t) - t ^ 2 / 2
  have hmono : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop) fun t _ => by
      have hd : HasDerivAt g (-Real.exp (-t) + 1 - t) t := ((((hasDerivAt_neg t).exp).sub
        ((hasDerivAt_id t).const_sub 1)).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
        (by ring)
      rw [hd.deriv]; linarith [Real.add_one_le_exp (-t)]
  have hg := hmono (Set.mem_Ici.mpr le_rfl) hu hu; dsimp only [g] at hg; norm_num at hg; linarith

private lemma pow_sub_pow_le_nat_mul_sub {a b : ℝ} (ha₀ : 0 ≤ a) (hab : a ≤ b) (hb₁ : b ≤ 1) :
    ∀ n : ℕ, b ^ n - a ^ n ≤ (n : ℝ) * (b - a)
  | 0 => by simp
  | n + 1 => calc b ^ (n + 1) - a ^ (n + 1) = b * (b ^ n - a ^ n) + (b - a) * a ^ n := by ring
      _ ≤ 1 * ((n : ℝ) * (b - a)) + (b - a) * 1 := add_le_add
          (mul_le_mul hb₁ (pow_sub_pow_le_nat_mul_sub ha₀ hab hb₁ n)
            (sub_nonneg.mpr (pow_le_pow_left₀ ha₀ hab n)) zero_le_one)
          (mul_le_mul_of_nonneg_left (pow_le_one₀ ha₀ (hab.trans hb₁)) (sub_nonneg.mpr hab))
      _ = ((n + 1 : ℕ) : ℝ) * (b - a) := by push_cast; ring

/-- Quantitative continuum-approximation bound: for `0 ≤ r ≤ 1 / 2`,
`|p_n(x) - m_{n r}(x)| ≤ 2 n r²`. -/
theorem abs_lazyRWProb_sub_ctrwProb_le {r : ℝ} (hr₀ : 0 ≤ r) (hr_half : r ≤ 1 / 2) (n : ℕ)
    (x : ℤ) : |lazyRWProb r n x - ctrwProb ((n : ℝ) * r) x| ≤ 2 * (n : ℝ) * r ^ 2 := by
  let f : ℝ → ℝ := fun k => (1 - r + r * Real.cos k) ^ n * Real.cos ((x : ℝ) * k)
  let g : ℝ → ℝ := fun k => Real.exp ((n : ℝ) * r * (Real.cos k - 1)) * Real.cos ((x : ℝ) * k)
  rw [lazyRWProb_eq_fourierIntegral, ctrwProb_eq_fourierIntegral, ← mul_sub,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous f).intervalIntegrable _ _)
      ((by fun_prop : Continuous g).intervalIntegrable _ _),
    abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), ← Real.norm_eq_abs]
  have hint_le := (intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi)
    (b := Real.pi) (f := fun k => f k - g k) (C := 2 * (n : ℝ) * r ^ 2) fun k _ => by
      let u : ℝ := r * (1 - Real.cos k)
      have hu₀ : 0 ≤ u := mul_nonneg hr₀ (sub_nonneg.mpr (Real.cos_le_one k))
      have ha₀ : 0 ≤ 1 - u := sub_nonneg.mpr (by nlinarith [Real.neg_one_le_cos k])
      have hab : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have hsq := pow_le_pow_left₀ hu₀ (by nlinarith [Real.neg_one_le_cos k] : u ≤ 2 * r) 2
      have hpow_diff : |(1 - u) ^ n - Real.exp (-(n : ℝ) * u)| ≤ 2 * (n : ℝ) * r ^ 2 := by
        rw [show Real.exp (-(n : ℝ) * u) = Real.exp (-u) ^ n by
            rw [← Real.exp_nat_mul, mul_neg, neg_mul],
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha₀ hab n))]
        exact (pow_sub_pow_le_nat_mul_sub ha₀ hab (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu₀))
          n).trans <| (mul_le_mul_of_nonneg_left (exp_neg_sub_one_sub_le hu₀)
            (Nat.cast_nonneg n)).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      rw [show f k - g k = ((1 - u) ^ n - Real.exp (-(n : ℝ) * u)) * Real.cos ((x : ℝ) * k) by
        dsimp [f, g, u]; rw [show (n : ℝ) * r * (Real.cos k - 1) =
          -(n : ℝ) * (r * (1 - Real.cos k)) by ring]; ring, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul hpow_diff (Real.abs_cos_le_one _) (abs_nonneg _)
        (by positivity)).trans_eq (mul_one _)).trans_eq
    (by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)])
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero])

/-- Continuum approximation: whenever `n r(n)² → 0`, `p_n(x) - m_{n r(n)}(x) → 0`. -/
theorem tendsto_lazyRWProb_sub_ctrwProb {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n)
    (hsq : Tendsto (fun n : ℕ => (n : ℝ) * r n ^ 2) atTop (𝓝 0)) (x : ℤ) :
    Tendsto (fun n : ℕ => lazyRWProb (r n) n x - ctrwProb ((n : ℝ) * r n) x) atTop (𝓝 0) := by
  have hr_sq : Tendsto (fun n : ℕ => r n ^ 2) atTop (𝓝 0) := (hsq.div_atTop
    tendsto_natCast_atTop_atTop).congr' ((eventually_ge_atTop 1).mono fun n hn => by
      field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)])
  have hr_half : ∀ᶠ n in atTop, r n ≤ 1 / 2 :=
    (hr_sq.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < (1 / 2) ^ 2))).mono fun n hn => by
      by_contra! hlt; linarith [pow_lt_pow_left₀ hlt (by positivity) two_ne_zero]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using hsq.const_mul 2) (.of_forall fun _ => norm_nonneg _)
    (hr_half.mono fun n hn => ?_))
  simpa only [Real.norm_eq_abs, mul_assoc] using abs_lazyRWProb_sub_ctrwProb_le (hr₀ n) hn n x

/-- Pointwise convergence to the CTRW kernel: if `n * r(n) → t`,
then `p_n(x) → e^{-t} I_{|x|}(t)`. -/
theorem lazyRWProb_tendsto_ctrwProb {r : ℕ → ℝ} {t : ℝ} (hr₀ : ∀ n, 0 ≤ r n)
    (hmul : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (𝓝 t)) (x : ℤ) :
    Tendsto (fun n : ℕ => lazyRWProb (r n) n x) atTop (𝓝 (ctrwProb t x)) := by
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) * r n ^ 2) atTop (𝓝 0) := ((hmul.pow 2).div_atTop
    tendsto_natCast_atTop_atTop).congr' ((eventually_ge_atTop 1).mono fun n hn => by
      field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)])
  simpa using (tendsto_lazyRWProb_sub_ctrwProb hr₀ hsq x).add
    ((continuous_ctrwProb x).continuousAt.tendsto.comp hmul)

/-- Weak convergence of the lazy random walk probability measure to `ctrwRealMeasure t` when
`n * r(n) → t` (`t ≥ 0`). -/
theorem lazyRWRealMeasure_tendsto_ctrwRealMeasure {r : ℕ → ℝ} {t : ℝ} (hr₀ : ∀ n, 0 ≤ r n)
    (hr₁ : ∀ n, r n ≤ 1) (ht : 0 ≤ t)
    (hmul : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => (lazyRWRealMeasure (r n) (hr₀ n) (hr₁ n) n).toProbabilityMeasure)
      atTop (𝓝 (ctrwRealMeasure t ht).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun ξ => ?_
  simp only [Measure.coe_toProbabilityMeasure, charFun_ctrwRealMeasure]
  simp_rw [fun n : ℕ => show charFun (lazyRWRealMeasure (r n) (hr₀ n) (hr₁ n) n) ξ =
      (1 + (-((r n * (1 - Real.cos ξ) : ℝ) : ℂ))) ^ n by
    rw [charFun_lazyRWRealMeasure]; congr 1; push_cast; ring]
  rw [show (t : ℂ) * ((Real.cos ξ : ℂ) - 1) = ((t * (Real.cos ξ - 1) : ℝ) : ℂ) by simp]
  exact Complex.tendsto_one_add_pow_exp_of_tendsto ((Complex.continuous_ofReal.continuousAt.tendsto
    |>.comp (hmul.mul_const (Real.cos ξ - 1))).congr fun n => by simp; ring)

/-! ### Lazy Central Limit Theorem (Equation (44)) and Crossover Corollaries -/

private lemma one_sub_cos_ge_taylor {θ : ℝ} (hθ : |θ| ≤ 2) :
    θ ^ 2 / 2 - θ ^ 4 / 24 ≤ 1 - Real.cos θ := by
  let u : ℝ := |θ| / 2
  have hu₀ : 0 ≤ u := by positivity
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith [show u ≤ 1 by dsimp [u]; linarith]
  have hsq := pow_le_pow_left₀ (by nlinarith : 0 ≤ u - u ^ 3 / 6) (Real.sin_ge_sub_cube hu₀) 2
  have hcos_eq : 1 - Real.cos θ = 2 * Real.sin u ^ 2 := by
    rw [← Real.cos_abs θ, show |θ| = 2 * u by dsimp [u]; ring, Real.cos_two_mul',
      ← Real.sin_sq_add_cos_sq u]; ring
  have hu2 : u ^ 2 = θ ^ 2 / 4 := by dsimp [u]; rw [div_pow, sq_abs]; norm_num
  have hu4 : u ^ 4 = θ ^ 4 / 16 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2]; ring
  rw [hcos_eq]; nlinarith [pow_nonneg hu₀ 6]

private lemma tendsto_charFun_lazyRW_rescaled {r a : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n)
    (hr₁ : ∀ n, r n ≤ 1) (ha_top : Tendsto a atTop atTop) {v : ℝ} (hv : 0 ≤ v)
    (h_ratio : Tendsto (fun n : ℕ => (n : ℝ) * r n / a n) atTop (𝓝 v)) (ξ : ℝ) :
    Tendsto (fun n : ℕ => charFun ((lazyRWRealMeasure (r n) (hr₀ n) (hr₁ n) n).map
        (· / √(a n))) ξ) atTop (𝓝 (charFun (gaussianReal 0 (.mk v hv)) ξ)) := by
  let θ : ℕ → ℝ := fun n => ξ / √(a n)
  simp_rw [fun n : ℕ => show charFun ((lazyRWRealMeasure (r n) (hr₀ n) (hr₁ n) n).map
      (· / √(a n))) ξ = (1 + (-((r n * (1 - Real.cos (θ n)) : ℝ) : ℂ))) ^ n by
    rw [show (fun x : ℝ => x / √(a n)) = ((√(a n))⁻¹ * ·) by ext x; rw [div_eq_inv_mul],
      charFun_map_mul, mul_comm (√(a n))⁻¹ ξ, ← div_eq_mul_inv, charFun_lazyRWRealMeasure]
    congr 1; dsimp only [θ]; push_cast; ring]
  rw [charFun_gaussianReal]
  have hθ0 : Tendsto θ atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp ha_top)
  have hup : Tendsto (fun n : ℕ => ((n : ℝ) * r n / a n) * (ξ ^ 2 / 2)) atTop
      (𝓝 (v * ξ ^ 2 / 2)) := by rw [mul_div_assoc]; exact h_ratio.mul_const _
  have ht2 : Tendsto (fun n : ℕ => ((n : ℝ) * r n / a n) * (ξ ^ 4 / (24 * a n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using h_ratio.mul ((tendsto_const_nhds (x := ξ ^ 4)).div_atTop
      (ha_top.const_mul_atTop (by norm_num : (0 : ℝ) < 24)))
  have hlim_real : Tendsto (fun n : ℕ => (n : ℝ) * r n * (1 - Real.cos (θ n)))
      atTop (𝓝 (v * ξ ^ 2 / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hup.sub ht2) hup ?_ ?_
    · filter_upwards [ha_top.eventually_gt_atTop 0,
        hθ0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 2))] with n ha hθ
      refine le_trans (le_of_eq (by
        dsimp only [θ]; rw [div_pow, div_pow, show (√(a n)) ^ 4 = a n ^ 2 by
          nlinarith [Real.sq_sqrt ha.le], Real.sq_sqrt ha.le]; field_simp [ha.ne']))
        (mul_le_mul_of_nonneg_left (one_sub_cos_ge_taylor (by simpa [Real.dist_eq] using hθ.le))
          (mul_nonneg (Nat.cast_nonneg n) (hr₀ n)))
    · filter_upwards [ha_top.eventually_gt_atTop 0] with n ha
      refine (mul_le_mul_of_nonneg_left (show 1 - Real.cos (θ n) ≤ θ n ^ 2 / 2 by
        linarith [Real.one_sub_sq_div_two_le_cos (x := θ n)]) (mul_nonneg (Nat.cast_nonneg n)
        (hr₀ n))).trans_eq (by
          dsimp only [θ]; rw [div_pow, Real.sq_sqrt ha.le]; field_simp [ha.ne'])
  rw [show (ξ : ℂ) * (0 : ℝ) * Complex.I - ((NNReal.mk v hv : ℝ≥0) : ℂ) * (ξ : ℂ) ^ 2 / 2 =
      ((-(v * ξ ^ 2 / 2) : ℝ) : ℂ) by simp]
  exact Complex.tendsto_one_add_pow_exp_of_tendsto ((Complex.continuous_ofReal.continuousAt.tendsto
    |>.comp hlim_real.neg).congr fun n => by simp; ring)

/-- Lazy random walk central limit theorem: for any `r : ℕ → ℝ` with `0 ≤ r n ≤ 1` and
`n * r n → ∞` (without assuming `r n → 0` or `n * r n ^ 2 → 0`), `Z_n / √(n r(n)) ⇒ N(0, 1)`. -/
theorem lazyRW_central_limit {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1)
    (hmul : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop atTop) :
    Tendsto (fun n : ℕ => @Measure.toProbabilityMeasure ℝ _
        ((lazyRWRealMeasure (r n) (hr₀ n) (hr₁ n) n).map (· / √((n : ℝ) * r n)))
        ((Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun ξ => ?_
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) * r n / ((n : ℝ) * r n)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((hmul.eventually_gt_atTop 0).mono fun n hn => (div_self hn.ne').symm)
  simpa only [Measure.coe_toProbabilityMeasure, show (NNReal.mk (1 : ℝ) zero_le_one) = 1 from rfl]
    using tendsto_charFun_lazyRW_rescaled hr₀ hr₁ hmul zero_le_one hratio ξ

/-- `TendstoInDistribution` formulation of `lazyRW_central_limit`. -/
theorem lazyRW_central_limit_tendstoInDistribution {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n)
    (hr₁ : ∀ n, r n ≤ 1) (hmul : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop atTop)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Z : ∀ n, Ω n → ℝ}
    (hZ : ∀ n, HasLaw (Z n) (lazyRWRealMeasure (r n) (hr₀ n) (hr₁ n) n) (P n)) :
    TendstoInDistribution (fun n ω => Z n ω / √((n : ℝ) * r n)) atTop id P (gaussianReal 0 1) := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => ((hZ n).aemeasurable).div_const _) measurable_id.aemeasurable fun ξ => ?_
  simp_rw [fun n : ℕ => show (P n).map (fun ω => Z n ω / √((n : ℝ) * r n)) =
      (lazyRWRealMeasure (r n) (hr₀ n) (hr₁ n) n).map (· / √((n : ℝ) * r n)) by
    rw [← (hZ n).map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hZ n).aemeasurable]
    rfl, Measure.map_id]
  simpa only [Measure.coe_toProbabilityMeasure] using
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (lazyRW_central_limit hr₀ hr₁ hmul) ξ

/-- Crossover regime `0 ≤ α < 1`: when `α < 1` and `n ^ α * r n → r₀` (`0 < r₀`),
`Z_n / √(n ^ (1 - α)) ⇒ N(0, r₀)`. -/
theorem lazyRW_crossover_normal {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1)
    {α r₀ : ℝ} (hα₁ : α < 1) (hr₀_pos : 0 < r₀)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ α * r n) atTop (𝓝 r₀)) :
    Tendsto (fun n : ℕ => @Measure.toProbabilityMeasure ℝ _
        ((lazyRWRealMeasure (r n) (hr₀ n) (hr₁ n) n).map (· / √((n : ℝ) ^ (1 - α))))
        ((Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance))
      atTop (𝓝 (gaussianReal 0 (.mk r₀ hr₀_pos.le)).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun ξ => ?_
  have ha_top : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hα₁)).comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) * r n / (n : ℝ) ^ (1 - α)) atTop (𝓝 r₀) :=
    hlim.congr' ((eventually_ge_atTop 1).mono fun n hn => by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      dsimp only; rw [Real.rpow_sub hn_pos, Real.rpow_one, div_div_eq_mul_div, mul_assoc,
        mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn_pos.ne', mul_comm])
  simpa only [Measure.coe_toProbabilityMeasure] using
    tendsto_charFun_lazyRW_rescaled hr₀ hr₁ ha_top hr₀_pos.le hratio ξ

/-- Crossover regime `α = 1`: when `n * r n → r₀` (`0 < r₀`),
`Pr(Z_n = x) → e^{-r₀} I_{|x|}(r₀)` pointwise and `lazyRWRealMeasure ⇒ ctrwRealMeasure r₀`. -/
theorem lazyRW_crossover_bessel {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hlim : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (𝓝 r₀)) :
    (∀ x : ℤ, Tendsto (fun n : ℕ => lazyRWProb (r n) n x) atTop
        (𝓝 (Real.exp (-r₀) * Real.besselI x.natAbs r₀))) ∧
      Tendsto (fun n : ℕ => (lazyRWRealMeasure (r n) (hr₀ n) (hr₁ n) n).toProbabilityMeasure)
        atTop (𝓝 (ctrwRealMeasure r₀ hr₀_pos.le).toProbabilityMeasure) :=
  ⟨fun x => by simpa [ctrwProb_apply] using lazyRWProb_tendsto_ctrwProb hr₀ hlim x,
    lazyRWRealMeasure_tendsto_ctrwRealMeasure hr₀ hr₁ hr₀_pos.le hlim⟩

/-- Crossover regime `α > 1` localization: when `α > 1` and `n ^ α * r n → r₀`,
`Pr(Z_n = x) → δ_{x, 0}` and `Z_n ⇒ δ_0`. -/
theorem lazyRW_crossover_localized {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1)
    {α r₀ : ℝ} (hα : 1 < α) (hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ α * r n) atTop (𝓝 r₀)) :
    (∀ x : ℤ, Tendsto (fun n : ℕ => lazyRWProb (r n) n x) atTop
        (𝓝 (if x = 0 then 1 else 0))) ∧
      Tendsto (fun n : ℕ => (lazyRWRealMeasure (r n) (hr₀ n) (hr₁ n) n).toProbabilityMeasure)
        atTop (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
  have hmul_zero : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (𝓝 0) := by
    have h := hlim.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp
      tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h
    refine h.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_apply]
    rw [mul_right_comm, ← Real.rpow_add hn_pos, show α + -(α - 1) = 1 by ring, Real.rpow_one]
  exact ⟨fun x => by simpa [ctrwProb_zero] using lazyRWProb_tendsto_ctrwProb hr₀ hmul_zero x,
    by simpa [ctrwRealMeasure_zero] using
      lazyRWRealMeasure_tendsto_ctrwRealMeasure hr₀ hr₁ le_rfl hmul_zero⟩

/-- Non-vacuity witness for all crossover regimes `0 ≤ α` and `0 < r₀ < 1`. -/
theorem exists_crossover_seq {α r₀ : ℝ} (hα : 0 ≤ α) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ (∀ n, r n ≤ 1) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ α * r n) atTop (𝓝 r₀) := by
  refine ⟨fun n => r₀ / (n + 1 : ℝ) ^ α, fun _ => by positivity, fun n =>
    (div_le_one (by positivity)).mpr (hr₀_lt.le.trans (Real.one_le_rpow
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) hα)), ?_⟩
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at h
    exact h.congr fun n => by field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
  have hpow : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ α * r₀) atTop (𝓝 r₀) := by
    simpa only [Real.one_rpow, one_mul, Function.comp_apply] using
      ((Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp hratio).mul_const r₀
  exact hpow.congr' ((eventually_ge_atTop 1).mono fun n _ => by
    rw [Real.div_rpow (Nat.cast_nonneg n) (by positivity)]; ring)

end Papers.arxiv_1307_3384
