module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoming Chen, Lei Lei, "Energy-Efficient
   Optimization for Physical Layer Security in Multi-Antenna Downlink Networks with QoS
   Guarantee", arXiv:1302.4805 (v1), https://arxiv.org/abs/1302.4805. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_1302_4805.SystemModel
import PaperLib.Analysis.SpecialFunctions.GammaBinomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Closed-Form Secrecy Outage Probability, Positive Secrecy Probability, and Delay Threshold

Formalizes Section II (`\label{eqn11}`–`\label{eqn13}`) of Xiaoming Chen and Lei Lei,
*Energy-Efficient Optimization for Physical Layer Security in Multi-Antenna Downlink Networks
with QoS Guarantee* (`arXiv:1302.4805v1`).

## Main declarations

- `outageProb`: closed-form secrecy outage probability $G(R_{sec}, P)$.
- `integral_outageIntegrand_eq_outageProb`, `probReal_outageEvent_eq_outageProb`,
  `probReal_secrecyCapacity_lt_eq_outageProb`, `outageProb_eq_integral_stdExp`: exact evaluation of
  the outage integral to $G(R_{sec}, P)$.
- `strictMonoOn_outageProb_rate`, `strictAntiOn_outageProb_power`,
  `strictAntiOn_outageProb_alpha_s`, `strictMonoOn_outageProb_alpha_e`: monotonicity of
  $G(R_{sec}, P)$ in $R_{sec} \ge 0$, $P > 0$, $\alpha_s > 0$, and $\alpha_e > 0$.
- `secrecyOutageCapacity`, `outageProb_secrecyOutageCapacity`,
  `tendsto_secrecyOutageCapacity_nhdsWithin_zero_power`,
  `strictAntiOn_secrecyOutageCapacity_alpha_e`: inverse function $G^{-1}(\varepsilon, P)$
  satisfying $G(G^{-1}(\varepsilon, P), P) = \varepsilon$, vanishing as $P \to 0^+$, and
  decreasing with $\alpha_e$.
- `posSecrecyCapacityProb_eq_one_sub_outageProb_zero`, `posSecrecyCapacityProb_eq_beta`,
  `outageProb_zero_indep_power`, `strictMono_posSecrecyProb_antennas`,
  `strictMonoOn_posSecrecyProb_alpha_s`: positive secrecy capacity probability
  $P_r(C_{sec} > 0) = 1 - G(0, P) =
  1 - \frac{\alpha_s^2}{\alpha_e^2} B\bigl(\frac{\alpha_s^2}{\alpha_e^2}, N_t + 1\bigr)$ and its
  comparative statics in $P$, $N_t$, and $\alpha_s$.
- `delayMinRate`, `delayMinRate_quadratic_root`, `arrivalBitRate_lt_delayMinRate`,
  `strictMonoOn_delayMinRate_lam`, `strictAntiOn_delayMinRate_delay`: QoS delay minimum rate
  $C_{\min}$, stability margin, and comparative statics in $\lambda$ and $D$.

## Source correspondence

- `\label{eqn11}`: `outageProb`, `integral_outageIntegrand_eq_outageProb`,
  `probReal_outageEvent_eq_outageProb`, `probReal_secrecyCapacity_lt_eq_outageProb`,
  `strictMonoOn_outageProb_rate`, `strictAntiOn_outageProb_power`, `secrecyOutageCapacity`.
- `\label{eqn12}`: `posSecrecyCapacityProb_eq_one_sub_outageProb_zero`,
  `posSecrecyCapacityProb_eq_beta`, `outageProb_zero_indep_power`,
  `strictMono_posSecrecyProb_antennas`, `strictMonoOn_posSecrecyProb_alpha_s`.
- `\label{eqn13}`: `delayMinRate`, `delayMinRate_quadratic_root`,
  `arrivalBitRate_lt_delayMinRate`, `strictMonoOn_delayMinRate_lam`,
  `strictAntiOn_delayMinRate_delay`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1302_4805

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix Topology ComplexOrder

section OutageClosedForm

/-- Closed-form secrecy outage probability
$$G(R_{sec}, P) = 1 + \sum_{n=1}^{N_t} \binom{N_t}{n} (-1)^n
\frac{1}{1 + n 2^{R_{sec}/W_{bw}} \alpha_e^2 / \alpha_s^2}
\exp\left(-\frac{n (2^{R_{sec}/W_{bw}} - 1)}{P \alpha_s^2}\right)$$. -/
@[expose] noncomputable def outageProb
    (N_t : ℕ) (W_bw α_s α_e R_sec P : ℝ) : ℝ :=
  1 + ∑ n ∈ Finset.Icc 1 N_t,
    (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
      (1 / (1 + (n : ℝ) * (2 : ℝ) ^ (R_sec / W_bw) * (α_e ^ 2 / α_s ^ 2))) *
      Real.exp (-((n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2)))

lemma outageProb_def :
    @outageProb = fun (N_t : ℕ) W_bw α_s α_e R_sec P ↦
      1 + ∑ n ∈ Finset.Icc 1 N_t,
        (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
          (1 / (1 + (n : ℝ) * (2 : ℝ) ^ (R_sec / W_bw) * (α_e ^ 2 / α_s ^ 2))) *
          Real.exp (-((n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2))) := rfl

@[simp]
lemma outageProb_apply (N_t : ℕ) (W_bw α_s α_e R_sec P : ℝ) :
    outageProb N_t W_bw α_s α_e R_sec P =
      1 + ∑ n ∈ Finset.Icc 1 N_t,
        (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
          (1 / (1 + (n : ℝ) * (2 : ℝ) ^ (R_sec / W_bw) * (α_e ^ 2 / α_s ^ 2))) *
          Real.exp (-((n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2))) := rfl

/-- Evaluation of the secrecy outage probability integral to the closed-form
binomial expansion $G(R_{sec}, P)$ for $R_{sec} \ge 0$. -/
theorem integral_outageIntegrand_eq_outageProb {N_t : ℕ}
    {W_bw P α_s α_e R_sec : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hR : 0 ≤ R_sec) :
    ∫ y in Ioi (0 : ℝ),
        legitimateSNRCdf N_t P α_s (outageThresholdSNR W_bw R_sec y) *
          exponentialPDFReal ((P * α_e ^ 2)⁻¹) y =
      outageProb N_t W_bw α_s α_e R_sec P := by
  set a : ℝ := (2 : ℝ) ^ (R_sec / W_bw)
  have hPs_pos : 0 < P * α_s ^ 2 := mul_pos hP (sq_pos_of_pos hαs)
  have hPe_pos : 0 < P * α_e ^ 2 := mul_pos hP (sq_pos_of_pos hαe)
  have h_integrand : ∀ y ∈ Ioi (0 : ℝ),
      legitimateSNRCdf N_t P α_s (outageThresholdSNR W_bw R_sec y) *
        exponentialPDFReal ((P * α_e ^ 2)⁻¹) y =
        ∑ n ∈ Finset.range (N_t + 1),
          (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
            Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2))) *
            (1 / (P * α_e ^ 2) *
              Real.exp (-(((n : ℝ) * a / (P * α_s ^ 2) + 1 / (P * α_e ^ 2)) * y))) := by
    intro y hy
    have hy0 : 0 ≤ y := le_of_lt (mem_Ioi.mp hy)
    have hthresh : 0 ≤ outageThresholdSNR W_bw R_sec y :=
      outageThresholdSNR_nonneg hWbw hR hy0
    rw [legitimateSNRCdf_of_nonneg N_t P α_s hthresh, pdf_eavesdropperSNR_eq hy0]
    have hbinom : (1 - Real.exp (-(outageThresholdSNR W_bw R_sec y / (P * α_s ^ 2)))) ^ N_t =
        ∑ n ∈ Finset.range (N_t + 1),
          (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
            (Real.exp (-(outageThresholdSNR W_bw R_sec y / (P * α_s ^ 2)))) ^ n := by
      rw [sub_eq_neg_add, add_pow]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [one_pow, mul_one, neg_pow]
      ring
    rw [hbinom, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Real.exp_nat_mul]
    have hexp_split : (n : ℝ) * -(outageThresholdSNR W_bw R_sec y / (P * α_s ^ 2)) =
        -((n : ℝ) * (a - 1) / (P * α_s ^ 2)) - ((n : ℝ) * a / (P * α_s ^ 2)) * y := by
      simp only [outageThresholdSNR_apply]
      change (n : ℝ) * -((a * (1 + y) - 1) / (P * α_s ^ 2)) = _
      ring
    rw [hexp_split]
    have hadd_exp : Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2)) -
          ((n : ℝ) * a / (P * α_s ^ 2)) * y) *
          (1 / (P * α_e ^ 2) * Real.exp (-(y / (P * α_e ^ 2)))) =
        Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2))) *
          (1 / (P * α_e ^ 2) *
            Real.exp (-(((n : ℝ) * a / (P * α_s ^ 2) + 1 / (P * α_e ^ 2)) * y))) := by
      have h1 : -((n : ℝ) * (a - 1) / (P * α_s ^ 2)) - ((n : ℝ) * a / (P * α_s ^ 2)) * y +
          -(y / (P * α_e ^ 2)) =
          -((n : ℝ) * (a - 1) / (P * α_s ^ 2)) +
            -(((n : ℝ) * a / (P * α_s ^ 2) + 1 / (P * α_e ^ 2)) * y) := by
        ring
      calc
        Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2)) - ((n : ℝ) * a / (P * α_s ^ 2)) * y) *
            (1 / (P * α_e ^ 2) * Real.exp (-(y / (P * α_e ^ 2))))
            = 1 / (P * α_e ^ 2) *
                (Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2)) -
                  ((n : ℝ) * a / (P * α_s ^ 2)) * y) * Real.exp (-(y / (P * α_e ^ 2)))) := by ring
        _ = 1 / (P * α_e ^ 2) *
              Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2)) - ((n : ℝ) * a / (P * α_s ^ 2)) * y +
                -(y / (P * α_e ^ 2))) := by rw [← Real.exp_add]
        _ = 1 / (P * α_e ^ 2) *
              Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2)) +
                -(((n : ℝ) * a / (P * α_s ^ 2) + 1 / (P * α_e ^ 2)) * y)) := by rw [h1]
        _ = 1 / (P * α_e ^ 2) *
              (Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2))) *
                Real.exp (-(((n : ℝ) * a / (P * α_s ^ 2) + 1 / (P * α_e ^ 2)) * y))) := by
              rw [Real.exp_add]
        _ = _ := by ring
    calc
      (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
          Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2)) - ((n : ℝ) * a / (P * α_s ^ 2)) * y) *
          (1 / (P * α_e ^ 2) * Real.exp (-(y / (P * α_e ^ 2))))
          = (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
              (Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2)) - ((n : ℝ) * a / (P * α_s ^ 2)) * y) *
                (1 / (P * α_e ^ 2) * Real.exp (-(y / (P * α_e ^ 2))))) := by ring
      _ = _ := by rw [hadd_exp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h_integrand]
  have hint_term : ∀ n ∈ Finset.range (N_t + 1),
      IntegrableOn (fun y : ℝ ↦
        (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
          Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2))) *
          (1 / (P * α_e ^ 2) *
            Real.exp (-(((n : ℝ) * a / (P * α_s ^ 2) + 1 / (P * α_e ^ 2)) * y))))
        (Ioi (0 : ℝ)) := by
    intro n _
    have hb : 0 < (n : ℝ) * a / (P * α_s ^ 2) + 1 / (P * α_e ^ 2) := by
      positivity
    have hint0 : IntegrableOn (fun y : ℝ ↦
        Real.exp (-(((n : ℝ) * a / (P * α_s ^ 2) + 1 / (P * α_e ^ 2)) * y))) (Ioi (0 : ℝ)) := by
      have h0 := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0
      simpa only [neg_mul] using h0
    have hsmul : IntegrableOn (fun y : ℝ ↦
        ((N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
          Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2))) * (1 / (P * α_e ^ 2))) *
          Real.exp (-(((n : ℝ) * a / (P * α_s ^ 2) + 1 / (P * α_e ^ 2)) * y))) (Ioi (0 : ℝ)) :=
      hint0.const_mul _
    exact hsmul.congr_fun (fun y _ ↦ by ring) measurableSet_Ioi
  rw [MeasureTheory.integral_finsetSum _ hint_term]
  have heval_term : ∀ n : ℕ,
      (∫ y in Ioi (0 : ℝ),
        (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
          Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2))) *
          (1 / (P * α_e ^ 2) *
            Real.exp (-(((n : ℝ) * a / (P * α_s ^ 2) + 1 / (P * α_e ^ 2)) * y)))) =
        (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
          (1 / (1 + (n : ℝ) * a * (α_e ^ 2 / α_s ^ 2))) *
          Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2))) := by
    intro n
    set b : ℝ := (n : ℝ) * a / (P * α_s ^ 2) + 1 / (P * α_e ^ 2)
    have hb : 0 < b := by positivity
    have hpull : (fun y : ℝ ↦
        (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
          Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2))) *
          (1 / (P * α_e ^ 2) * Real.exp (-(b * y)))) =
        fun y : ℝ ↦
          ((N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
            Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2))) * (1 / (P * α_e ^ 2))) *
            Real.exp (-(b * y)) := by
      ext y
      ring
    rw [hpull, MeasureTheory.integral_const_mul]
    have hcomp : ∫ y in Ioi (0 : ℝ), Real.exp (-(b * y)) = b⁻¹ := by
      have hsmul := MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ Real.exp (-u)) 0 hb
      simp only [mul_zero] at hsmul
      rw [hsmul, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one]
    rw [hcomp]
    have hcoeff : (1 / (P * α_e ^ 2)) * b⁻¹ = 1 / (1 + (n : ℝ) * a * (α_e ^ 2 / α_s ^ 2)) := by
      have hne1 : P * α_e ^ 2 ≠ 0 := hPe_pos.ne'
      have hne2 : α_s ^ 2 ≠ 0 := (sq_pos_of_pos hαs).ne'
      have hne3 : P ≠ 0 := hP.ne'
      dsimp [b]
      field_simp
      ring
    calc
      (N_t.choose n : ℝ) * (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2))) *
          (1 / (P * α_e ^ 2)) * b⁻¹
          = (N_t.choose n : ℝ) * (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) * (a - 1) / (P * α_s ^ 2))) *
              ((1 / (P * α_e ^ 2)) * b⁻¹) := by ring
      _ = _ := by rw [hcoeff]; ring
  simp_rw [heval_term]
  have hsplit : Finset.range (N_t + 1) = insert 0 (Finset.Icc 1 N_t) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), outageProb_apply]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.cast_zero,
    zero_mul, zero_div, neg_zero, Real.exp_zero, add_zero, div_one]
  rfl

/-- Outage probability formula combining `probReal_outageEvent_eq_integral`
and `integral_outageIntegrand_eq_outageProb`. -/
theorem probReal_outageEvent_eq_outageProb {N_t : ℕ} [NeZero N_t]
    {W : Matrix (Fin N_t) (Fin N_t) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    {W_bw P α_s α_e R_sec : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hR : 0 ≤ R_sec)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h g : Ω → Fin N_t → ℂ} (hh_meas : Measurable h) (hg_meas : Measurable g)
    (hind : IndepFun h g μ)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ)
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ) :
    μ.real {ω | channelCapacity W_bw (legitimateSNR P α_s W (h ω)) -
        channelCapacity W_bw (eavesdropperSNR P α_e W (h ω) (g ω)) < R_sec} =
      outageProb N_t W_bw α_s α_e R_sec P := by
  rw [probReal_outageEvent_eq_integral hW hWbw hP hαs hαe hh_meas hg_meas hind hh hg,
    integral_outageIntegrand_eq_outageProb hWbw hP hαs hαe hR]

/-- Direct secrecy-capacity outage probability formula $P_r(C_{sec} < R_{sec}) = G(R_{sec}, P)$
for $R_{sec} > 0$, bridging $C_{sec} = [C_s - C_e]^+$ to `\label{eqn7}` and `\label{eqn11}`. -/
theorem probReal_secrecyCapacity_lt_eq_outageProb {N_t : ℕ} [NeZero N_t]
    {W : Matrix (Fin N_t) (Fin N_t) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    {W_bw P α_s α_e R_sec : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hR : 0 < R_sec)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h g : Ω → Fin N_t → ℂ} (hh_meas : Measurable h) (hg_meas : Measurable g)
    (hind : IndepFun h g μ)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ)
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ) :
    μ.real {ω | secrecyCapacity W_bw (legitimateSNR P α_s W (h ω))
        (eavesdropperSNR P α_e W (h ω) (g ω)) < R_sec} =
      outageProb N_t W_bw α_s α_e R_sec P := by
  have hev : {ω | secrecyCapacity W_bw (legitimateSNR P α_s W (h ω))
      (eavesdropperSNR P α_e W (h ω) (g ω)) < R_sec} =
      {ω | channelCapacity W_bw (legitimateSNR P α_s W (h ω)) -
        channelCapacity W_bw (eavesdropperSNR P α_e W (h ω) (g ω)) < R_sec} := by
    ext ω
    simp [secrecyCapacity_apply, max_lt_iff, hR]
  rw [hev]
  exact probReal_outageEvent_eq_outageProb hW hWbw hP hαs hαe hR.le hh_meas hg_meas hind hh hg

end OutageClosedForm

section MonotonicityAndInverse

private lemma outageProb_eq_integral_cdf {N_t : ℕ}
    {W_bw α_s α_e R_sec P : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hR : 0 ≤ R_sec) :
    outageProb N_t W_bw α_s α_e R_sec P =
      ∫ y in Ioi (0 : ℝ),
        (1 - Real.exp (-(outageThresholdSNR W_bw R_sec y / (P * α_s ^ 2)))) ^ N_t *
          ((P * α_e ^ 2)⁻¹ * Real.exp (-((P * α_e ^ 2)⁻¹ * y))) := by
  rw [← integral_outageIntegrand_eq_outageProb hWbw hP hαs hαe hR]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy0 : 0 ≤ y := le_of_lt (mem_Ioi.mp hy)
  have hth : 0 ≤ outageThresholdSNR W_bw R_sec y := outageThresholdSNR_nonneg hWbw hR hy0
  rw [legitimateSNRCdf_of_nonneg N_t P α_s hth, pdf_eavesdropperSNR_eq hy0,
    one_div, div_eq_mul_inv, div_eq_mul_inv, mul_comm y]

/-- Change-of-variables representation of $G(R_{sec}, P)$ via $u = y / (P \alpha_e^2)$:
$G(R_{sec}, P) = \int_0^\infty
(1 - \exp(-(2^{R_{sec}/W_{bw}}(1 + P\alpha_e^2 u) - 1)/(P\alpha_s^2)))^{N_t} e^{-u}\,du$. -/
lemma outageProb_eq_integral_stdExp {N_t : ℕ}
    {W_bw α_s α_e R_sec P : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hR : 0 ≤ R_sec) :
    outageProb N_t W_bw α_s α_e R_sec P =
      ∫ u in Ioi (0 : ℝ),
        (1 - Real.exp (-((2 : ℝ) ^ (R_sec / W_bw) * (1 + P * α_e ^ 2 * u) - 1) /
          (P * α_s ^ 2))) ^ N_t * Real.exp (-u) := by
  rw [outageProb_eq_integral_cdf hWbw hP hαs hαe hR]
  have hPe : 0 < P * α_e ^ 2 := mul_pos hP (sq_pos_of_pos hαe)
  have hinv : 0 < (P * α_e ^ 2)⁻¹ := inv_pos.mpr hPe
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦
      (1 - Real.exp (-((2 : ℝ) ^ (R_sec / W_bw) * (1 + P * α_e ^ 2 * u) - 1) /
        (P * α_s ^ 2))) ^ N_t * Real.exp (-u)) 0 hinv
  simp only [mul_zero, smul_eq_mul, inv_inv] at hscale
  have heq_integrand : (fun y : ℝ ↦
      (1 - Real.exp (-(outageThresholdSNR W_bw R_sec y / (P * α_s ^ 2)))) ^ N_t *
        ((P * α_e ^ 2)⁻¹ * Real.exp (-((P * α_e ^ 2)⁻¹ * y)))) =
      fun y : ℝ ↦ (P * α_e ^ 2)⁻¹ *
        ((1 - Real.exp (-((2 : ℝ) ^ (R_sec / W_bw) *
          (1 + P * α_e ^ 2 * ((P * α_e ^ 2)⁻¹ * y)) - 1) / (P * α_s ^ 2))) ^ N_t *
          Real.exp (-((P * α_e ^ 2)⁻¹ * y))) := by
    ext y
    have hmul : P * α_e ^ 2 * ((P * α_e ^ 2)⁻¹ * y) = y := by
      field_simp [hPe.ne']
    rw [outageThresholdSNR_apply, hmul, neg_div]
    ring
  rw [heq_integrand, MeasureTheory.integral_const_mul, hscale]
  have hcancel : (P * α_e ^ 2)⁻¹ * (P * α_e ^ 2) = 1 := inv_mul_cancel₀ hPe.ne'
  rw [← mul_assoc, hcancel, one_mul]

private lemma integrableOn_outageProb_stdExp {N_t : ℕ}
    {W_bw R_sec P α_s α_e : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hR : 0 ≤ R_sec) :
    IntegrableOn (fun u : ℝ ↦
      (1 - Real.exp (-((2 : ℝ) ^ (R_sec / W_bw) * (1 + P * α_e ^ 2 * u) - 1) /
        (P * α_s ^ 2))) ^ N_t * Real.exp (-u)) (Ioi (0 : ℝ)) := by
  have hint_exp : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_Ioi 0
  have hmeas : Measurable (fun u : ℝ ↦
      (1 - Real.exp (-((2 : ℝ) ^ (R_sec / W_bw) * (1 + P * α_e ^ 2 * u) - 1) /
        (P * α_s ^ 2))) ^ N_t) := by
    fun_prop
  refine hint_exp.bdd_mul (c := 1) hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_of_lt (mem_Ioi.mp hu)
  have harg : 0 ≤ ((2 : ℝ) ^ (R_sec / W_bw) * (1 + P * α_e ^ 2 * u) - 1) / (P * α_s ^ 2) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (R_sec / W_bw) :=
      Real.one_le_rpow (by norm_num) (div_nonneg hR hWbw.le)
    have h2 : 0 ≤ P * α_e ^ 2 * u := mul_nonneg (mul_nonneg hP.le (sq_nonneg α_e)) hu0
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (R_sec / W_bw) * (1 + P * α_e ^ 2 * u) := by nlinarith
    exact div_nonneg (by linarith) (mul_nonneg hP.le (sq_nonneg α_s))
  have hexp_le : Real.exp (-((2 : ℝ) ^ (R_sec / W_bw) * (1 + P * α_e ^ 2 * u) - 1) /
      (P * α_s ^ 2)) ≤ 1 := by
    rw [neg_div]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg)
  have hexp_nonneg : 0 ≤ Real.exp (-((2 : ℝ) ^ (R_sec / W_bw) * (1 + P * α_e ^ 2 * u) - 1) /
      (P * α_s ^ 2)) := Real.exp_nonneg _
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
  exact pow_le_one₀ (by linarith) (by linarith)

private lemma setIntegral_Ioi_lt_of_forall_lt {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntegrableOn f₁ (Ioi (0 : ℝ))) (hf₂ : IntegrableOn f₂ (Ioi (0 : ℝ)))
    (hlt : ∀ u ∈ Ioi (0 : ℝ), f₁ u < f₂ u) :
    ∫ u in Ioi (0 : ℝ), f₁ u < ∫ u in Ioi (0 : ℝ), f₂ u := by
  have hdiff_pos : 0 < ∫ u in Ioi (0 : ℝ), (f₂ u - f₁ u) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hf₂.sub hf₁)).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact sub_nonneg.mpr (hlt u hu).le
    · have hsup : Ioi (0 : ℝ) ⊆ Function.support (fun u ↦ f₂ u - f₁ u) :=
        fun u hu ↦ ne_of_gt (sub_pos.mpr (hlt u hu))
      have hinter : (Function.support (f₂ - f₁)) ∩ Ioi (0 : ℝ) = Ioi (0 : ℝ) :=
        inter_eq_right.mpr hsup
      rw [hinter, Real.volume_Ioi]
      exact WithTop.top_pos
  rw [integral_sub hf₂ hf₁] at hdiff_pos
  linarith

/-- Strict monotonicity of $G(R_{sec}, P)$ in $R_{sec} \in [0, \infty)$. -/
theorem strictMonoOn_outageProb_rate {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e P : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e) :
    StrictMonoOn (fun R_sec ↦ outageProb N_t W_bw α_s α_e R_sec P) (Ici (0 : ℝ)) := by
  intro R₁ hR₁ R₂ hR₂ hRlt
  have hR₁' : 0 ≤ R₁ := mem_Ici.mp hR₁
  have hR₂' : 0 ≤ R₂ := mem_Ici.mp hR₂
  change outageProb N_t W_bw α_s α_e R₁ P < outageProb N_t W_bw α_s α_e R₂ P
  rw [outageProb_eq_integral_stdExp hWbw hP hαs hαe hR₁',
    outageProb_eq_integral_stdExp hWbw hP hαs hαe hR₂']
  have hPs_pos : 0 < P * α_s ^ 2 := mul_pos hP (sq_pos_of_pos hαs)
  have ha_lt : (2 : ℝ) ^ (R₁ / W_bw) < (2 : ℝ) ^ (R₂ / W_bw) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (div_lt_div_of_pos_right hRlt hWbw)
  have ha₁_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (R₁ / W_bw) :=
    Real.one_le_rpow (by norm_num) (div_nonneg hR₁' hWbw.le)
  let f₁ : ℝ → ℝ := fun u ↦
    (1 - Real.exp (-((2 : ℝ) ^ (R₁ / W_bw) * (1 + P * α_e ^ 2 * u) - 1) /
      (P * α_s ^ 2))) ^ N_t * Real.exp (-u)
  let f₂ : ℝ → ℝ := fun u ↦
    (1 - Real.exp (-((2 : ℝ) ^ (R₂ / W_bw) * (1 + P * α_e ^ 2 * u) - 1) /
      (P * α_s ^ 2))) ^ N_t * Real.exp (-u)
  have hint1 : IntegrableOn f₁ (Ioi (0 : ℝ)) := integrableOn_outageProb_stdExp hWbw hP hR₁'
  have hint2 : IntegrableOn f₂ (Ioi (0 : ℝ)) := integrableOn_outageProb_stdExp hWbw hP hR₂'
  have hlt_pt : ∀ u ∈ Ioi (0 : ℝ), f₁ u < f₂ u := by
    intro u hu
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have hPe_pos : 0 < P * α_e ^ 2 := mul_pos hP (sq_pos_of_pos hαe)
    have h1u_pos : 0 < 1 + P * α_e ^ 2 * u := by positivity
    have harg_lt :
        ((2 : ℝ) ^ (R₁ / W_bw) * (1 + P * α_e ^ 2 * u) - 1) / (P * α_s ^ 2) <
          ((2 : ℝ) ^ (R₂ / W_bw) * (1 + P * α_e ^ 2 * u) - 1) / (P * α_s ^ 2) := by
      gcongr
    have hexp_lt :
        Real.exp (-((2 : ℝ) ^ (R₂ / W_bw) * (1 + P * α_e ^ 2 * u) - 1) / (P * α_s ^ 2)) <
          Real.exp (-((2 : ℝ) ^ (R₁ / W_bw) * (1 + P * α_e ^ 2 * u) - 1) / (P * α_s ^ 2)) := by
      rw [neg_div, neg_div]
      exact Real.exp_lt_exp.mpr (neg_lt_neg harg_lt)
    have hbase1_nonneg :
        0 ≤ 1 - Real.exp (-((2 : ℝ) ^ (R₁ / W_bw) * (1 + P * α_e ^ 2 * u) - 1) /
          (P * α_s ^ 2)) := by
      have harg1 : 0 ≤ ((2 : ℝ) ^ (R₁ / W_bw) * (1 + P * α_e ^ 2 * u) - 1) / (P * α_s ^ 2) := by
        have hmul : 1 ≤ (2 : ℝ) ^ (R₁ / W_bw) * (1 + P * α_e ^ 2 * u) := by
          nlinarith
        exact div_nonneg (by linarith) hPs_pos.le
      rw [neg_div]
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg1)]
    have hpow_lt :
        (1 - Real.exp (-((2 : ℝ) ^ (R₁ / W_bw) * (1 + P * α_e ^ 2 * u) - 1) /
          (P * α_s ^ 2))) ^ N_t <
          (1 - Real.exp (-((2 : ℝ) ^ (R₂ / W_bw) * (1 + P * α_e ^ 2 * u) - 1) /
            (P * α_s ^ 2))) ^ N_t :=
      pow_lt_pow_left₀ (by linarith) hbase1_nonneg (NeZero.ne N_t)
    exact mul_lt_mul_of_pos_right hpow_lt (Real.exp_pos (-u))
  exact setIntegral_Ioi_lt_of_forall_lt hint1 hint2 hlt_pt

/-- Strict anti-monotonicity of $G(R_{sec}, P)$ in $P \in (0, \infty)$ when $R_{sec} > 0$
(`section II`, `section III`). -/
theorem strictAntiOn_outageProb_power {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e R_sec : ℝ} (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hR : 0 < R_sec) :
    StrictAntiOn (fun P ↦ outageProb N_t W_bw α_s α_e R_sec P) (Ioi (0 : ℝ)) := by
  intro P₁ hP₁ P₂ hP₂ hPlt
  have hP₁' : 0 < P₁ := mem_Ioi.mp hP₁
  have hP₂' : 0 < P₂ := mem_Ioi.mp hP₂
  change outageProb N_t W_bw α_s α_e R_sec P₂ < outageProb N_t W_bw α_s α_e R_sec P₁
  rw [outageProb_eq_integral_stdExp hWbw hP₁' hαs hαe hR.le,
    outageProb_eq_integral_stdExp hWbw hP₂' hαs hαe hR.le]
  let a : ℝ := (2 : ℝ) ^ (R_sec / W_bw)
  have ha_gt : 1 < a := Real.one_lt_rpow (by norm_num) (div_pos hR hWbw)
  let f₁ : ℝ → ℝ := fun u ↦
    (1 - Real.exp (-(a * (1 + P₁ * α_e ^ 2 * u) - 1) / (P₁ * α_s ^ 2))) ^ N_t * Real.exp (-u)
  let f₂ : ℝ → ℝ := fun u ↦
    (1 - Real.exp (-(a * (1 + P₂ * α_e ^ 2 * u) - 1) / (P₂ * α_s ^ 2))) ^ N_t * Real.exp (-u)
  have hint1 : IntegrableOn f₁ (Ioi (0 : ℝ)) := integrableOn_outageProb_stdExp hWbw hP₁' hR.le
  have hint2 : IntegrableOn f₂ (Ioi (0 : ℝ)) := integrableOn_outageProb_stdExp hWbw hP₂' hR.le
  have hlt_pt : ∀ u ∈ Ioi (0 : ℝ), f₂ u < f₁ u := by
    intro u hu
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have hsplit : ∀ P > 0, (a * (1 + P * α_e ^ 2 * u) - 1) / (P * α_s ^ 2) =
        (a - 1) / (P * α_s ^ 2) + a * (α_e ^ 2 / α_s ^ 2) * u := by
      intro P hP
      have hne1 : P ≠ 0 := hP.ne'
      have hne2 : α_s ^ 2 ≠ 0 := (sq_pos_of_pos hαs).ne'
      field_simp
      ring
    have harg_lt :
        (a * (1 + P₂ * α_e ^ 2 * u) - 1) / (P₂ * α_s ^ 2) <
          (a * (1 + P₁ * α_e ^ 2 * u) - 1) / (P₁ * α_s ^ 2) := by
      rw [hsplit P₂ hP₂', hsplit P₁ hP₁']
      gcongr
    have hexp_lt :
        Real.exp (-(a * (1 + P₁ * α_e ^ 2 * u) - 1) / (P₁ * α_s ^ 2)) <
          Real.exp (-(a * (1 + P₂ * α_e ^ 2 * u) - 1) / (P₂ * α_s ^ 2)) := by
      rw [neg_div, neg_div]
      exact Real.exp_lt_exp.mpr (neg_lt_neg harg_lt)
    have hbase2_nonneg :
        0 ≤ 1 - Real.exp (-(a * (1 + P₂ * α_e ^ 2 * u) - 1) / (P₂ * α_s ^ 2)) := by
      have harg2 : 0 ≤ (a * (1 + P₂ * α_e ^ 2 * u) - 1) / (P₂ * α_s ^ 2) := by
        have hmul : 1 ≤ a * (1 + P₂ * α_e ^ 2 * u) := by
          have h2 : 0 ≤ P₂ * α_e ^ 2 * u :=
            mul_nonneg (mul_nonneg hP₂'.le (sq_nonneg α_e)) hu_pos.le
          nlinarith
        exact div_nonneg (by linarith) (mul_nonneg hP₂'.le (sq_nonneg α_s))
      rw [neg_div]
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg2)]
    have hpow_lt :
        (1 - Real.exp (-(a * (1 + P₂ * α_e ^ 2 * u) - 1) / (P₂ * α_s ^ 2))) ^ N_t <
          (1 - Real.exp (-(a * (1 + P₁ * α_e ^ 2 * u) - 1) / (P₁ * α_s ^ 2))) ^ N_t :=
      pow_lt_pow_left₀ (by linarith) hbase2_nonneg (NeZero.ne N_t)
    exact mul_lt_mul_of_pos_right hpow_lt (Real.exp_pos (-u))
  exact setIntegral_Ioi_lt_of_forall_lt hint2 hint1 hlt_pt

/-- Strict anti-monotonicity of $G(R_{sec}, P)$ in the legitimate large-scale channel gain
$\alpha_s \in (0, \infty)$ for all $R_{sec} \ge 0$ (`\label{eqn11}`–`\label{eqn12}`). -/
theorem strictAntiOn_outageProb_alpha_s {N_t : ℕ} [NeZero N_t]
    {W_bw α_e R_sec P : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαe : 0 < α_e) (hR : 0 ≤ R_sec) :
    StrictAntiOn (fun α_s ↦ outageProb N_t W_bw α_s α_e R_sec P) (Ioi (0 : ℝ)) := by
  intro s₁ hs₁ s₂ hs₂ hslt
  have hs₁' : 0 < s₁ := mem_Ioi.mp hs₁
  have hs₂' : 0 < s₂ := mem_Ioi.mp hs₂
  change outageProb N_t W_bw s₂ α_e R_sec P < outageProb N_t W_bw s₁ α_e R_sec P
  rw [outageProb_eq_integral_stdExp hWbw hP hs₂' hαe hR,
    outageProb_eq_integral_stdExp hWbw hP hs₁' hαe hR]
  let a : ℝ := (2 : ℝ) ^ (R_sec / W_bw)
  have ha_ge : 1 ≤ a := Real.one_le_rpow (by norm_num) (div_nonneg hR hWbw.le)
  refine setIntegral_Ioi_lt_of_forall_lt
    (integrableOn_outageProb_stdExp hWbw hP hR)
    (integrableOn_outageProb_stdExp hWbw hP hR) fun u hu ↦ ?_
  have hu_pos : 0 < u := mem_Ioi.mp hu
  have hnum_pos : 0 < a * (1 + P * α_e ^ 2 * u) - 1 := by
    have hPeu : 0 < P * α_e ^ 2 * u := by positivity
    nlinarith
  have hden_lt : P * s₁ ^ 2 < P * s₂ ^ 2 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hslt hs₁'.le (by norm_num)) hP
  have harg_lt : (a * (1 + P * α_e ^ 2 * u) - 1) / (P * s₂ ^ 2) <
      (a * (1 + P * α_e ^ 2 * u) - 1) / (P * s₁ ^ 2) :=
    div_lt_div_of_pos_left hnum_pos (by positivity) hden_lt
  have hexp_lt : Real.exp (-(a * (1 + P * α_e ^ 2 * u) - 1) / (P * s₁ ^ 2)) <
      Real.exp (-(a * (1 + P * α_e ^ 2 * u) - 1) / (P * s₂ ^ 2)) := by
    rw [neg_div, neg_div]
    exact Real.exp_lt_exp.mpr (neg_lt_neg harg_lt)
  have hbase_nn : 0 ≤ 1 - Real.exp (-(a * (1 + P * α_e ^ 2 * u) - 1) / (P * s₂ ^ 2)) := by
    rw [neg_div, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
    exact div_nonneg hnum_pos.le (by positivity)
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ (by linarith) hbase_nn (NeZero.ne N_t)) (Real.exp_pos (-u))

/-- Strict monotonicity of $G(R_{sec}, P)$ in the eavesdropper large-scale channel gain
$\alpha_e \in (0, \infty)$ for all $R_{sec} \ge 0$ (`\label{eqn11}`, `Section IV`). -/
theorem strictMonoOn_outageProb_alpha_e {N_t : ℕ} [NeZero N_t]
    {W_bw α_s R_sec P : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hR : 0 ≤ R_sec) :
    StrictMonoOn (fun α_e ↦ outageProb N_t W_bw α_s α_e R_sec P) (Ioi (0 : ℝ)) := by
  intro e₁ he₁ e₂ he₂ helt
  have he₁' : 0 < e₁ := mem_Ioi.mp he₁
  have he₂' : 0 < e₂ := mem_Ioi.mp he₂
  change outageProb N_t W_bw α_s e₁ R_sec P < outageProb N_t W_bw α_s e₂ R_sec P
  rw [outageProb_eq_integral_stdExp hWbw hP hαs he₁' hR,
    outageProb_eq_integral_stdExp hWbw hP hαs he₂' hR]
  let a : ℝ := (2 : ℝ) ^ (R_sec / W_bw)
  have ha_ge : 1 ≤ a := Real.one_le_rpow (by norm_num) (div_nonneg hR hWbw.le)
  refine setIntegral_Ioi_lt_of_forall_lt
    (integrableOn_outageProb_stdExp hWbw hP hR)
    (integrableOn_outageProb_stdExp hWbw hP hR) fun u hu ↦ ?_
  have hu_pos : 0 < u := mem_Ioi.mp hu
  have he_sq : e₁ ^ 2 < e₂ ^ 2 := pow_lt_pow_left₀ helt he₁'.le (by norm_num)
  have harg_lt : (a * (1 + P * e₁ ^ 2 * u) - 1) / (P * α_s ^ 2) <
      (a * (1 + P * e₂ ^ 2 * u) - 1) / (P * α_s ^ 2) := by
    gcongr
  have hexp_lt : Real.exp (-(a * (1 + P * e₂ ^ 2 * u) - 1) / (P * α_s ^ 2)) <
      Real.exp (-(a * (1 + P * e₁ ^ 2 * u) - 1) / (P * α_s ^ 2)) := by
    rw [neg_div, neg_div]
    exact Real.exp_lt_exp.mpr (neg_lt_neg harg_lt)
  have hbase_nn : 0 ≤ 1 - Real.exp (-(a * (1 + P * e₁ ^ 2 * u) - 1) / (P * α_s ^ 2)) := by
    have hnum1 : 0 ≤ a * (1 + P * e₁ ^ 2 * u) - 1 := by
      have hPeu : 0 ≤ P * e₁ ^ 2 * u := by positivity
      nlinarith
    rw [neg_div, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
    exact div_nonneg hnum1 (by positivity)
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ (by linarith) hbase_nn (NeZero.ne N_t)) (Real.exp_pos (-u))

/-- Low-power limit $\lim_{P \to 0^+} G(R_{sec}, P) = 1$ for every $R_{sec} > 0$. -/
theorem tendsto_outageProb_nhdsWithin_zero_power (N_t : ℕ) {W_bw α_s α_e R_sec : ℝ}
    (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hR : 0 < R_sec) :
    Tendsto (fun P ↦ outageProb N_t W_bw α_s α_e R_sec P) (𝓝[>] 0) (𝓝 1) := by
  have hfun : (fun P ↦ outageProb N_t W_bw α_s α_e R_sec P) =
      fun P ↦ 1 + ∑ n ∈ Finset.Icc 1 N_t,
        ((N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
          (1 / (1 + (n : ℝ) * (2 : ℝ) ^ (R_sec / W_bw) * (α_e ^ 2 / α_s ^ 2)))) *
          Real.exp (-((n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2))) := by
    ext P; simp
  rw [hfun]
  suffices hsum : Tendsto (fun P : ℝ ↦ ∑ n ∈ Finset.Icc 1 N_t,
      ((N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
        (1 / (1 + (n : ℝ) * (2 : ℝ) ^ (R_sec / W_bw) * (α_e ^ 2 / α_s ^ 2)))) *
        Real.exp (-((n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2)))) (𝓝[>] 0) (𝓝 0) by
    simpa using tendsto_const_nhds.add hsum
  rw [show (0 : ℝ) = ∑ _n ∈ Finset.Icc 1 N_t, (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
  have ha_gt1 : 1 < (2 : ℝ) ^ (R_sec / W_bw) := Real.one_lt_rpow (by norm_num) (div_pos hR hWbw)
  set cn : ℝ := (n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / α_s ^ 2
  have hcn_pos : 0 < cn := div_pos (mul_pos hn_pos (by linarith)) (sq_pos_of_pos hαs)
  have hlin : Tendsto (fun P : ℝ ↦ P / cn) (𝓝[>] 0) (𝓝 0) := by
    simpa using
      ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).div_const cn
  have hexp_zero : Tendsto (fun P : ℝ ↦
      Real.exp (-((n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin ?_ ?_
    · exact Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with P hP
      have hP_pos : 0 < P := mem_Ioi.mp hP
      have harg_eq : (n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2) = cn / P := by
        dsimp [cn]; ring
      rw [harg_eq, Real.exp_neg]
      have h1 : cn / P ≤ Real.exp (cn / P) := by
        linarith [Real.add_one_le_exp (cn / P)]
      rw [inv_le_comm₀ (Real.exp_pos _) (div_pos hP_pos hcn_pos), inv_div]
      exact h1
  simpa using tendsto_const_nhds.mul hexp_zero

/-- Continuity of $G(R_{sec}, P)$ in $R_{sec}$ on $\mathbb{R}$. -/
lemma continuous_outageProb_rate (N_t : ℕ) {W_bw α_s α_e P : ℝ}
    (hWbw : 0 < W_bw) (hαs : 0 < α_s) :
    Continuous fun R_sec ↦ outageProb N_t W_bw α_s α_e R_sec P := by
  have _ := hWbw
  have hfun : (fun R_sec ↦ outageProb N_t W_bw α_s α_e R_sec P) =
      fun R_sec ↦ 1 + ∑ n ∈ Finset.Icc 1 N_t,
        (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
          (1 / (1 + (n : ℝ) * (2 : ℝ) ^ (R_sec / W_bw) * (α_e ^ 2 / α_s ^ 2))) *
          Real.exp (-((n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2))) := by
    ext R_sec; simp
  rw [hfun]
  refine continuous_const.add (continuous_finsetSum _ fun n _ ↦ ?_)
  have hdenom_ne : ∀ R_sec : ℝ,
      1 + (n : ℝ) * (2 : ℝ) ^ (R_sec / W_bw) * (α_e ^ 2 / α_s ^ 2) ≠ 0 := by
    intro R_sec
    have hterm : 0 ≤ (n : ℝ) * (2 : ℝ) ^ (R_sec / W_bw) * (α_e ^ 2 / α_s ^ 2) := by
      positivity
    linarith
  have hc1 : Continuous fun R_sec : ℝ ↦
      (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
        (1 / (1 + (n : ℝ) * (2 : ℝ) ^ (R_sec / W_bw) * (α_e ^ 2 / α_s ^ 2))) := by
    refine Continuous.mul continuous_const (Continuous.div continuous_const ?_ hdenom_ne)
    refine continuous_const.add ((Continuous.mul continuous_const ?_).mul continuous_const)
    exact Continuous.rpow continuous_const (continuous_id.div_const W_bw)
      (fun _ ↦ Or.inl (by norm_num))
  have hc2 : Continuous fun R_sec : ℝ ↦
      Real.exp (-((n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2))) := by
    refine Real.continuous_exp.comp (Continuous.neg (Continuous.div_const ?_ _))
    refine Continuous.mul continuous_const (Continuous.sub ?_ continuous_const)
    exact Continuous.rpow continuous_const (continuous_id.div_const W_bw)
      (fun _ ↦ Or.inl (by norm_num))
  exact hc1.mul hc2

/-- Limit $\lim_{R_{sec} \to +\infty} G(R_{sec}, P) = 1$. -/
theorem tendsto_outageProb_atTop_rate (N_t : ℕ) {W_bw α_s α_e P : ℝ}
    (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e) :
    Tendsto (fun R_sec ↦ outageProb N_t W_bw α_s α_e R_sec P) atTop (𝓝 1) := by
  have hfun : (fun R_sec ↦ outageProb N_t W_bw α_s α_e R_sec P) =
      fun R_sec ↦ 1 + ∑ n ∈ Finset.Icc 1 N_t,
        (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
          (1 / (1 + (n : ℝ) * (2 : ℝ) ^ (R_sec / W_bw) * (α_e ^ 2 / α_s ^ 2))) *
          Real.exp (-((n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2))) := by
    ext R_sec; simp
  rw [hfun]
  suffices hsum : Tendsto (fun R_sec : ℝ ↦ ∑ n ∈ Finset.Icc 1 N_t,
      (N_t.choose n : ℝ) * (-1 : ℝ) ^ n *
        (1 / (1 + (n : ℝ) * (2 : ℝ) ^ (R_sec / W_bw) * (α_e ^ 2 / α_s ^ 2))) *
        Real.exp (-((n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2)))) atTop (𝓝 0) by
    simpa using tendsto_const_nhds.add hsum
  have hzero : (0 : ℝ) = ∑ _n ∈ Finset.Icc 1 N_t, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_finsetSum _ fun n hn ↦ ?_
  have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hexp_top : Tendsto (fun R_sec : ℝ ↦ (2 : ℝ) ^ (R_sec / W_bw)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp (tendsto_id.atTop_div_const hWbw)
  have hinv_zero : Tendsto (fun R_sec : ℝ ↦
      1 / (1 + (n : ℝ) * (2 : ℝ) ^ (R_sec / W_bw) * (α_e ^ 2 / α_s ^ 2))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hcoeff : 0 < (n : ℝ) * (α_e ^ 2 / α_s ^ 2) := by positivity
    have heq : (fun R_sec : ℝ ↦ 1 + (n : ℝ) * (2 : ℝ) ^ (R_sec / W_bw) * (α_e ^ 2 / α_s ^ 2)) =
        fun R_sec : ℝ ↦ ((n : ℝ) * (α_e ^ 2 / α_s ^ 2)) * (2 : ℝ) ^ (R_sec / W_bw) + 1 := by
      ext R_sec; ring
    rw [heq]
    exact (Tendsto.const_mul_atTop hcoeff hexp_top).atTop_add tendsto_const_nhds
  have hexp_bdd : Tendsto (fun R_sec : ℝ ↦
      Real.exp (-((n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2)))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hcoeff : 0 < (n : ℝ) / (P * α_s ^ 2) := by positivity
    have hpos_top : Tendsto (fun R_sec : ℝ ↦
        (n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2)) atTop atTop := by
      have heq : (fun R_sec : ℝ ↦ (n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2)) =
          fun R_sec : ℝ ↦ ((n : ℝ) / (P * α_s ^ 2)) * ((2 : ℝ) ^ (R_sec / W_bw) + (-1)) := by
        ext R_sec; ring
      rw [heq]
      exact Tendsto.const_mul_atTop hcoeff (hexp_top.atTop_add tendsto_const_nhds)
    have hneg := tendsto_neg_atTop_atBot.comp hpos_top
    simpa only [Function.comp_def, neg_div] using hneg
  have hprod : Tendsto (fun R_sec : ℝ ↦
      ((N_t.choose n : ℝ) * (-1 : ℝ) ^ n) *
        (1 / (1 + (n : ℝ) * (2 : ℝ) ^ (R_sec / W_bw) * (α_e ^ 2 / α_s ^ 2))) *
        Real.exp (-((n : ℝ) * ((2 : ℝ) ^ (R_sec / W_bw) - 1) / (P * α_s ^ 2)))) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := (N_t.choose n : ℝ) * (-1 : ℝ) ^ n)).mul hinv_zero).mul
      hexp_bdd
    simpa only [mul_zero] using h1
  exact hprod

/-- Secrecy outage capacity $R_{sec} = G^{-1}(\varepsilon, P)$ defined as the unique non-negative
rate solving $G(R_{sec}, P) = \varepsilon$ whenever $G(0, P) \le \varepsilon < 1$. -/
noncomputable def secrecyOutageCapacity
    (N_t : ℕ) (W_bw α_s α_e ε P : ℝ) : ℝ :=
  Function.invFunOn (fun R_sec ↦ outageProb N_t W_bw α_s α_e R_sec P) (Ici (0 : ℝ)) ε

lemma existsUnique_outageProb_eq {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e P ε : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hε_lo : outageProb N_t W_bw α_s α_e 0 P ≤ ε) (hε_hi : ε < 1) :
    ∃! R_sec, R_sec ∈ Ici (0 : ℝ) ∧ outageProb N_t W_bw α_s α_e R_sec P = ε := by
  have hcont : ContinuousOn (fun R_sec ↦ outageProb N_t W_bw α_s α_e R_sec P) (Ici (0 : ℝ)) :=
    (continuous_outageProb_rate N_t hWbw hαs).continuousOn
  have hmono := strictMonoOn_outageProb_rate (N_t := N_t) hWbw hP hαs hαe
  have htop := tendsto_outageProb_atTop_rate N_t hWbw hP hαs hαe
  obtain ⟨M, hM0, hM⟩ :=
    ((htop.eventually (eventually_gt_nhds hε_hi)).and (eventually_ge_atTop (0 : ℝ))).exists
  have hIcc := intermediate_value_Icc hM (hcont.mono Icc_subset_Ici_self)
  obtain ⟨R, hRmem, hReq⟩ := hIcc ⟨hε_lo, hM0.le⟩
  refine ⟨R, ⟨Icc_subset_Ici_self hRmem, hReq⟩, fun R' ⟨hR', hR'eq⟩ ↦ ?_⟩
  exact hmono.injOn hR' (Icc_subset_Ici_self hRmem) (hR'eq.trans hReq.symm)

theorem outageProb_secrecyOutageCapacity {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e P ε : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hε_lo : outageProb N_t W_bw α_s α_e 0 P ≤ ε) (hε_hi : ε < 1) :
    0 ≤ secrecyOutageCapacity N_t W_bw α_s α_e ε P ∧
      outageProb N_t W_bw α_s α_e (secrecyOutageCapacity N_t W_bw α_s α_e ε P) P = ε := by
  obtain ⟨R, ⟨hR0, hReq⟩, _⟩ :=
    existsUnique_outageProb_eq (N_t := N_t) hWbw hP hαs hαe hε_lo hε_hi
  have hex : ∃ R ∈ Ici (0 : ℝ), outageProb N_t W_bw α_s α_e R P = ε := ⟨R, hR0, hReq⟩
  exact Function.invFunOn_pos hex

theorem secrecyOutageCapacity_eq_iff {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e P ε R_sec : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hε_lo : outageProb N_t W_bw α_s α_e 0 P ≤ ε) (hε_hi : ε < 1) (hR0 : 0 ≤ R_sec) :
    secrecyOutageCapacity N_t W_bw α_s α_e ε P = R_sec ↔
      outageProb N_t W_bw α_s α_e R_sec P = ε := by
  have hmono := strictMonoOn_outageProb_rate (N_t := N_t) hWbw hP hαs hαe
  have hspec := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hP hαs hαe hε_lo hε_hi
  constructor
  · rintro rfl
    exact hspec.2
  · intro hEq
    exact hmono.injOn (mem_Ici.mpr hspec.1) (mem_Ici.mpr hR0) (hspec.2.trans hEq.symm)

theorem strictMonoOn_secrecyOutageCapacity_eps {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e P : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e) :
    StrictMonoOn (fun ε ↦ secrecyOutageCapacity N_t W_bw α_s α_e ε P)
      (Ico (outageProb N_t W_bw α_s α_e 0 P) 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  have h1 := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hP hαs hαe hε₁.1 hε₁.2
  have h2 := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hP hαs hαe hε₂.1 hε₂.2
  have hmono := strictMonoOn_outageProb_rate (N_t := N_t) hWbw hP hαs hαe
  by_contra! hle
  have hge := hmono.monotoneOn h2.1 h1.1 hle
  linarith [h1.2, h2.2]

theorem strictMonoOn_secrecyOutageCapacity_power {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e ε : ℝ} (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hε_lt : ε < 1) :
    StrictMonoOn (fun P ↦ secrecyOutageCapacity N_t W_bw α_s α_e ε P)
      {P : ℝ | 0 < P ∧ outageProb N_t W_bw α_s α_e 0 P < ε} := by
  intro P₁ hP₁ P₂ hP₂ hPlt
  have h1 := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hP₁.1 hαs hαe hP₁.2.le hε_lt
  have h2 := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hP₂.1 hαs hαe hP₂.2.le hε_lt
  have hR₁_pos : 0 < secrecyOutageCapacity N_t W_bw α_s α_e ε P₁ := by
    refine lt_of_le_of_ne h1.1 ?_
    intro h0
    have h12 := h1.2
    rw [← h0] at h12
    exact hP₁.2.ne h12
  have hG_P2_lt : outageProb N_t W_bw α_s α_e
      (secrecyOutageCapacity N_t W_bw α_s α_e ε P₁) P₂ < ε := by
    have h12 := h1.2
    have hanti := strictAntiOn_outageProb_power (N_t := N_t) hWbw hαs hαe hR₁_pos hP₁.1 hP₂.1 hPlt
    change outageProb N_t W_bw α_s α_e (secrecyOutageCapacity N_t W_bw α_s α_e ε P₁) P₂ <
        outageProb N_t W_bw α_s α_e (secrecyOutageCapacity N_t W_bw α_s α_e ε P₁) P₁ at hanti
    linarith
  by_contra! hle
  have hG_mono := (strictMonoOn_outageProb_rate (N_t := N_t) hWbw hP₂.1 hαs hαe).monotoneOn
    h2.1 h1.1 hle
  linarith [h2.2, hG_P2_lt]

/-- Power-invariance of $G(0, P)$ (`\label{eqn11}`–`\label{eqn12}`): at zero target rate
$R_{sec} = 0$, the outage probability $G(0, P)$ is independent of transmit power $P$. -/
theorem outageProb_zero_indep_power (N_t : ℕ) (W_bw α_s α_e P₁ P₂ : ℝ) :
    outageProb N_t W_bw α_s α_e 0 P₁ = outageProb N_t W_bw α_s α_e 0 P₂ := by
  simp [outageProb_apply]

/-- Low-power limit $\lim_{P \to 0^+} G^{-1}(\varepsilon, P) = 0$ whenever
$G(0, 1) \le \varepsilon < 1$ (`Section III`, Step 1). -/
theorem tendsto_secrecyOutageCapacity_nhdsWithin_zero_power {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e ε : ℝ} (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hε_lo : outageProb N_t W_bw α_s α_e 0 1 ≤ ε) (hε_hi : ε < 1) :
    Tendsto (fun P ↦ secrecyOutageCapacity N_t W_bw α_s α_e ε P) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hlim := tendsto_outageProb_nhdsWithin_zero_power N_t hWbw hαs
    (α_e := α_e) (half_pos hδ)
  filter_upwards [hlim.eventually (eventually_gt_nhds hε_hi), self_mem_nhdsWithin] with P hGP hP
  have hP_pos : 0 < P := mem_Ioi.mp hP
  have hG0P : outageProb N_t W_bw α_s α_e 0 P ≤ ε := by
    rwa [outageProb_zero_indep_power N_t W_bw α_s α_e P 1]
  have hspec := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hP_pos hαs hαe hG0P hε_hi
  have hlt : secrecyOutageCapacity N_t W_bw α_s α_e ε P < δ / 2 := by
    by_contra! hge
    have hmono := (strictMonoOn_outageProb_rate (N_t := N_t) hWbw hP_pos hαs hαe).monotoneOn
      (mem_Ici.mpr (half_pos hδ).le) (mem_Ici.mpr hspec.1) hge
    change outageProb N_t W_bw α_s α_e (δ / 2) P ≤
      outageProb N_t W_bw α_s α_e (secrecyOutageCapacity N_t W_bw α_s α_e ε P) P at hmono
    linarith [hspec.2]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hspec.1]
  linarith

/-- Strict anti-monotonicity of the secrecy outage capacity $G^{-1}(\varepsilon, P)$ in the
eavesdropper large-scale channel gain $\alpha_e > 0$ (`Section IV`, Fig. 3). -/
theorem strictAntiOn_secrecyOutageCapacity_alpha_e {N_t : ℕ} [NeZero N_t]
    {W_bw α_s ε P : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hε_hi : ε < 1) :
    StrictAntiOn (fun α_e ↦ secrecyOutageCapacity N_t W_bw α_s α_e ε P)
      {α_e : ℝ | 0 < α_e ∧ outageProb N_t W_bw α_s α_e 0 P < ε} := by
  intro e₁ he₁ e₂ he₂ helt
  have h1 := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hP hαs he₁.1 he₁.2.le hε_hi
  have h2 := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hP hαs he₂.1 he₂.2.le hε_hi
  have hG_lt : outageProb N_t W_bw α_s e₁
      (secrecyOutageCapacity N_t W_bw α_s e₂ ε P) P < ε := by
    have hmono_e := strictMonoOn_outageProb_alpha_e (N_t := N_t) hWbw hP hαs h2.1
      he₁.1 he₂.1 helt
    change outageProb N_t W_bw α_s e₁ (secrecyOutageCapacity N_t W_bw α_s e₂ ε P) P <
      outageProb N_t W_bw α_s e₂ (secrecyOutageCapacity N_t W_bw α_s e₂ ε P) P at hmono_e
    linarith [h2.2]
  by_contra! hle
  have hmono_r := (strictMonoOn_outageProb_rate (N_t := N_t) hWbw hP hαs he₁.1).monotoneOn
    h1.1 h2.1 hle
  linarith [h1.2, hG_lt]

end MonotonicityAndInverse

section PositiveSecrecyCapacity

/-- Probability of positive secrecy capacity $P_r(C_{sec} > 0) = 1 - G(0, P)$. -/
theorem posSecrecyCapacityProb_eq_one_sub_outageProb_zero {N_t : ℕ} [NeZero N_t]
    {W : Matrix (Fin N_t) (Fin N_t) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    {W_bw P α_s α_e : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h g : Ω → Fin N_t → ℂ} (hh_meas : Measurable h) (hg_meas : Measurable g)
    (hind : IndepFun h g μ)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ)
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ) :
    μ.real {ω | 0 < secrecyCapacity W_bw (legitimateSNR P α_s W (h ω))
        (eavesdropperSNR P α_e W (h ω) (g ω))} =
      1 - outageProb N_t W_bw α_s α_e 0 P := by
  let γ_s : Ω → ℝ := fun ω ↦ legitimateSNR P α_s W (h ω)
  let γ_e : Ω → ℝ := fun ω ↦ eavesdropperSNR P α_e W (h ω) (g ω)
  have hmeas_gs : Measurable γ_s := (measurable_legitimateSNR P α_s W).comp hh_meas
  have hmeas_ge : Measurable γ_e := measurable_eavesdropperSNR P α_e W hh_meas hg_meas
  have hpos_ev : {ω | 0 < secrecyCapacity W_bw (γ_s ω) (γ_e ω)} = {ω | γ_e ω < γ_s ω} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, secrecyCapacity_pos_iff, sub_pos]
    have h1 : -1 < γ_s ω := by linarith [legitimateSNR_nonneg hP.le α_s W (h ω)]
    have h2 : -1 < γ_e ω := by linarith [eavesdropperSNR_nonneg hP.le α_e W (h ω) (g ω)]
    simp only [channelCapacity_apply]
    rw [mul_lt_mul_iff_right₀ hWbw,
      Real.logb_lt_logb_iff (by norm_num) (by linarith) (by linarith)]
    constructor <;> intro h <;> linarith
  have hlt_ev : {ω | channelCapacity W_bw (γ_s ω) - channelCapacity W_bw (γ_e ω) < 0} =
      {ω | γ_s ω < γ_e ω} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, sub_neg]
    have h1 : -1 < γ_s ω := by linarith [legitimateSNR_nonneg hP.le α_s W (h ω)]
    have h2 : -1 < γ_e ω := by linarith [eavesdropperSNR_nonneg hP.le α_e W (h ω) (g ω)]
    simp only [channelCapacity_apply]
    rw [mul_lt_mul_iff_right₀ hWbw,
      Real.logb_lt_logb_iff (by norm_num) (by linarith) (by linarith)]
    constructor <;> intro h <;> linarith
  have hmeas_eq : μ {ω | γ_s ω = γ_e ω} = 0 := by
    have hind_snr : IndepFun γ_s γ_e μ :=
      indepFun_legitimateSNR_eavesdropperSNR hW hP hαe hh_meas hg_meas hind hg
    have hS_meas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hjoint : μ.map (fun ω ↦ (γ_s ω, γ_e ω)) = (μ.map γ_s).prod (μ.map γ_e) :=
      (indepFun_iff_map_prod_eq_prod_map_map hmeas_gs.aemeasurable hmeas_ge.aemeasurable).mp
        hind_snr
    have heq_S : μ {ω | γ_s ω = γ_e ω} =
        ((μ.map γ_s).prod (μ.map γ_e)) {q : ℝ × ℝ | q.1 = q.2} := by
      rw [← hjoint, Measure.map_apply (hmeas_gs.prodMk hmeas_ge) hS_meas]
      rfl
    rw [heq_S, Measure.prod_apply_symm hS_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y ↦ ?_)
    have hpre : (fun x ↦ (x, y)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {y} := by
      ext x; simp
    change (μ.map γ_s) ((fun x ↦ (x, y)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0
    rw [hpre, Measure.map_apply hmeas_gs (measurableSet_singleton y)]
    have hsub : γ_s ⁻¹' {y} ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin N_t)),
          {ω | P * α_s ^ 2 * beamGain W (h ω) i = y} := by
      intro ω hω
      simp only [γ_s, mem_preimage, mem_singleton_iff, legitimateSNR_apply] at hω
      exact mem_biUnion (Finset.mem_univ (selectedBeamIndex W (h ω))) hω
    refine measure_mono_null hsub
      (nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le _ _).trans_eq ?_))
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hc : 0 < P * α_s ^ 2 := mul_pos hP (sq_pos_of_pos hαs)
    have hmeas_i : Measurable fun ω ↦ P * α_s ^ 2 * beamGain W (h ω) i :=
      (measurable_const.mul (measurable_beamGain W i)).comp hh_meas
    have hpre_y : {ω | P * α_s ^ 2 * beamGain W (h ω) i = y} =
        (fun ω ↦ P * α_s ^ 2 * beamGain W (h ω) i) ⁻¹' {y} := rfl
    have haff := ProbabilityTheory.HasLaw.affine_properComplexGaussianMeasure hh
      (Matrix.PosSemidef.one : (1 : Matrix (Fin N_t) (Fin N_t) ℂ).PosSemidef) Wᴴ
      (0 : Fin N_t → ℂ)
    have hunit : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').mp hW
    have hcov : Wᴴ * (1 : Matrix (Fin N_t) (Fin N_t) ℂ) * Wᴴᴴ = 1 := by
      rw [Matrix.mul_one, Matrix.conjTranspose_conjTranspose, hunit]
    simp only [Matrix.mulVec_zero, add_zero, hcov,
      properComplexGaussianMeasure_zero_one_eq_pi] at haff
    have heval : HasLaw (fun ω ↦ (Wᴴ *ᵥ h ω) i) stdComplexGaussianMeasure μ := by
      refine ⟨(measurable_pi_apply i).comp_aemeasurable haff.aemeasurable, ?_⟩
      change Measure.map ((fun v : Fin N_t → ℂ ↦ v i) ∘ fun ω ↦ Wᴴ *ᵥ h ω) μ =
        stdComplexGaussianMeasure
      rw [← AEMeasurable.map_map_of_aemeasurable
        (measurable_pi_apply i).aemeasurable haff.aemeasurable,
        haff.map_eq,
        (measurePreserving_eval (fun _ : Fin N_t ↦ stdComplexGaussianMeasure) i).map_eq]
    have hlaw_i := hasLaw_mul_norm_sq_of_stdComplexGaussian heval hc
    rw [hpre_y, ← Measure.map_apply hmeas_i (measurableSet_singleton y)]
    simpa [beamGain_apply] using
      show (μ.map fun ω ↦ P * α_s ^ 2 * ‖(Wᴴ *ᵥ h ω) i‖ ^ 2) {y} = 0 by
        rw [hlaw_i.map_eq, expMeasure, gammaMeasure,
          withDensity_apply _ (measurableSet_singleton y)]
        simp
  have hcomp_ae : ({ω | γ_e ω < γ_s ω} : Set Ω) =ᵐ[μ] ({ω | γ_s ω < γ_e ω} : Set Ω)ᶜ := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · refine measure_mono_null (fun ω hω ↦ ?_) hmeas_eq
      rcases hω with ⟨h1, h2⟩
      change γ_e ω < γ_s ω at h1
      change ¬ (ω ∈ ({ω | γ_s ω < γ_e ω} : Set Ω)ᶜ) at h2
      simp only [mem_compl_iff, mem_ofPred_eq, not_not] at h2
      exact (lt_asymm h1 h2).elim
    · refine measure_mono_null (fun ω hω ↦ ?_) hmeas_eq
      rcases hω with ⟨h1, h2⟩
      change ω ∈ ({ω | γ_s ω < γ_e ω} : Set Ω)ᶜ at h1
      change ¬ (γ_e ω < γ_s ω) at h2
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at h1 h2
      exact mem_ofPred_eq.mpr (le_antisymm h2 h1)
  change μ.real {ω | 0 < secrecyCapacity W_bw (γ_s ω) (γ_e ω)} = 1 - outageProb N_t W_bw α_s α_e 0 P
  rw [hpos_ev, measureReal_congr hcomp_ae, measureReal_compl (measurableSet_lt hmeas_gs hmeas_ge),
    Measure.real, measure_univ, ENNReal.toReal_one, ← hlt_ev]
  exact congrArg (1 - ·)
    (probReal_outageEvent_eq_outageProb hW hWbw hP hαs hαe le_rfl hh_meas hg_meas hind hh hg)

/-- Exact Beta-function formula for the probability of positive secrecy capacity:
$$1 - G(0, P) = 1 - \frac{\alpha_s^2}{\alpha_e^2}
B\left(\frac{\alpha_s^2}{\alpha_e^2}, N_t + 1\right)$$. -/
theorem one_sub_outageProb_zero_eq_beta {N_t : ℕ}
    {W_bw α_s α_e P : ℝ} (hαs : 0 < α_s) (hαe : 0 < α_e) :
    1 - outageProb N_t W_bw α_s α_e 0 P =
      1 - (α_s ^ 2 / α_e ^ 2) * ProbabilityTheory.beta (α_s ^ 2 / α_e ^ 2) ((N_t : ℝ) + 1) := by
  set p : ℝ := α_s ^ 2 / α_e ^ 2
  have hp_pos : 0 < p := div_pos (sq_pos_of_pos hαs) (sq_pos_of_pos hαe)
  have hbeta_eq : ProbabilityTheory.beta p ((N_t : ℝ) + 1) =
      1 / (p * Real.gammaChoose (p + (N_t : ℝ)) (N_t : ℝ)) :=
    Real.beta_eq_one_div_mul_gammaChoose hp_pos.ne'
  have hchoose_eq : 1 / Real.gammaChoose (p + (N_t : ℝ)) (N_t : ℝ) =
      p * ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ N_t := by
    have hnr : (-1 : ℝ) < (N_t : ℝ) := by
      have : (0 : ℝ) ≤ N_t := Nat.cast_nonneg N_t
      linarith
    have hint := Real.integral_Ioo_rpow_mul_one_sub_div_rpow (M := (1 : ℝ)) (p := p)
      (r := (N_t : ℝ)) zero_lt_one hp_pos hnr
    simp only [div_one, Real.one_rpow, Real.rpow_natCast] at hint
    have hgc_pos : 0 < Real.gammaChoose (p + (N_t : ℝ)) (N_t : ℝ) :=
      Real.gammaChoose_add_pos hp_pos.le hnr
    have hne : p * Real.gammaChoose (p + (N_t : ℝ)) (N_t : ℝ) ≠ 0 :=
      mul_ne_zero hp_pos.ne' hgc_pos.ne'
    calc
      1 / Real.gammaChoose (p + (N_t : ℝ)) (N_t : ℝ)
          = p * (1 / (p * Real.gammaChoose (p + (N_t : ℝ)) (N_t : ℝ))) := by field_simp [hne]
      _ = p * ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ N_t := by rw [← hint]
  have hbin : ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ N_t =
      ∑ n ∈ Finset.range (N_t + 1), (N_t.choose n : ℝ) * (-1 : ℝ) ^ n / (p + n) := by
    have hfun : ∀ t ∈ Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ N_t =
        ∑ n ∈ Finset.range (N_t + 1),
          ((N_t.choose n : ℝ) * (-1 : ℝ) ^ n) * t ^ (p + (n : ℝ) - 1) := by
      intro t ht
      have ht_pos : 0 < t := (mem_Ioo.mp ht).1
      have hpow : (1 - t) ^ N_t =
          ∑ n ∈ Finset.range (N_t + 1), (N_t.choose n : ℝ) * (-1 : ℝ) ^ n * t ^ n := by
        rw [sub_eq_neg_add, add_pow]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [one_pow, mul_one, neg_pow]
        ring
      rw [hpow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Real.rpow_natCast t n]
      have hrpow : t ^ (p - 1) * t ^ (n : ℝ) = t ^ (p + (n : ℝ) - 1) := by
        rw [← Real.rpow_add ht_pos]
        congr 1
        ring
      calc
        t ^ (p - 1) * ((N_t.choose n : ℝ) * (-1 : ℝ) ^ n * t ^ (n : ℝ))
            = (N_t.choose n : ℝ) * (-1 : ℝ) ^ n * (t ^ (p - 1) * t ^ (n : ℝ)) := by ring
        _ = _ := by rw [hrpow]
    rw [setIntegral_congr_fun measurableSet_Ioo hfun]
    have hint_term : ∀ n ∈ Finset.range (N_t + 1),
        IntegrableOn (fun t : ℝ ↦
          ((N_t.choose n : ℝ) * (-1 : ℝ) ^ n) * t ^ (p + (n : ℝ) - 1)) (Ioo (0 : ℝ) 1) := by
      intro n _
      have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (p + (n : ℝ) - 1)) (Ioo (0 : ℝ) 1) := by
        have h := Real.integrableOn_Ioo_rpow_mul_one_sub_div_rpow (M := (1 : ℝ))
          (p := p + (n : ℝ)) (r := 0) zero_lt_one (by positivity) (by norm_num)
        simpa using h
      exact h1.const_mul _
    rw [MeasureTheory.integral_finsetSum _ hint_term]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    have hint_n : ∫ t in Ioo (0 : ℝ) 1, t ^ (p + (n : ℝ) - 1) = 1 / (p + n) := by
      have h := Real.integral_Ioo_rpow_mul_one_sub_div_rpow (M := (1 : ℝ))
        (p := p + (n : ℝ)) (r := 0) zero_lt_one (by positivity) (by norm_num)
      have hpn : (-1 : ℝ) < p + (n : ℝ) := by
        have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      simpa [Real.gammaChoose_zero_right_of_lt hpn] using h
    rw [hint_n]
    ring
  have hbeta_val : p * ProbabilityTheory.beta p ((N_t : ℝ) + 1) =
      p * ∑ n ∈ Finset.range (N_t + 1), (N_t.choose n : ℝ) * (-1 : ℝ) ^ n / (p + n) := by
    rw [hbeta_eq]
    have hnr : (-1 : ℝ) < (N_t : ℝ) := by
      have : (0 : ℝ) ≤ N_t := Nat.cast_nonneg N_t
      linarith
    have hgc_pos : 0 < Real.gammaChoose (p + (N_t : ℝ)) (N_t : ℝ) :=
      Real.gammaChoose_add_pos hp_pos.le hnr
    calc
      p * (1 / (p * Real.gammaChoose (p + (N_t : ℝ)) (N_t : ℝ)))
          = 1 / Real.gammaChoose (p + (N_t : ℝ)) (N_t : ℝ) := by
            field_simp [hp_pos.ne', hgc_pos.ne']
      _ = p * ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ N_t := hchoose_eq
      _ = p * ∑ n ∈ Finset.range (N_t + 1), (N_t.choose n : ℝ) * (-1 : ℝ) ^ n / (p + n) := by
          rw [hbin]
  rw [outageProb_apply]
  simp only [zero_div, Real.rpow_zero, mul_one, sub_self]
  have hsplit : Finset.range (N_t + 1) = insert 0 (Finset.Icc 1 N_t) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hzero_exp : ∀ n : ℕ, Real.exp (-((n : ℝ) * 0 / (P * α_s ^ 2))) = 1 := fun n ↦ by
    simp
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N_t,
      (N_t.choose n : ℝ) * (-1 : ℝ) ^ n * (1 / (1 + (n : ℝ) * (α_e ^ 2 / α_s ^ 2))) *
        Real.exp (-((n : ℝ) * 0 / (P * α_s ^ 2))) =
      ∑ n ∈ Finset.Icc 1 N_t,
        (N_t.choose n : ℝ) * (-1 : ℝ) ^ n * (1 / (1 + (n : ℝ) * (α_e ^ 2 / α_s ^ 2))) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hzero_exp n, mul_one]
  rw [hsum_eq, hbeta_val, hsplit, Finset.sum_insert (by simp), mul_add, Finset.mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.cast_zero, add_zero]
  rw [mul_one_div_cancel hp_pos.ne']
  have hterm : ∀ n ∈ Finset.Icc 1 N_t,
      p * ((N_t.choose n : ℝ) * (-1 : ℝ) ^ n / (p + n)) =
        (N_t.choose n : ℝ) * (-1 : ℝ) ^ n * (1 / (1 + (n : ℝ) * (α_e ^ 2 / α_s ^ 2))) := by
    intro n _
    have hne1 : p ≠ 0 := hp_pos.ne'
    have hne2 : α_s ^ 2 ≠ 0 := (sq_pos_of_pos hαs).ne'
    have hp_inv : α_e ^ 2 / α_s ^ 2 = p⁻¹ := by dsimp [p]; field_simp
    rw [hp_inv]
    have hpos2 : p + (n : ℝ) ≠ 0 := by positivity
    field_simp [hne1, hpos2]
  rw [Finset.sum_congr rfl hterm]

theorem posSecrecyCapacityProb_eq_beta {N_t : ℕ} [NeZero N_t]
    {W : Matrix (Fin N_t) (Fin N_t) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    {W_bw P α_s α_e : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h g : Ω → Fin N_t → ℂ} (hh_meas : Measurable h) (hg_meas : Measurable g)
    (hind : IndepFun h g μ)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ)
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ) :
    μ.real {ω | 0 < secrecyCapacity W_bw (legitimateSNR P α_s W (h ω))
        (eavesdropperSNR P α_e W (h ω) (g ω))} =
      1 - (α_s ^ 2 / α_e ^ 2) * ProbabilityTheory.beta (α_s ^ 2 / α_e ^ 2) ((N_t : ℝ) + 1) := by
  rw [posSecrecyCapacityProb_eq_one_sub_outageProb_zero
      hW hWbw hP hαs hαe hh_meas hg_meas hind hh hg,
    one_sub_outageProb_zero_eq_beta hαs hαe]

/-- Strict monotonicity of the positive secrecy capacity probability $1 - G(0, P)$ in the number
of BS transmit antennas $N_t$: deploying more antennas strictly increases
$P_r(C_{sec} > 0)$ via beamforming array selection gain. -/
theorem strictMono_posSecrecyProb_antennas {W_bw α_s α_e P : ℝ}
    (hαs : 0 < α_s) (hαe : 0 < α_e) :
    StrictMono fun N_t : ℕ ↦ 1 - outageProb N_t W_bw α_s α_e 0 P := by
  intro N₁ N₂ hN
  have hrew : ∀ N : ℕ, outageProb N W_bw α_s α_e 0 P =
      ∫ u in Ioi (0 : ℝ),
        (1 - Real.exp (-((2 : ℝ) ^ ((0 : ℝ) / 1) * (1 + 1 * α_e ^ 2 * u) - 1) /
          (1 * α_s ^ 2))) ^ N * Real.exp (-u) := by
    intro N
    have h1 : outageProb N W_bw α_s α_e 0 P = outageProb N 1 α_s α_e 0 1 := by
      simp [outageProb_apply]
    rw [h1, outageProb_eq_integral_stdExp zero_lt_one zero_lt_one hαs hαe le_rfl]
  suffices hlt : outageProb N₂ W_bw α_s α_e 0 P < outageProb N₁ W_bw α_s α_e 0 P by linarith
  rw [hrew N₂, hrew N₁]
  refine setIntegral_Ioi_lt_of_forall_lt
    (integrableOn_outageProb_stdExp zero_lt_one zero_lt_one le_rfl)
    (integrableOn_outageProb_stdExp zero_lt_one zero_lt_one le_rfl) fun u hu ↦ ?_
  have hu_pos : 0 < u := mem_Ioi.mp hu
  have harg_pos : 0 < ((2 : ℝ) ^ ((0 : ℝ) / 1) * (1 + 1 * α_e ^ 2 * u) - 1) / (1 * α_s ^ 2) := by
    simp only [zero_div, Real.rpow_zero, one_mul, add_sub_cancel_left]
    positivity
  have hexp_lt1 :
      Real.exp (-((2 : ℝ) ^ ((0 : ℝ) / 1) * (1 + 1 * α_e ^ 2 * u) - 1) / (1 * α_s ^ 2)) < 1 := by
    rw [neg_div]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr harg_pos)
  have hbase_pos :
      0 < 1 - Real.exp (-((2 : ℝ) ^ ((0 : ℝ) / 1) * (1 + 1 * α_e ^ 2 * u) - 1) /
        (1 * α_s ^ 2)) := by linarith
  have hbase_lt1 :
      1 - Real.exp (-((2 : ℝ) ^ ((0 : ℝ) / 1) * (1 + 1 * α_e ^ 2 * u) - 1) /
        (1 * α_s ^ 2)) < 1 := sub_lt_self 1 (Real.exp_pos _)
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hbase_pos hbase_lt1 hN)
    (Real.exp_pos (-u))

/-- Strict monotonicity of the positive secrecy capacity probability $1 - G(0, P)$ in the
legitimate large-scale channel gain $\alpha_s \in (0, \infty)$ (`\label{eqn12}`: shorter SU access
distance enhances physical-layer secrecy). -/
theorem strictMonoOn_posSecrecyProb_alpha_s {N_t : ℕ} [NeZero N_t]
    {W_bw α_e P : ℝ} (hαe : 0 < α_e) :
    StrictMonoOn (fun α_s ↦ 1 - outageProb N_t W_bw α_s α_e 0 P) (Ioi (0 : ℝ)) := by
  intro s₁ hs₁ s₂ hs₂ hslt
  have h1 : outageProb N_t W_bw s₁ α_e 0 P = outageProb N_t 1 s₁ α_e 0 1 := by
    simp [outageProb_apply]
  have h2 : outageProb N_t W_bw s₂ α_e 0 P = outageProb N_t 1 s₂ α_e 0 1 := by
    simp [outageProb_apply]
  have hanti := strictAntiOn_outageProb_alpha_s (N_t := N_t) zero_lt_one zero_lt_one hαe le_rfl
    hs₁ hs₂ hslt
  change outageProb N_t 1 s₂ α_e 0 1 < outageProb N_t 1 s₁ α_e 0 1 at hanti
  change 1 - outageProb N_t W_bw s₁ α_e 0 P < 1 - outageProb N_t W_bw s₂ α_e 0 P
  linarith

end PositiveSecrecyCapacity

section DelayConstraint

/-- Minimum secrecy outage capacity $C_{\min}$ required to meet average packet delay $D$ (slots)
with packet length $N_b$ bits, packet arrival rate $\lambda$, and slot duration $T$. -/
@[expose] noncomputable def delayMinRate (D lam N_b T : ℝ) : ℝ :=
  (2 * D * lam + 2 + Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam)) / (4 * D) * (N_b / T)

lemma delayMinRate_def :
    @delayMinRate = fun D lam N_b T ↦
      (2 * D * lam + 2 + Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam)) / (4 * D) *
        (N_b / T) :=
  rfl

@[simp]
lemma delayMinRate_apply (D lam N_b T : ℝ) :
    delayMinRate D lam N_b T =
      (2 * D * lam + 2 + Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam)) / (4 * D) *
        (N_b / T) :=
  rfl

lemma delayMinRate_discriminant_nonneg (D lam : ℝ) :
    0 ≤ (2 * D * lam + 2) ^ 2 - 8 * D * lam := by
  have heq : (2 * D * lam + 2) ^ 2 - 8 * D * lam = 4 * (D * lam) ^ 2 + 4 := by ring
  rw [heq]
  positivity

lemma delayMinRate_pos {D lam N_b T : ℝ}
    (hD : 0 < D) (hlam : 0 ≤ lam) (hNb : 0 < N_b) (hT : 0 < T) :
    0 < delayMinRate D lam N_b T := by
  rw [delayMinRate_apply]
  have h1 : 0 < 2 * D * lam + 2 := by positivity
  have h2 : 0 ≤ Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam) := Real.sqrt_nonneg _
  positivity

/-- The dimensionless rate factor
$\rho_0 = (2D\lambda + 2 + \sqrt{(2D\lambda + 2)^2 - 8D\lambda})/(4D)$
is the larger root of $2D r^2 - (2D\lambda + 2) r + \lambda = 0$. -/
theorem delayMinRate_quadratic_root {D lam : ℝ} (hD : 0 < D) :
    let r := (2 * D * lam + 2 + Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam)) / (4 * D)
    2 * D * r ^ 2 - (2 * D * lam + 2) * r + lam = 0 := by
  intro r
  have hdisc := delayMinRate_discriminant_nonneg D lam
  have hsq : Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam) ^ 2 =
      (2 * D * lam + 2) ^ 2 - 8 * D * lam := Real.sq_sqrt hdisc
  have hDne : D ≠ 0 := hD.ne'
  dsimp [r]
  have hmain :
      2 * D * (2 * D * lam + 2 + Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam)) ^ 2 -
          (2 * D * lam + 2) *
            (2 * D * lam + 2 + Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam)) * (4 * D) +
          lam * (4 * D) ^ 2 = 0 := by
    calc
      2 * D * (2 * D * lam + 2 + Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam)) ^ 2 -
          (2 * D * lam + 2) *
            (2 * D * lam + 2 + Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam)) * (4 * D) +
          lam * (4 * D) ^ 2
          = 2 * D * (Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam) ^ 2 -
              ((2 * D * lam + 2) ^ 2 - 8 * D * lam)) := by ring
      _ = 0 := by rw [hsq]; ring
  have heq : 2 * D *
      ((2 * D * lam + 2 + Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam)) / (4 * D)) ^ 2 -
      (2 * D * lam + 2) *
        ((2 * D * lam + 2 + Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam)) / (4 * D)) + lam =
      (2 * D * (2 * D * lam + 2 + Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam)) ^ 2 -
          (2 * D * lam + 2) *
            (2 * D * lam + 2 + Real.sqrt ((2 * D * lam + 2) ^ 2 - 8 * D * lam)) * (4 * D) +
          lam * (4 * D) ^ 2) / (4 * D) ^ 2 := by
    field_simp [hDne]
  rw [heq, hmain, zero_div]

private lemma delayMinRate_eq_alt {D lam N_b T : ℝ} (hD : 0 < D) :
    delayMinRate D lam N_b T =
      (lam / 2 + 1 / (2 * D) + Real.sqrt (lam ^ 2 + 1 / D ^ 2) / 2) * (N_b / T) := by
  rw [delayMinRate_apply]
  have hdisc : (2 * D * lam + 2) ^ 2 - 8 * D * lam = (2 * D) ^ 2 * (lam ^ 2 + 1 / D ^ 2) := by
    field_simp [hD.ne']
    ring
  rw [hdisc, Real.sqrt_mul (sq_nonneg (2 * D)), Real.sqrt_sq (by positivity)]
  field_simp [hD.ne']
  ring

/-- Queueing stability margin: for every finite delay requirement $D > 0$ and
packet arrival rate $\lambda \ge 0$, the required rate $C_{\min}$ strictly exceeds the average bit
arrival rate $\lambda N_b / T$. -/
theorem arrivalBitRate_lt_delayMinRate {D lam N_b T : ℝ}
    (hD : 0 < D) (hlam : 0 ≤ lam) (hNb : 0 < N_b) (hT : 0 < T) :
    lam * (N_b / T) < delayMinRate D lam N_b T := by
  rw [delayMinRate_eq_alt hD]
  refine mul_lt_mul_of_pos_right ?_ (div_pos hNb hT)
  have hsq : lam < Real.sqrt (lam ^ 2 + 1 / D ^ 2) :=
    calc lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlam).symm
      _ < Real.sqrt (lam ^ 2 + 1 / D ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg lam) (lt_add_of_pos_right _ (by positivity))
  have h1D : 0 < 1 / (2 * D) := by positivity
  linarith

/-- Strict monotonicity of $C_{\min}$ in the packet arrival rate $\lambda \ge 0$. -/
theorem strictMonoOn_delayMinRate_lam {D N_b T : ℝ}
    (hD : 0 < D) (hNb : 0 < N_b) (hT : 0 < T) :
    StrictMonoOn (fun lam ↦ delayMinRate D lam N_b T) (Ici (0 : ℝ)) := by
  intro l₁ hl₁ l₂ hl₂ hlt
  change delayMinRate D l₁ N_b T < delayMinRate D l₂ N_b T
  rw [delayMinRate_eq_alt hD, delayMinRate_eq_alt hD]
  refine mul_lt_mul_of_pos_right ?_ (div_pos hNb hT)
  have hl₁_nn : 0 ≤ l₁ := mem_Ici.mp hl₁
  have hsq : l₁ ^ 2 < l₂ ^ 2 := pow_lt_pow_left₀ hlt hl₁_nn (by norm_num)
  have hsqrt : Real.sqrt (l₁ ^ 2 + 1 / D ^ 2) < Real.sqrt (l₂ ^ 2 + 1 / D ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

/-- Strict anti-monotonicity of $C_{\min}$ in the average delay bound $D > 0$ (`\label{eqn13}`,
`Section III`): relaxing (increasing) the delay tolerance $D$ strictly lowers $C_{\min}$. -/
theorem strictAntiOn_delayMinRate_delay {lam N_b T : ℝ}
    (hNb : 0 < N_b) (hT : 0 < T) :
    StrictAntiOn (fun D ↦ delayMinRate D lam N_b T) (Ioi (0 : ℝ)) := by
  intro D₁ hD₁ D₂ hD₂ hlt
  have hD₁' : 0 < D₁ := mem_Ioi.mp hD₁
  have hD₂' : 0 < D₂ := mem_Ioi.mp hD₂
  change delayMinRate D₂ lam N_b T < delayMinRate D₁ lam N_b T
  rw [delayMinRate_eq_alt hD₂', delayMinRate_eq_alt hD₁']
  refine mul_lt_mul_of_pos_right ?_ (div_pos hNb hT)
  have h1 : 1 / (2 * D₂) < 1 / (2 * D₁) :=
    div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
  have h2 : 1 / D₂ ^ 2 < 1 / D₁ ^ 2 :=
    div_lt_div_of_pos_left zero_lt_one (sq_pos_of_pos hD₁')
      (pow_lt_pow_left₀ hlt hD₁'.le (by norm_num))
  have hsqrt : Real.sqrt (lam ^ 2 + 1 / D₂ ^ 2) < Real.sqrt (lam ^ 2 + 1 / D₁ ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

end DelayConstraint

end Papers.arxiv_1302_4805
