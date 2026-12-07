module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xian Zhang, Xiang-Gen Xia, "OFDM
   Synthetic Aperture Radar Imaging with Sufficient Cyclic Prefix", arXiv:1306.3604 (v2),
   https://arxiv.org/abs/1306.3604, DOI: https://doi.org/10.1109/TGRS.2014.2322813. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1306_3604.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous- and Discrete-Time OFDM SAR Signal Model

Formalization of the continuous-time and discrete-time OFDM synthetic aperture radar (SAR)
signal model, waveform parameter relations, cyclic-prefix periodicity, passband modulation,
continuous-time subcarrier orthogonality (`exp_subcarrier_orthogonal`,
`exp_subcarrier_integral_self`, `exp_subcarrier_integral`) and symbol energy
(`ofdmBasebandPulse_energy`), slant-range delay reduction (`timeDelay_reduction`), and
normalized inverse discrete Fourier transform sampling identities (`ofdmBasebandPulse_sample`,
`ofdmSample_cp_periodic`, `ofdmSample_eq_normIdft`).
-/

public section

namespace Papers.arxiv_1306_3604

open scoped BigOperators
open Complex Real ZMod

/-! ### Private Definitional Unfolding Lemmas -/

private lemma samplingInterval_eq_def (P : SarOfdmParams) :
    P.samplingInterval = 1 / P.B :=
  P.samplingInterval_def

private lemma symbolDuration_eq_def (P : SarOfdmParams) :
    P.symbolDuration = (P.N : ℝ) * P.samplingInterval :=
  P.symbolDuration_def

private lemma subcarrierSpacing_eq_def (P : SarOfdmParams) :
    P.subcarrierSpacing = P.B / (P.N : ℝ) :=
  P.subcarrierSpacing_def

private lemma guardInterval_eq_def (P : SarOfdmParams) :
    P.guardInterval = ((P.M - 1 : ℕ) : ℝ) * P.samplingInterval :=
  P.guardInterval_def

private lemma pulseDuration_eq_def (P : SarOfdmParams) :
    P.pulseDuration = P.symbolDuration + P.guardInterval :=
  P.pulseDuration_def

private lemma rangeResolution_eq_def (P : SarOfdmParams) :
    P.rangeResolution = P.c / (2 * P.B) :=
  P.rangeResolution_def

private lemma swathWidth_eq_def (P : SarOfdmParams) :
    P.swathWidth = (P.M : ℝ) * P.rangeResolution :=
  P.swathWidth_def

private lemma slantRange_eq_def (Rbar ym yp : ℝ) :
    SarOfdmParams.slantRange Rbar ym yp = Real.sqrt (Rbar ^ 2 + (ym - yp) ^ 2) :=
  SarOfdmParams.slantRange_def Rbar ym yp

private lemma broadsideSlantRange_eq_def (P : SarOfdmParams) (Rbar eta : ℝ) :
    P.broadsideSlantRange Rbar eta = Real.sqrt (Rbar ^ 2 + P.vp ^ 2 * eta ^ 2) :=
  P.broadsideSlantRange_def Rbar eta

private lemma ofdmBasebandPulse_eq_def (N : ℕ) (df T Tgi : ℝ) (S : Fin N → ℂ) (t : ℝ) :
    ofdmBasebandPulse N df T Tgi S t =
      if 0 ≤ t ∧ t ≤ T + Tgi then
        ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
          ∑ k : Fin N, S k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (df : ℂ) * (t : ℂ))
      else
        0 :=
  ofdmBasebandPulse_def N df T Tgi S t

private lemma ofdmPassbandPulse_eq_def (N : ℕ) (fc df T Tgi : ℝ) (S : Fin N → ℂ) (t : ℝ) :
    ofdmPassbandPulse N fc df T Tgi S t =
      if 0 ≤ t ∧ t ≤ T + Tgi then
        (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
          ∑ k : Fin N, S k *
            Complex.exp (2 * Real.pi * Complex.I * ((fc + (k : ℝ) * df : ℝ) : ℂ) * (t : ℂ))).re
      else
        0 :=
  ofdmPassbandPulse_def N fc df T Tgi S t

private lemma rangeCellEcho_eq_def (N : ℕ) (fc c T Tgi : ℝ) (S : Fin N → ℂ)
    (gm epsa Rm w : ℂ) (t : ℝ) :
    rangeCellEcho N fc c T Tgi S gm epsa Rm w t =
      let tau : ℝ := 2 * Rm.re / c
      if tau ≤ t ∧ t ≤ tau + T + Tgi then
        gm * epsa * Complex.exp (-4 * Real.pi * Complex.I * (fc : ℂ) * Rm / (c : ℂ)) *
          (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
            ∑ k : Fin N, S k *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((t - tau : ℝ) : ℂ) / (T : ℂ))) +
          w
      else
        w :=
  rangeCellEcho_def N fc c T Tgi S gm epsa Rm w t

private lemma effectiveRcs_eq_def (fc c : ℝ) (gm epsa Rm : ℂ) :
    effectiveRcs fc c gm epsa Rm =
      gm * epsa * Complex.exp (-4 * Real.pi * Complex.I * (fc : ℂ) * Rm / (c : ℂ)) :=
  effectiveRcs_def fc c gm epsa Rm

/-! ### Waveform and Radar Geometry Parameter Identities -/

namespace SarOfdmParams

/-- Subcarrier frequency spacing equals the reciprocal of the useful OFDM symbol duration. -/
theorem subcarrierSpacing_eq_inv_symbolDuration (P : SarOfdmParams) :
    P.subcarrierSpacing = 1 / P.symbolDuration := by
  have hN : (P.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.hN.ne'
  have hB : P.B ≠ 0 := P.hB.ne'
  rw [subcarrierSpacing_eq_def, symbolDuration_eq_def, samplingInterval_eq_def]
  field_simp

/-- Useful OFDM symbol duration equals the ratio of subcarrier count to bandwidth. -/
theorem symbolDuration_eq (P : SarOfdmParams) :
    P.symbolDuration = (P.N : ℝ) / P.B := by
  rw [symbolDuration_eq_def P, samplingInterval_eq_def P]
  ring

/-- Total OFDM pulse duration equals `(N + M - 1)` sampling intervals. -/
theorem pulseDuration_eq (P : SarOfdmParams) :
    P.pulseDuration = ((P.N + P.M - 1 : ℕ) : ℝ) * P.samplingInterval := by
  have hM : 1 ≤ P.M := P.hM
  have hcast : ((P.N + P.M - 1 : ℕ) : ℝ) = (P.N : ℝ) + ((P.M - 1 : ℕ) : ℝ) := by
    rw [show P.N + P.M - 1 = P.N + (P.M - 1) by omega, Nat.cast_add]
  rw [pulseDuration_eq_def, symbolDuration_eq_def, guardInterval_eq_def, hcast]
  ring

/-- Twice the slant-range resolution divided by the speed of light equals the sampling interval. -/
theorem two_mul_rangeResolution_div_c (P : SarOfdmParams) :
    2 * P.rangeResolution / P.c = P.samplingInterval := by
  have hc : P.c ≠ 0 := P.hc.ne'
  have hB : P.B ≠ 0 := P.hB.ne'
  rw [rangeResolution_eq_def, samplingInterval_eq_def]
  field_simp

/-- When `M = N`, the swath width equals half the speed of light times the symbol duration. -/
theorem swathWidth_eq_half_c_mul_symbolDuration (P : SarOfdmParams) (hMN : P.M = P.N) :
    P.swathWidth = P.c * P.symbolDuration / 2 := by
  have hB : P.B ≠ 0 := P.hB.ne'
  rw [swathWidth_eq_def, rangeResolution_eq_def, symbolDuration_eq_def,
    samplingInterval_eq_def, hMN]
  field_simp

/-- When `M = N`, the total OFDM pulse duration equals `(2 * N - 1)` sampling intervals. -/
theorem pulseDuration_swmp (P : SarOfdmParams) (hMN : P.M = P.N) :
    P.pulseDuration = ((2 * P.N - 1 : ℕ) : ℝ) * P.samplingInterval := by
  rw [pulseDuration_eq, hMN, show P.N + P.N - 1 = 2 * P.N - 1 by omega]

/-- Characterization of a valid pulse repetition interval. -/
@[simp]
theorem validPri_iff (P : SarOfdmParams) (Tpri : ℝ) :
    P.ValidPri Tpri ↔ 2 * P.swathWidth / P.c + P.pulseDuration < Tpri :=
  P.validPri_def Tpri

/-- Broadside instantaneous slant range specializes the general instantaneous slant range. -/
theorem broadsideSlantRange_eq_slantRange (P : SarOfdmParams) (Rbar ym yp eta : ℝ)
    (hy : ym - yp = P.vp * eta) :
    P.broadsideSlantRange Rbar eta = SarOfdmParams.slantRange Rbar ym yp := by
  rw [broadsideSlantRange_eq_def P, slantRange_eq_def, hy]
  ring_nf

end SarOfdmParams

/-! ### Continuous-Time Cyclic-Prefix Periodicity and Passband Modulation -/

/-- Periodic extension of the complex exponential across the useful symbol duration `T`. -/
private lemma exp_subcarrier_add_symbolDuration {T : ℝ} (hT : 0 < T) (k : ℕ) (t : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((1 / T : ℝ) : ℂ) * ((t + T : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((1 / T : ℝ) : ℂ) * (t : ℂ)) := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((1 / T : ℝ) : ℂ) * ((t + T : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((1 / T : ℝ) : ℂ) * (t : ℂ) +
          (k : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Continuous-time cyclic-prefix periodicity: the tail of the baseband OFDM pulse on
`[T, T + T_{GI}]` coincides with the head on `[0, T_{GI}]` when `Δf = 1 / T`. -/
theorem ofdmBasebandPulse_periodic {N : ℕ} {df T Tgi t : ℝ} (hT : 0 < T)
    (ht0 : 0 ≤ t) (ht : t ≤ Tgi) (hdf : df = 1 / T) (S : Fin N → ℂ) :
    ofdmBasebandPulse N df T Tgi S (t + T) = ofdmBasebandPulse N df T Tgi S t := by
  have hmem₁ : 0 ≤ t + T ∧ t + T ≤ T + Tgi := ⟨by linarith, by linarith⟩
  have hmem₂ : 0 ≤ t ∧ t ≤ T + Tgi := ⟨ht0, by linarith⟩
  rw [ofdmBasebandPulse_eq_def, ofdmBasebandPulse_eq_def, hdf]
  simp only [hmem₁, hmem₂, and_self, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [exp_subcarrier_add_symbolDuration hT k t]

/-- The real passband OFDM pulse equals the real part of the complex baseband pulse modulated
by the carrier exponential `exp(j 2π f_c t)`. -/
theorem ofdmPassbandPulse_eq_re_mul_exp (N : ℕ) (fc df T Tgi : ℝ) (S : Fin N → ℂ) (t : ℝ) :
    ofdmPassbandPulse N fc df T Tgi S t =
      (ofdmBasebandPulse N df T Tgi S t *
        Complex.exp (2 * Real.pi * Complex.I * (fc : ℂ) * (t : ℂ))).re := by
  rw [ofdmPassbandPulse_eq_def, ofdmBasebandPulse_eq_def]
  split_ifs with h
  · congr 1
    rw [mul_assoc ((Real.sqrt (N : ℝ) : ℂ)⁻¹), Finset.sum_mul]
    refine congr_arg (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ·) ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc (S k), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · simp

/-- Demodulated baseband return from a single range cell expressed via `effectiveRcs` and
`ofdmBasebandPulse` when `Δf = 1 / T`. -/
theorem rangeCellEcho_eq_effectiveRcs_mul_baseband (N : ℕ) (fc c T Tgi : ℝ) (S : Fin N → ℂ)
    (gm epsa Rm w : ℂ) (t : ℝ) :
    rangeCellEcho N fc c T Tgi S gm epsa Rm w t =
      effectiveRcs fc c gm epsa Rm *
        ofdmBasebandPulse N (1 / T) T Tgi S (t - 2 * Rm.re / c) + w := by
  rw [rangeCellEcho_eq_def, effectiveRcs_eq_def, ofdmBasebandPulse_eq_def]
  dsimp only
  have hiff : (2 * Rm.re / c ≤ t ∧ t ≤ 2 * Rm.re / c + T + Tgi) ↔
      (0 ≤ t - 2 * Rm.re / c ∧ t - 2 * Rm.re / c ≤ T + Tgi) := by
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  by_cases h : 2 * Rm.re / c ≤ t ∧ t ≤ 2 * Rm.re / c + T + Tgi
  · have h' : 0 ≤ t - 2 * Rm.re / c ∧ t - 2 * Rm.re / c ≤ T + Tgi := hiff.mp h
    simp only [h, h', and_self, ↓reduceIte]
    congr 3
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    push_cast
    ring
  · have h' : ¬(0 ≤ t - 2 * Rm.re / c ∧ t - 2 * Rm.re / c ≤ T + Tgi) := fun hp => h (hiff.mpr hp)
    simp only [h, h', ↓reduceIte, mul_zero, zero_add]

/-! ### Continuous-Time Subcarrier Orthogonality and Symbol Energy -/

/-- Complex exponential derivative with respect to a real time variable. -/
private lemma hasDerivAt_cexp_const_mul (α : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ))) (Complex.exp (α * (t : ℂ)) * α) t := by
  have h1 : HasDerivAt (fun x : ℝ => α * (x : ℂ)) α t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
  exact (Complex.hasDerivAt_exp (α * (t : ℂ))).comp t h1

/-- Orthogonal complex subcarriers have zero inner product over `[0, T]`. -/
theorem exp_subcarrier_orthogonal {N : ℕ} {T : ℝ} (hT : 0 < T) {k l : Fin N} (hkl : k ≠ l) :
    ∫ t in (0 : ℝ)..T,
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) - (l : ℂ)) * (t : ℂ) / (T : ℂ)) = 0 := by
  set α : ℂ := 2 * Real.pi * Complex.I * ((k : ℂ) - (l : ℂ)) / (T : ℂ)
  have hkl_nat : (k : ℕ) ≠ (l : ℕ) := Fin.val_injective.ne hkl
  have hkl_c : ((k : ℂ) - (l : ℂ)) ≠ 0 :=
    sub_ne_zero.mpr ((Nat.cast_injective (R := ℂ)).ne hkl_nat)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hα : α ≠ 0 := by
    dsimp [α]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero) hkl_c) hTc
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ)) / α)
        (Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) - (l : ℂ)) * (t : ℂ) / (T : ℂ))) t := by
    intro t _
    have hd := (hasDerivAt_cexp_const_mul α t).div_const α
    rw [mul_div_cancel_right₀ _ hα] at hd
    convert hd using 2
    dsimp [α]
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) - (l : ℂ)) * (t : ℂ) / (T : ℂ)))
      MeasureTheory.volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  let m : ℤ := (k : ℕ) - (l : ℕ)
  have hαT : α * (T : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp [α, m]
    rw [div_mul_cancel₀ _ hTc]
    push_cast
    ring
  have hα0 : α * ((0 : ℝ) : ℂ) = 0 := by simp
  rw [hαT, hα0, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_zero, sub_self]

/-- Equal subcarriers integrate to `T` over `[0, T]`. -/
theorem exp_subcarrier_integral_self {N : ℕ} (T : ℝ) (k : Fin N) :
    ∫ t in (0 : ℝ)..T,
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) - (k : ℂ)) * (t : ℂ) / (T : ℂ)) =
        (T : ℂ) := by
  simp [intervalIntegral.integral_const, Complex.real_smul]

/-- Unified orthogonality integral over `[0, T]` for any pair of subcarriers `k, l : Fin N`. -/
theorem exp_subcarrier_integral {N : ℕ} {T : ℝ} (hT : 0 < T) (k l : Fin N) :
    ∫ t in (0 : ℝ)..T,
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) - (l : ℂ)) * (t : ℂ) / (T : ℂ)) =
        if k = l then (T : ℂ) else 0 := by
  split_ifs with h
  · subst h
    exact exp_subcarrier_integral_self T k
  · exact exp_subcarrier_orthogonal hT h

/-- Useful-symbol energy identity: when `∑ k, ‖S k‖ ^ 2 = N`, the squared `L²([0, T])` norm of
the baseband OFDM pulse equals `T`. -/
theorem ofdmBasebandPulse_energy {N : ℕ} {T Tgi : ℝ} (hN : 0 < N) (hT : 0 < T) (hTgi : 0 ≤ Tgi)
    (S : Fin N → ℂ) (hS : ∑ k : Fin N, ‖S k‖ ^ 2 = (N : ℝ)) :
    ∫ t in (0 : ℝ)..T, ‖ofdmBasebandPulse N (1 / T) T Tgi S t‖ ^ 2 = T := by
  let E : Fin N → ℝ → ℂ := fun k t =>
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (T : ℂ))
  let F : ℝ → ℂ := fun t =>
    ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
      ∑ k : Fin N, ∑ l : Fin N,
        (S k * starRingEnd ℂ (S l)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) - (l : ℂ)) * (t : ℂ) / (T : ℂ))
  have hcongr : Set.EqOn (fun t : ℝ => ((‖ofdmBasebandPulse N (1 / T) T Tgi S t‖ ^ 2 : ℝ) : ℂ))
      F (Set.uIcc 0 T) := by
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le hT.le] at ht
    have hmem : 0 ≤ t ∧ t ≤ T + Tgi := ⟨ht.1, by linarith [ht.2]⟩
    have hnorm : ((‖ofdmBasebandPulse N (1 / T) T Tgi S t‖ ^ 2 : ℝ) : ℂ) =
        ofdmBasebandPulse N (1 / T) T Tgi S t *
          starRingEnd ℂ (ofdmBasebandPulse N (1 / T) T Tgi S t) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    rw [hnorm, ofdmBasebandPulse_eq_def]
    simp only [hmem, and_self, ↓reduceIte]
    have hE : ∀ k : Fin N,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((1 / T : ℝ) : ℂ) * (t : ℂ)) =
          E k t := by
      intro k
      dsimp [E]
      congr 1
      push_cast
      ring
    simp_rw [hE]
    have hsqrt_conj : starRingEnd ℂ ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (Real.sqrt (N : ℝ) : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    rw [map_mul, hsqrt_conj, map_sum]
    have hterm : ∀ l : Fin N, starRingEnd ℂ (S l * E l t) =
        starRingEnd ℂ (S l) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (t : ℂ) / (T : ℂ)) := by
      intro l
      rw [map_mul]
      congr 1
      dsimp [E]
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_natCast,
        Complex.conj_I]
      ring
    simp_rw [hterm]
    dsimp [F]
    calc
      (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ∑ k : Fin N, S k * E k t) *
          (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
            ∑ l : Fin N, starRingEnd ℂ (S l) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (t : ℂ) / (T : ℂ)))
        = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
            ((∑ k : Fin N, S k * E k t) *
              (∑ l : Fin N, starRingEnd ℂ (S l) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (t : ℂ) / (T : ℂ)))) := by
          ring
      _ = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
            ∑ k : Fin N, ∑ l : Fin N,
              (S k * starRingEnd ℂ (S l)) *
                Complex.exp
                  (2 * Real.pi * Complex.I * ((k : ℂ) - (l : ℂ)) * (t : ℂ) / (T : ℂ)) := by
          congr 1
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          dsimp [E]
          calc
            S k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (T : ℂ)) *
                (starRingEnd ℂ (S l) *
                  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (t : ℂ) / (T : ℂ)))
              = (S k * starRingEnd ℂ (S l)) *
                  (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (T : ℂ)) *
                    Complex.exp
                      (-2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (t : ℂ) / (T : ℂ))) := by
                ring
            _ = (S k * starRingEnd ℂ (S l)) *
                  Complex.exp
                    (2 * Real.pi * Complex.I * ((k : ℂ) - (l : ℂ)) * (t : ℂ) / (T : ℂ)) := by
                rw [← Complex.exp_add]
                congr 2
                ring
  have hint_c : ∫ t in (0 : ℝ)..T, ((‖ofdmBasebandPulse N (1 / T) T Tgi S t‖ ^ 2 : ℝ) : ℂ) =
      (T : ℂ) := by
    rw [intervalIntegral.integral_congr hcongr]
    dsimp [F]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun k _ =>
        Continuous.intervalIntegrable (by fun_prop) 0 T]
    have hinner : ∀ k : Fin N,
        (∫ t in (0 : ℝ)..T, ∑ l : Fin N,
          (S k * starRingEnd ℂ (S l)) *
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) - (l : ℂ)) * (t : ℂ) / (T : ℂ))) =
          ((‖S k‖ ^ 2 : ℝ) : ℂ) * (T : ℂ) := by
      intro k
      rw [intervalIntegral.integral_finsetSum fun l _ =>
        Continuous.intervalIntegrable (by fun_prop) 0 T]
      simp_rw [intervalIntegral.integral_const_mul, exp_subcarrier_integral hT]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    simp_rw [hinner]
    have hsum_cast : (∑ k : Fin N, ((‖S k‖ ^ 2 : ℝ) : ℂ) * (T : ℂ)) = (N : ℂ) * (T : ℂ) := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hS, Complex.ofReal_natCast]
    rw [hsum_cast]
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hsq : ((Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ)) = (N : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN_nonneg, Complex.ofReal_natCast]
    calc
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((N : ℂ) * (T : ℂ))
        = (((Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ))⁻¹) * (N : ℂ) * (T : ℂ) := by
          rw [mul_inv]
          ring
      _ = (N : ℂ)⁻¹ * (N : ℂ) * (T : ℂ) := by rw [hsq]
      _ = (T : ℂ) := by rw [inv_mul_cancel₀ hN_ne, one_mul]
  rw [intervalIntegral.integral_ofReal] at hint_c
  exact Complex.ofReal_injective hint_c

/-! ### Slant-Range Delay Reduction -/

/-- Slant-range delay reduction across equally spaced range cells: when `R_m = R_0 + m ρ_r`
and `t_0 = 2 R_0 / c`, the delayed fast time `t - 2 R_m / c` reduces to `t - t_0 - m T_s`. -/
theorem timeDelay_reduction (P : SarOfdmParams) (R0 Rm t0 t : ℝ) (m : ℕ)
    (hRm : Rm = R0 + (m : ℝ) * P.rangeResolution) (ht0 : t0 = 2 * R0 / P.c) :
    t - 2 * Rm / P.c = t - t0 - (m : ℝ) * P.samplingInterval := by
  rw [← P.two_mul_rangeResolution_div_c, hRm, ht0]
  ring

/-! ### Discrete-Time Sampling, CP Periodicity, and Normalized IDFT -/

/-- Uniformly sampling the continuous-time baseband OFDM pulse at `t = i T_s` for
`0 ≤ i < N + M - 1` produces the discrete-time CP-OFDM sample sequence `ofdmSample N M S i`. -/
theorem ofdmBasebandPulse_sample {N M : ℕ} {B Ts T Tgi df : ℝ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hB : 0 < B) (hTs : Ts = 1 / B) (hT : T = (N : ℝ) * Ts) (hdf : df = B / (N : ℝ))
    (hTgi : Tgi = ((M - 1 : ℕ) : ℝ) * Ts) (S : Fin N → ℂ) {i : ℤ}
    (hi0 : 0 ≤ i) (hi : i < (N + M - 1 : ℕ)) :
    ofdmBasebandPulse N df T Tgi S ((i : ℝ) * Ts) = ofdmSample N M S i := by
  have hTs_pos : 0 < Ts := by rw [hTs]; positivity
  have hNM_eq : N + (M - 1) = N + M - 1 := by omega
  have hi_le : (i : ℝ) ≤ (N : ℝ) + ((M - 1 : ℕ) : ℝ) := by
    have hi' : (i : ℝ) ≤ ((N + M - 1 : ℕ) : ℝ) := by exact_mod_cast hi.le
    rwa [← hNM_eq, Nat.cast_add] at hi'
  have hmem_cont : 0 ≤ (i : ℝ) * Ts ∧ (i : ℝ) * Ts ≤ T + Tgi := by
    refine ⟨mul_nonneg (by positivity) hTs_pos.le, ?_⟩
    rw [hT, hTgi, ← add_mul]
    exact mul_le_mul_of_nonneg_right hi_le hTs_pos.le
  have hmem_disc : 0 ≤ i ∧ i < (N + (M - 1) : ℕ) := ⟨hi0, by rwa [hNM_eq]⟩
  rw [ofdmBasebandPulse_eq_def, ofdmSample_def, ofdmSampleWithCp_def]
  simp only [hmem_cont, hmem_disc, and_self, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hdf, hTs]
  push_cast
  field_simp

/-- Parameter-record specialization of `ofdmBasebandPulse_sample`. -/
theorem ofdmBasebandPulse_sample_params (P : SarOfdmParams) (S : Fin P.N → ℂ) {i : ℤ}
    (hi0 : 0 ≤ i) (hi : i < (P.N + P.M - 1 : ℕ)) :
    ofdmBasebandPulse P.N P.subcarrierSpacing P.symbolDuration P.guardInterval S
        ((i : ℝ) * P.samplingInterval) =
      ofdmSample P.N P.M S i :=
  ofdmBasebandPulse_sample P.hN P.hM P.hB P.samplingInterval_def P.symbolDuration_def
    P.subcarrierSpacing_def P.guardInterval_def S hi0 hi

/-- Discrete-time cyclic-prefix periodicity: the first `M - 1` samples of `ofdmSample N M S`
equal the last `M - 1` samples `[s_N, ..., s_{N + M - 2}]`. -/
theorem ofdmSample_cp_periodic {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (S : Fin N → ℂ) {r : ℤ}
    (hr0 : 0 ≤ r) (hr : r < ((M - 1 : ℕ) : ℤ)) :
    ofdmSample N M S r = ofdmSample N M S ((N : ℤ) + r) := by
  have hN : 1 ≤ N := le_trans hM hMN
  have hmem₁ : 0 ≤ r ∧ r < (N + (M - 1) : ℕ) := by
    refine ⟨hr0, ?_⟩
    have hlt : ((M - 1 : ℕ) : ℤ) ≤ ((N + (M - 1) : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left _ _
    exact lt_of_lt_of_le hr hlt
  have hmem₂ : 0 ≤ (N : ℤ) + r ∧ (N : ℤ) + r < (N + (M - 1) : ℕ) := by
    refine ⟨by positivity, ?_⟩
    rw [Nat.cast_add]
    linarith
  rw [ofdmSample_def, ofdmSampleWithCp_def, ofdmSample_def, ofdmSampleWithCp_def]
  simp only [hmem₁, hmem₂, and_self, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((N : ℤ) + r : ℤ) : ℂ) / (N : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ) +
          (k : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- The first `N` samples `[s_0, ..., s_{N - 1}]` of `ofdmSample N M S` coincide with the
normalized `N`-point inverse discrete Fourier transform of `S` on `ZMod N`. -/
theorem ofdmSample_eq_normIdft {N M : ℕ} [NeZero N] (S : Fin N → ℂ) (n : ZMod N) :
    ofdmSample N M S (n.val : ℤ) =
      normIdft N (fun k : ZMod N => S ⟨k.val, ZMod.val_lt k⟩) n := by
  have hmem : 0 ≤ (n.val : ℤ) ∧ (n.val : ℤ) < (N + (M - 1) : ℕ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_of_lt_of_le (ZMod.val_lt n) (Nat.le_add_right N _)⟩
  rw [ofdmSample_def, ofdmSampleWithCp_def, normIdft_apply, ZMod.invDFT_apply, smul_eq_mul]
  simp only [hmem, and_self, ↓reduceIte]
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt_ne : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos)).ne'
  have hsq : (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) = (N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN_nonneg, Complex.ofReal_natCast]
  have hpref : ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (Real.sqrt (N : ℝ) : ℂ) * (N : ℂ)⁻¹ := by
    rw [← hsq, mul_inv, mul_comm ((Real.sqrt (N : ℝ) : ℂ)⁻¹), ← mul_assoc,
      mul_inv_cancel₀ hsqrt_ne, one_mul]
  rw [hpref, mul_assoc]
  refine congr_arg ((Real.sqrt (N : ℝ) : ℂ) * ·) (congr_arg ((N : ℂ)⁻¹ * ·) ?_)
  let e : ZMod N ≃ Fin N :=
    { toFun := fun k => ⟨k.val, ZMod.val_lt k⟩
      invFun := fun k => (k.val : ZMod N)
      left_inv := fun k => ZMod.natCast_zmod_val k
      right_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt) }
  rw [← e.sum_comp (fun k : Fin N =>
    S k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((n.val : ℤ) : ℂ) / (N : ℂ)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hkn : (((k.val : ℤ) * (n.val : ℤ) : ℤ) : ZMod N) = k * n := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hkn, ZMod.stdAddChar_coe]
  dsimp [e]
  rw [mul_comm]
  refine congr_arg (· * S ⟨k.val, ZMod.val_lt k⟩) (congr_arg Complex.exp ?_)
  push_cast
  ring

end Papers.arxiv_1306_3604
