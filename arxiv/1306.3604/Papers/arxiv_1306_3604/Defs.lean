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

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Definitions for CP-Based OFDM SAR Imaging (`arXiv:1306.3604v2`)

Core definitions for the OFDM synthetic aperture radar (SAR) signal model, normalized
`N`-point discrete Fourier transforms on `ZMod N`, discrete-time linear convolution with
sufficient or insufficient cyclic prefix (CP), and circulant/Toeplitz channel operators
from Section II of Zhang and Xia (`arXiv:1306.3604v2`).
-/

public section

namespace Papers.arxiv_1306_3604

open scoped BigOperators
open Complex Real ZMod

/-! ### Radar Geometry and OFDM Waveform Parameters -/

/-- Radar and OFDM waveform parameters from Section II-A (`arXiv:1306.3604v2`).
`N` is the number of OFDM subcarriers (`N ≥ 1`), `M` is the number of range cells in the
swath (`M ≥ 1`), `B` is the signal bandwidth (`B > 0`), `c` is the speed of light (`c > 0`),
`fc` is the carrier frequency, `Hp` is the platform altitude, `vp` is the platform velocity,
`La` is the effective antenna length (`La > 0`), and `wavelength` is the radar wavelength. -/
structure SarOfdmParams where
  /-- Number of OFDM subcarriers. -/
  N : ℕ
  /-- Number of range cells in a swath. -/
  M : ℕ
  /-- Subcarrier count positivity. -/
  hN : 0 < N
  /-- Range cell count positivity. -/
  hM : 0 < M
  /-- Signal bandwidth in Hz. -/
  B : ℝ
  /-- Bandwidth positivity. -/
  hB : 0 < B
  /-- Propagation speed (speed of light) in m/s. -/
  c : ℝ
  /-- Speed positivity. -/
  hc : 0 < c
  /-- Carrier frequency in Hz. -/
  fc : ℝ
  /-- Platform altitude in meters. -/
  Hp : ℝ
  /-- Effective platform velocity in m/s. -/
  vp : ℝ
  /-- Effective antenna length in meters. -/
  La : ℝ
  /-- Antenna length positivity. -/
  hLa : 0 < La
  /-- Carrier wavelength in meters. -/
  wavelength : ℝ

namespace SarOfdmParams

/-- Sampling interval `T_s = 1 / B` (Section II-A, line 318). -/
@[expose] noncomputable def samplingInterval (P : SarOfdmParams) : ℝ := 1 / P.B

lemma samplingInterval_def (P : SarOfdmParams) : P.samplingInterval = 1 / P.B := rfl

/-- Useful OFDM symbol duration excluding CP, `T = N * T_s` (Section II-A, line 342). -/
@[expose] noncomputable def symbolDuration (P : SarOfdmParams) : ℝ :=
  (P.N : ℝ) * P.samplingInterval

lemma symbolDuration_def (P : SarOfdmParams) :
    P.symbolDuration = (P.N : ℝ) * P.samplingInterval := rfl

/-- Subcarrier frequency spacing `Δf = B / N` (Section II-A, eq. (1)). -/
@[expose] noncomputable def subcarrierSpacing (P : SarOfdmParams) : ℝ := P.B / (P.N : ℝ)

lemma subcarrierSpacing_def (P : SarOfdmParams) : P.subcarrierSpacing = P.B / (P.N : ℝ) := rfl

/-- Guard interval (cyclic prefix) duration `T_{GI} = (M - 1) * T_s` (line 341). -/
@[expose] noncomputable def guardInterval (P : SarOfdmParams) : ℝ :=
  ((P.M - 1 : ℕ) : ℝ) * P.samplingInterval

lemma guardInterval_def (P : SarOfdmParams) :
    P.guardInterval = ((P.M - 1 : ℕ) : ℝ) * P.samplingInterval := rfl

/-- Total OFDM pulse duration `T_o = T + T_{GI}` (Section II-A, line 342). -/
@[expose] noncomputable def pulseDuration (P : SarOfdmParams) : ℝ :=
  P.symbolDuration + P.guardInterval

lemma pulseDuration_def (P : SarOfdmParams) :
    P.pulseDuration = P.symbolDuration + P.guardInterval := rfl

/-- Slant-range resolution `ρ_r = c / (2 * B)` (Section II-A, line 319). -/
@[expose] noncomputable def rangeResolution (P : SarOfdmParams) : ℝ := P.c / (2 * P.B)

lemma rangeResolution_def (P : SarOfdmParams) : P.rangeResolution = P.c / (2 * P.B) := rfl

/-- Swath width `R_w = M * ρ_r` (Section II-A, line 320). -/
@[expose] noncomputable def swathWidth (P : SarOfdmParams) : ℝ := (P.M : ℝ) * P.rangeResolution

lemma swathWidth_def (P : SarOfdmParams) : P.swathWidth = (P.M : ℝ) * P.rangeResolution := rfl

/-- Azimuth beamwidth `β_{bw} = 0.866 * λ / L_a` (Section II-A, line 290). -/
@[expose] noncomputable def azimuthBeamwidth (P : SarOfdmParams) : ℝ :=
  0.866 * P.wavelength / P.La

lemma azimuthBeamwidth_def (P : SarOfdmParams) :
    P.azimuthBeamwidth = 0.866 * P.wavelength / P.La := rfl

/-- `k`-th subcarrier frequency `f_k = f_c + k * Δf` (Section II-A, line 264). -/
@[expose] noncomputable def subcarrierFreq (P : SarOfdmParams) (k : ℕ) : ℝ :=
  P.fc + (k : ℝ) * P.subcarrierSpacing

lemma subcarrierFreq_def (P : SarOfdmParams) (k : ℕ) :
    P.subcarrierFreq k = P.fc + (k : ℝ) * P.subcarrierSpacing := rfl

/-- Closest-approach slant range `R̄_m = √(x_m^2 + H_p^2)` (Section II-A, line 300). -/
@[expose] noncomputable def closestRange (P : SarOfdmParams) (xm : ℝ) : ℝ :=
  Real.sqrt (xm ^ 2 + P.Hp ^ 2)

lemma closestRange_def (P : SarOfdmParams) (xm : ℝ) :
    P.closestRange xm = Real.sqrt (xm ^ 2 + P.Hp ^ 2) := rfl

/-- Instantaneous slant range `R_m(η) = √(R̄_m^2 + (y_m - y_p(η))^2)` (eq. (4)). -/
@[expose] noncomputable def slantRange (Rbar ym yp : ℝ) : ℝ :=
  Real.sqrt (Rbar ^ 2 + (ym - yp) ^ 2)

lemma slantRange_def (Rbar ym yp : ℝ) :
    slantRange Rbar ym yp = Real.sqrt (Rbar ^ 2 + (ym - yp) ^ 2) := rfl

/-- Broadside instantaneous slant range `R_m(η) = √(R̄_m^2 + v_p^2 * η^2)` (eq. (4)). -/
@[expose] noncomputable def broadsideSlantRange (P : SarOfdmParams) (Rbar eta : ℝ) : ℝ :=
  Real.sqrt (Rbar ^ 2 + P.vp ^ 2 * eta ^ 2)

lemma broadsideSlantRange_def (P : SarOfdmParams) (Rbar eta : ℝ) :
    P.broadsideSlantRange Rbar eta = Real.sqrt (Rbar ^ 2 + P.vp ^ 2 * eta ^ 2) := rfl

/-- Valid PRI condition `T_{PRI} > 2 * R_w / c + T_o` (Section II-A, eq. (5a)). -/
@[expose] def ValidPri (P : SarOfdmParams) (Tpri : ℝ) : Prop :=
  2 * P.swathWidth / P.c + P.pulseDuration < Tpri

lemma validPri_def (P : SarOfdmParams) (Tpri : ℝ) :
    P.ValidPri Tpri ↔ 2 * P.swathWidth / P.c + P.pulseDuration < Tpri := by
  change (2 * P.swathWidth / P.c + P.pulseDuration < Tpri) ↔ _
  rfl

end SarOfdmParams

/-! ### Continuous-Time Baseband and Passband OFDM SAR Signals -/

/-- One-way azimuth antenna pattern `p_a(θ) = sinc(0.886 * θ / β_{bw})` (line 287). -/
@[expose] noncomputable def azimuthPattern (betabw theta : ℝ) : ℝ :=
  Real.sinc (0.886 * theta / betabw)

lemma azimuthPattern_def (betabw theta : ℝ) :
    azimuthPattern betabw theta = Real.sinc (0.886 * theta / betabw) := rfl

/-- Two-way azimuth envelope `ε_a(η) = p_a(θ(η))^2` (Section II-A, line 285). -/
@[expose] noncomputable def azimuthEnvelope (betabw theta : ℝ) : ℝ :=
  (azimuthPattern betabw theta) ^ 2

lemma azimuthEnvelope_def (betabw theta : ℝ) :
    azimuthEnvelope betabw theta = (azimuthPattern betabw theta) ^ 2 := rfl

/-- Complex baseband OFDM pulse `s(t)` with guard interval `[0, T + T_{GI}]` (eq. (1)).
Returns `0` outside `[0, T + T_{GI}]`. -/
@[expose] noncomputable def ofdmBasebandPulse (N : ℕ) (df T Tgi : ℝ) (S : Fin N → ℂ) (t : ℝ) :
    ℂ :=
  if 0 ≤ t ∧ t ≤ T + Tgi then
    ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
      ∑ k : Fin N, S k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (df : ℂ) * (t : ℂ))
  else
    0

lemma ofdmBasebandPulse_def (N : ℕ) (df T Tgi : ℝ) (S : Fin N → ℂ) (t : ℝ) :
    ofdmBasebandPulse N df T Tgi S t =
      if 0 ≤ t ∧ t ≤ T + Tgi then
        ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
          ∑ k : Fin N, S k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (df : ℂ) * (t : ℂ))
      else
        0 := rfl

/-- Transmitted real passband OFDM signal `s_1(t)` (Section II-A, eq. (2)). -/
@[expose] noncomputable def ofdmPassbandPulse (N : ℕ) (fc df T Tgi : ℝ) (S : Fin N → ℂ)
    (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ T + Tgi then
    (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
      ∑ k : Fin N, S k *
        Complex.exp (2 * Real.pi * Complex.I * ((fc + (k : ℝ) * df : ℝ) : ℂ) * (t : ℂ))).re
  else
    0

lemma ofdmPassbandPulse_def (N : ℕ) (fc df T Tgi : ℝ) (S : Fin N → ℂ) (t : ℝ) :
    ofdmPassbandPulse N fc df T Tgi S t =
      if 0 ≤ t ∧ t ≤ T + Tgi then
        (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
          ∑ k : Fin N, S k *
            Complex.exp (2 * Real.pi * Complex.I * ((fc + (k : ℝ) * df : ℝ) : ℂ) * (t : ℂ))).re
      else
        0 := rfl

/-- Baseband demodulated return `u_m(t, η)` from the `m`-th range cell (eq. (3)). -/
@[expose] noncomputable def rangeCellEcho (N : ℕ) (fc c T Tgi : ℝ) (S : Fin N → ℂ)
    (gm epsa Rm w : ℂ) (t : ℝ) : ℂ :=
  let tau : ℝ := 2 * Rm.re / c
  if tau ≤ t ∧ t ≤ tau + T + Tgi then
    gm * epsa * Complex.exp (-4 * Real.pi * Complex.I * (fc : ℂ) * Rm / (c : ℂ)) *
      (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
        ∑ k : Fin N, S k *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((t - tau : ℝ) : ℂ) / (T : ℂ))) + w
  else
    w

lemma rangeCellEcho_def (N : ℕ) (fc c T Tgi : ℝ) (S : Fin N → ℂ)
    (gm epsa Rm w : ℂ) (t : ℝ) :
    rangeCellEcho N fc c T Tgi S gm epsa Rm w t =
      let tau : ℝ := 2 * Rm.re / c
      if tau ≤ t ∧ t ≤ tau + T + Tgi then
        gm * epsa * Complex.exp (-4 * Real.pi * Complex.I * (fc : ℂ) * Rm / (c : ℂ)) *
          (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
            ∑ k : Fin N, S k *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((t - tau : ℝ) : ℂ) / (T : ℂ))) + w
      else
        w := rfl

/-! ### Normalized `N`-Point DFT and IDFT on `ZMod N` -/

/-- Normalized `N`-point discrete Fourier transform
`X_k = (1 / √N) ∑_{n : ZMod N} x_n exp(-j 2π k n / N)` (cf. eq. (14)). -/
@[expose] noncomputable def normDft (N : ℕ) [NeZero N] (x : ZMod N → ℂ) : ZMod N → ℂ :=
  fun k => ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (ZMod.dft x k)

lemma normDft_def (N : ℕ) [NeZero N] (x : ZMod N → ℂ) :
    normDft N x = fun k => ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (ZMod.dft x k) :=
  rfl

@[simp]
lemma normDft_apply (N : ℕ) [NeZero N] (x : ZMod N → ℂ) (k : ZMod N) :
    normDft N x k = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (ZMod.dft x k) :=
  rfl

/-- Normalized `N`-point inverse discrete Fourier transform
`x_n = (1 / √N) ∑_{k : ZMod N} X_k exp(j 2π k n / N)` (cf. eqs. (9), (18)). -/
@[expose] noncomputable def normIdft (N : ℕ) [NeZero N] (X : ZMod N → ℂ) : ZMod N → ℂ :=
  fun n => (Real.sqrt (N : ℝ) : ℂ) * (ZMod.dft.symm X n)

lemma normIdft_def (N : ℕ) [NeZero N] (X : ZMod N → ℂ) :
    normIdft N X = fun n => (Real.sqrt (N : ℝ) : ℂ) * (ZMod.dft.symm X n) :=
  rfl

@[simp]
lemma normIdft_apply (N : ℕ) [NeZero N] (X : ZMod N → ℂ) (n : ZMod N) :
    normIdft N X n = (Real.sqrt (N : ℝ) : ℂ) * (ZMod.dft.symm X n) :=
  rfl

/-! ### Discrete-Time CP-OFDM Sequence, Convolution, and Circulant Channel -/

/-- Discrete-time transmitted OFDM sequence `s_i` with cyclic prefix of length `L`
(`L = M - 1` in the sufficient-CP case eq. (9), or `L = M̄` in Section II-D):
`s_i = (1 / √N) ∑_{k=0}^{N-1} S_k exp(j 2π k i / N)` for `0 ≤ i < N + L`, and `0` otherwise. -/
@[expose] noncomputable def ofdmSampleWithCp (N L : ℕ) (S : Fin N → ℂ) (i : ℤ) : ℂ :=
  if 0 ≤ i ∧ i < (N + L : ℕ) then
    ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
      ∑ k : Fin N, S k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ))
  else
    0

lemma ofdmSampleWithCp_def (N L : ℕ) (S : Fin N → ℂ) (i : ℤ) :
    ofdmSampleWithCp N L S i =
      if 0 ≤ i ∧ i < (N + L : ℕ) then
        ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
          ∑ k : Fin N, S k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ))
      else
        0 :=
  rfl

/-- Sufficient-CP discrete OFDM sample `s_i` with CP length `M - 1` (eq. (9)). -/
@[expose] noncomputable def ofdmSample (N M : ℕ) (S : Fin N → ℂ) (i : ℤ) : ℂ :=
  ofdmSampleWithCp N (M - 1) S i

lemma ofdmSample_def (N M : ℕ) (S : Fin N → ℂ) (i : ℤ) :
    ofdmSample N M S i = ofdmSampleWithCp N (M - 1) S i :=
  rfl

/-- Weighting RCS coefficient `d_m = g_m * ε_a(η) * exp(-j 4π f_c R_m(η) / c)` (eq. (8)). -/
@[expose] noncomputable def effectiveRcs (fc c : ℝ) (gm epsa Rm : ℂ) : ℂ :=
  gm * epsa * Complex.exp (-4 * Real.pi * Complex.I * (fc : ℂ) * Rm / (c : ℂ))

lemma effectiveRcs_def (fc c : ℝ) (gm epsa Rm : ℂ) :
    effectiveRcs fc c gm epsa Rm =
      gm * epsa * Complex.exp (-4 * Real.pi * Complex.I * (fc : ℂ) * Rm / (c : ℂ)) := rfl

/-- Discrete-time linear convolution received sample
`u_i = ∑_{m=0}^{M-1} d_m s_{i - m} + w_i` (eq. (7)). -/
@[expose] noncomputable def receivedSample (M : ℕ) (d : Fin M → ℂ) (s w : ℤ → ℂ) (i : ℤ) : ℂ :=
  (∑ m : Fin M, d m * s (i - (m : ℤ))) + w i

lemma receivedSample_def (M : ℕ) (d : Fin M → ℂ) (s w : ℤ → ℂ) (i : ℤ) :
    receivedSample M d s w i = (∑ m : Fin M, d m * s (i - (m : ℤ))) + w i :=
  rfl

/-- Truncated `N`-sample received vector `u = [u_{M-1}, ..., u_{N+M-2}]^T` indexed by
`ZMod N` (eq. (10)). -/
@[expose] def truncateReceive (N M : ℕ) (u : ℤ → ℂ) : ZMod N → ℂ :=
  fun r => u ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ))

@[simp]
lemma truncateReceive_apply (N M : ℕ) (u : ℤ → ℂ) (r : ZMod N) :
    truncateReceive N M u r = u ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ)) :=
  rfl

/-- Cyclically shifted `N`-sample OFDM block `s' = [s_{M-1}, ..., s_{N+M-2}]^T` indexed by
`ZMod N` (eq. (12)). -/
@[expose] def shiftedOfdmBlock (N M : ℕ) (s : ℤ → ℂ) : ZMod N → ℂ :=
  fun c => s ((c.val : ℤ) + ((M - 1 : ℕ) : ℤ))

@[simp]
lemma shiftedOfdmBlock_apply (N M : ℕ) (s : ℤ → ℂ) (c : ZMod N) :
    shiftedOfdmBlock N M s c = s ((c.val : ℤ) + ((M - 1 : ℕ) : ℤ)) :=
  rfl

/-- Zero-padded RCS coefficient vector `γ = [d_0, ..., d_{M-1}, 0, ..., 0]^T` on `ZMod N`
(eq. (17)). -/
@[expose] def zeroPaddedRcs (N M : ℕ) (d : Fin M → ℂ) : ZMod N → ℂ :=
  fun n => if h : n.val < M then d ⟨n.val, h⟩ else 0

@[simp]
lemma zeroPaddedRcs_apply (N M : ℕ) (d : Fin M → ℂ) (n : ZMod N) :
    zeroPaddedRcs N M d n = if h : n.val < M then d ⟨n.val, h⟩ else 0 :=
  rfl

/-- `N × N` circulant channel matrix `H = circulant(γ)` on `ZMod N` (eq. (13)). -/
@[expose] def channelCirculant (N M : ℕ) (d : Fin M → ℂ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.circulant (zeroPaddedRcs N M d)

lemma channelCirculant_def (N M : ℕ) (d : Fin M → ℂ) :
    channelCirculant N M d = Matrix.circulant (zeroPaddedRcs N M d) :=
  rfl

@[simp]
lemma channelCirculant_apply (N M : ℕ) (d : Fin M → ℂ) (r c : ZMod N) :
    channelCirculant N M d r c = zeroPaddedRcs N M d (r - c) :=
  rfl

/-- Frequency-domain channel response `D_k = ∑_{m=0}^{M-1} d_m exp(-j 2π m k / N)` (eq. (16)). -/
@[expose] noncomputable def freqChannelResponse (N M : ℕ) (d : Fin M → ℂ) (k : ℕ) : ℂ :=
  ∑ m : Fin M, d m * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (N : ℂ))

lemma freqChannelResponse_def (N M : ℕ) (d : Fin M → ℂ) (k : ℕ) :
    freqChannelResponse N M d k =
      ∑ m : Fin M, d m * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (N : ℂ)) :=
  rfl

/-- Frequency-domain zero-forcing estimate `D̂_k = U_k / S'_k` (eq. (16)). -/
@[expose] noncomputable def freqChannelEstimate (N : ℕ) (U S' : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  U k / S' k

@[simp]
lemma freqChannelEstimate_apply (N : ℕ) (U S' : ZMod N → ℂ) (k : ZMod N) :
    freqChannelEstimate N U S' k = U k / S' k :=
  rfl

/-- Range-compressed RCS estimate `d̂ = normIdft(D̂)` (eq. (18)). -/
@[expose] noncomputable def rangeCompressedRcs (N : ℕ) [NeZero N] (U S' : ZMod N → ℂ) :
    ZMod N → ℂ :=
  normIdft N (freqChannelEstimate N U S')

lemma rangeCompressedRcs_def (N : ℕ) [NeZero N] (U S' : ZMod N → ℂ) :
    rangeCompressedRcs N U S' = normIdft N (freqChannelEstimate N U S') :=
  rfl

@[simp]
lemma rangeCompressedRcs_apply (N : ℕ) [NeZero N] (U S' : ZMod N → ℂ) (m : ZMod N) :
    rangeCompressedRcs N U S' m = normIdft N (freqChannelEstimate N U S') m :=
  rfl

end Papers.arxiv_1306_3604
