module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xian Zhang, Xiang-Gen Xia, Lingjiang
   Kong, "IRCI Free Range Reconstruction for SAR Imaging with Arbitrary Length OFDM Pulse",
   arXiv:1312.2267 (v1), https://arxiv.org/abs/1312.2267, DOI:
   https://doi.org/10.1109/TSP.2014.2339796. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1312_2267.SignalModel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Post-Compression SNR Optimality and Swath-Independent SINR Bounds

Formalizes Section III.B (eqs. (18)–(28)) of Zhang, Xia, and Kong (`arXiv:1312.2267v1`), covering
frequency-domain noise enhancement during zero-forcing OFDM range compression, Cauchy–Schwarz
optimality of constant-modulus subcarrier weights (`\xi \in (0, 1]`), LFM autocorrelation and
inter-range-cell interference (IRCI) SINR, and swath-independent SINR lower bounds for
arbitrary-length OFDM SAR imaging.

## Main declarations

* `Papers.«arxiv-1312.2267».noiseEnhancementSum`,
  `Papers.«arxiv-1312.2267».reconstructedNoiseVariance`,
  `Papers.«arxiv-1312.2267».rangeReconstructionNoiseMatrix`: noise enhancement factor
  `\sum_{i=0}^{N-1} |S_i|^{-2}`, post-IFFT noise variance, and linear noise-transfer operator
  `Fᴴ \mathrm{diag}(S'^{-1}) F`, with row-energy identity
  `rangeReconstructionNoiseMatrix_row_energy`.
* `Papers.«arxiv-1312.2267».ofdmRangeSNR`, `Papers.«arxiv-1312.2267».maxRangeSNR`,
  `Papers.«arxiv-1312.2267».preCompressionSNR`, `Papers.«arxiv-1312.2267».snrDegradationFactor`:
  post-compression range-cell SNR (`\mathrm{SNR}_m`), maximal SNR (`\mathrm{SNR}_{\max}`),
  pre-compression SNR (`\overline{\mathrm{SNR}}_m`), and SNR degradation factor `\xi`.
* `Papers.«arxiv-1312.2267».inv_normSq_sum_ge_sq`,
  `Papers.«arxiv-1312.2267».snrDegradationFactor_le_one`,
  `Papers.«arxiv-1312.2267».snrDegradationFactor_eq_one_iff`,
  `Papers.«arxiv-1312.2267».ofdmRangeSNR_le_max`: Cauchy–Schwarz lower bound
  `\sum |S_i|^{-2} \ge N^2`, proving `\xi \in (0, 1]` with equality if and only if
  `|S_i| = 1 / \sqrt{N}` for all `i`.
* `Papers.«arxiv-1312.2267».lfmAutocorrelation`, `Papers.«arxiv-1312.2267».lfmInterference`,
  `Papers.«arxiv-1312.2267».lfmRangeSINR`, `Papers.«arxiv-1312.2267».lfmMeanInterferencePower`,
  `Papers.«arxiv-1312.2267».lfmMeanSINR`, `Papers.«arxiv-1312.2267».ofdmMeanSINR`: LFM
  sidelobe interference and mean SINR vs. IRCI-free OFDM mean SINR.
* `Papers.«arxiv-1312.2267».noiseEnhancementSum_lt_of_minModulus`,
  `Papers.«arxiv-1312.2267».ofdmRangeSNR_gt_of_minModulus`,
  `Papers.«arxiv-1312.2267».ofdmMeanSINR_gt_of_minModulus`: strict swath-independent lower bounds
  in terms of a positive subcarrier modulus floor `S_{\min}`.

## Source correspondence

* Noise power propagation through FFT, frequency-domain equalization, and IFFT (`paper.tex`,
  Section III.B, lines 484–509).
* Post-compression SNR, maximal SNR, and SNR degradation factor (`paper.tex`, eqs. (18)–(20)).
* Cauchy–Schwarz optimality of constant-modulus subcarrier weights (`paper.tex`, Section III.B,
  lines 510–537).
* Pre-compression SNR, LFM autocorrelation, IRCI interference, and LFM vs. OFDM SINR bounds
  (`paper.tex`, eqs. (21)–(28)).
-/

@[expose] public section

namespace Papers.arxiv_1312_2267

open Complex Finset Matrix

section NoiseEnhancement

/-- Frequency-domain noise enhancement factor `\sum_{i=0}^{N-1} |S_i|^{-2}` induced by
zero-forcing equalization across `N` OFDM subcarriers. -/
noncomputable def noiseEnhancementSum {N : ℕ} (S : Fin N → ℂ) : ℝ :=
  ∑ i : Fin N, (‖S i‖ ^ 2)⁻¹

theorem noiseEnhancementSum_def {N : ℕ} (S : Fin N → ℂ) :
    noiseEnhancementSum S = ∑ i : Fin N, (‖S i‖ ^ 2)⁻¹ :=
  rfl

/-- `noiseEnhancementSum S` is always nonnegative. -/
theorem noiseEnhancementSum_nonneg {N : ℕ} (S : Fin N → ℂ) :
    0 ≤ noiseEnhancementSum S := by
  rw [noiseEnhancementSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- When `N ≥ 1` and every subcarrier weight `S i` is nonzero, `noiseEnhancementSum S` is
strictly positive. -/
theorem noiseEnhancementSum_pos {N : ℕ} [NeZero N] {S : Fin N → ℂ} (hS : ∀ i : Fin N, S i ≠ 0) :
    0 < noiseEnhancementSum S := by
  rw [noiseEnhancementSum_def]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hi : 0 < ‖S i‖ := norm_pos_iff.mpr (hS i)
  positivity

/-- When `N ≥ 1` and every subcarrier weight `S i` is nonzero, `noiseEnhancementSum S ≠ 0`. -/
theorem noiseEnhancementSum_ne_zero {N : ℕ} [NeZero N] {S : Fin N → ℂ}
    (hS : ∀ i : Fin N, S i ≠ 0) :
    noiseEnhancementSum S ≠ 0 :=
  (noiseEnhancementSum_pos hS).ne'

/-- Post-IFFT reconstructed noise variance
`\frac{\sigma^2}{N} \sum_{i=0}^{N-1} |S_i|^{-2}` for input white noise variance `\sigma^2`. -/
noncomputable def reconstructedNoiseVariance {N : ℕ} (S : Fin N → ℂ) (sigmaSq : ℝ) : ℝ :=
  (sigmaSq / N) * noiseEnhancementSum S

theorem reconstructedNoiseVariance_def {N : ℕ} (S : Fin N → ℂ) (sigmaSq : ℝ) :
    reconstructedNoiseVariance S sigmaSq = (sigmaSq / N) * noiseEnhancementSum S :=
  rfl

/-- Linear range-reconstruction noise-transfer matrix
`Fᴴ \mathrm{diag}(S'^{-1}) F`, mapping the time-domain noise vector `w` to `\hat{w}'`. -/
noncomputable def rangeReconstructionNoiseMatrix {N : ℕ} (S' : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (dftMatrix N)ᴴ * Matrix.diagonal (fun i ↦ (S' i)⁻¹) * dftMatrix N

theorem rangeReconstructionNoiseMatrix_def {N : ℕ} (S' : Fin N → ℂ) :
    rangeReconstructionNoiseMatrix S' =
      (dftMatrix N)ᴴ * Matrix.diagonal (fun i ↦ (S' i)⁻¹) * dftMatrix N :=
  rfl

private theorem complex_mul_star_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem dftMatrix_entry_norm_sq (N : ℕ) (k m : Fin N) :
    ‖dftMatrix N k m‖ ^ 2 = (N : ℝ)⁻¹ := by
  rw [dftMatrix_apply, norm_mul]
  have hexp :
      -2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ) =
        (((-2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg N), inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Row-energy identity for the range-reconstruction noise matrix: when `|S'_i| = |S_i|` and
`S_i ≠ 0` for all `i`, each row `m` of `Fᴴ \mathrm{diag}(S'^{-1}) F` has squared Euclidean
norm `N^{-1} \sum_{i=0}^{N-1} |S_i|^{-2}`, so white noise of variance `\sigma^2` transforms into
noise of variance `(\sigma^2 / N) \sum_{i=0}^{N-1} |S_i|^{-2}`. -/
theorem rangeReconstructionNoiseMatrix_row_energy {N : ℕ} [NeZero N]
    {S S' : Fin N → ℂ} (hmod : ∀ i : Fin N, ‖S' i‖ = ‖S i‖)
    (hS : ∀ i : Fin N, S i ≠ 0) (m : Fin N) :
    ∑ n : Fin N, ‖rangeReconstructionNoiseMatrix S' m n‖ ^ 2 =
      (N : ℝ)⁻¹ * noiseEnhancementSum S := by
  set F : Matrix (Fin N) (Fin N) ℂ := dftMatrix N
  set D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i ↦ (S' i)⁻¹)
  set A : Matrix (Fin N) (Fin N) ℂ := rangeReconstructionNoiseMatrix S'
  have hA_eq : A = Fᴴ * D * F := rangeReconstructionNoiseMatrix_def S'
  have hFF : F * Fᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin N))).mpr
      (Matrix.dftMatrix_conjTranspose_mul_self N)
  have hAH : Aᴴ = Fᴴ * Dᴴ * F := by
    rw [hA_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hAAH : A * Aᴴ = Fᴴ * ((D * Dᴴ) * F) := by
    calc
      A * Aᴴ = (Fᴴ * D * F) * Aᴴ := by rw [hA_eq]
      _ = (Fᴴ * D * F) * (Fᴴ * Dᴴ * F) := by rw [hAH]
      _ = Fᴴ * (D * ((F * Fᴴ) * (Dᴴ * F))) := by simp only [Matrix.mul_assoc]
      _ = Fᴴ * ((D * Dᴴ) * F) := by rw [hFF, Matrix.one_mul, Matrix.mul_assoc]
  have hDDH : D * Dᴴ = Matrix.diagonal (fun i ↦ ((‖S i‖ ^ 2)⁻¹ : ℂ)) := by
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    have hSi : ‖S i‖ ≠ 0 := norm_ne_zero_iff.mpr (hS i)
    rw [Pi.star_apply, complex_mul_star_eq_norm_sq, norm_inv, inv_pow, hmod i]
    push_cast
    rfl
  have hlhs : ((A * Aᴴ) m m).re = ∑ n : Fin N, ‖A m n‖ ^ 2 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, complex_mul_star_eq_norm_sq]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  have hrhs : ((Fᴴ * ((D * Dᴴ) * F)) m m).re = (N : ℝ)⁻¹ * noiseEnhancementSum S := by
    rw [hDDH, Matrix.mul_apply]
    have hsum :
        (∑ k : Fin N, Fᴴ m k * (Matrix.diagonal (fun i ↦ ((‖S i‖ ^ 2)⁻¹ : ℂ)) * F) k m) =
          ∑ k : Fin N, (((N : ℝ)⁻¹ * (‖S k‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
      have hcomm :
          star (F k m) * (((‖S k‖ ^ 2)⁻¹ : ℂ) * F k m) =
            (F k m * star (F k m)) * ((‖S k‖ ^ 2)⁻¹ : ℂ) := by
        ring
      rw [hcomm, complex_mul_star_eq_norm_sq, dftMatrix_entry_norm_sq]
      push_cast
      rfl
    rw [hsum, ← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.mul_sum, noiseEnhancementSum_def]
  have hentry := congrArg Complex.re (congrFun (congrFun hAAH m) m)
  rw [hlhs, hrhs] at hentry
  exact hentry

end NoiseEnhancement

section SNROptimality

/-- Post-compression SNR of the `m`-th range cell:
`\mathrm{SNR}_m = \frac{N^2 |d_m|^2}{\sigma^2 \sum_{i=0}^{N-1} |S_i|^{-2}}`. -/
noncomputable def ofdmRangeSNR {N : ℕ} (S : Fin N → ℂ) (d_m : ℂ) (sigmaSq : ℝ) : ℝ :=
  ((N : ℝ) ^ 2 * ‖d_m‖ ^ 2) / (sigmaSq * noiseEnhancementSum S)

theorem ofdmRangeSNR_def {N : ℕ} (S : Fin N → ℂ) (d_m : ℂ) (sigmaSq : ℝ) :
    ofdmRangeSNR S d_m sigmaSq =
      ((N : ℝ) ^ 2 * ‖d_m‖ ^ 2) / (sigmaSq * noiseEnhancementSum S) :=
  rfl

/-- Maximal post-compression SNR `\mathrm{SNR}_{\max} = |d_m|^2 / \sigma^2`, achieved when the
subcarrier weights have constant modulus `|S_i| = 1 / \sqrt{N}`. -/
noncomputable def maxRangeSNR (d_m : ℂ) (sigmaSq : ℝ) : ℝ :=
  ‖d_m‖ ^ 2 / sigmaSq

theorem maxRangeSNR_def (d_m : ℂ) (sigmaSq : ℝ) :
    maxRangeSNR d_m sigmaSq = ‖d_m‖ ^ 2 / sigmaSq :=
  rfl

/-- Pre-compression SNR `\overline{\mathrm{SNR}}_m = \frac{|d_m|^2}{N_t \sigma^2}` of the `m`-th
range cell for active transmitted pulse length `N_t`. -/
noncomputable def preCompressionSNR (N_t : ℕ) (d_m : ℂ) (sigmaSq : ℝ) : ℝ :=
  ‖d_m‖ ^ 2 / ((N_t : ℝ) * sigmaSq)

theorem preCompressionSNR_def (N_t : ℕ) (d_m : ℂ) (sigmaSq : ℝ) :
    preCompressionSNR N_t d_m sigmaSq = ‖d_m‖ ^ 2 / ((N_t : ℝ) * sigmaSq) :=
  rfl

/-- SNR degradation factor `\xi = \frac{N^2}{\sum_{i=0}^{N-1} |S_i|^{-2}}`. -/
noncomputable def snrDegradationFactor {N : ℕ} (S : Fin N → ℂ) : ℝ :=
  (N : ℝ) ^ 2 / noiseEnhancementSum S

theorem snrDegradationFactor_def {N : ℕ} (S : Fin N → ℂ) :
    snrDegradationFactor S = (N : ℝ) ^ 2 / noiseEnhancementSum S :=
  rfl

/-- `ofdmRangeSNR` equals the product of the SNR degradation factor `\xi` and the maximal
post-compression SNR `\mathrm{SNR}_{\max}`. -/
theorem ofdmRangeSNR_eq_snrDegradationFactor_mul_max {N : ℕ} (S : Fin N → ℂ)
    (d_m : ℂ) (sigmaSq : ℝ) :
    ofdmRangeSNR S d_m sigmaSq = snrDegradationFactor S * maxRangeSNR d_m sigmaSq := by
  rw [ofdmRangeSNR_def, snrDegradationFactor_def, maxRangeSNR_def, div_mul_div_comm,
    mul_comm sigmaSq]

/-- Expressing `ofdmRangeSNR` directly as the ratio of post-IFFT signal power `N |d_m|^2` to
reconstructed noise variance `(\sigma^2 / N) \sum_{i=0}^{N-1} |S_i|^{-2}`. -/
theorem ofdmRangeSNR_eq_signalPower_div_reconstructedNoiseVariance {N : ℕ} [NeZero N]
    (S : Fin N → ℂ) (d_m : ℂ) (sigmaSq : ℝ) :
    ((N : ℝ) * ‖d_m‖ ^ 2) / reconstructedNoiseVariance S sigmaSq =
      ofdmRangeSNR S d_m sigmaSq := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [reconstructedNoiseVariance_def, ofdmRangeSNR_def]
  field_simp [hN]

/-- Maximal post-compression SNR achieves coherent processing gain `N_t` over the
pre-compression SNR: `\mathrm{SNR}_{\max} = N_t \overline{\mathrm{SNR}}_m`. -/
theorem maxRangeSNR_eq_mul_preCompressionSNR {N_t : ℕ} (hNt : 0 < N_t)
    (d_m : ℂ) (sigmaSq : ℝ) :
    maxRangeSNR d_m sigmaSq = (N_t : ℝ) * preCompressionSNR N_t d_m sigmaSq := by
  have hNt' : (N_t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNt.ne'
  rw [maxRangeSNR_def, preCompressionSNR_def]
  field_simp [hNt']

/-- Cauchy–Schwarz / Sedrakyan lower bound on the frequency-domain noise enhancement sum: under
`\sum_{i=0}^{N-1} |S_i|^2 = 1` with `S_i ≠ 0`, `\sum_{i=0}^{N-1} |S_i|^{-2} \ge N^2`. -/
theorem inv_normSq_sum_ge_sq {N : ℕ} {S : Fin N → ℂ}
    (hnorm : ∑ i : Fin N, ‖S i‖ ^ 2 = 1) (hS : ∀ i : Fin N, S i ≠ 0) :
    (N : ℝ) ^ 2 ≤ noiseEnhancementSum S := by
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 < ‖S i‖ ^ 2 := fun i _ ↦ by
    have hi : 0 < ‖S i‖ := norm_pos_iff.mpr (hS i)
    positivity
  have hsed := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset (Fin N))
    (fun _ : Fin N ↦ (1 : ℝ)) hg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_pow, one_div] at hsed
  rw [hnorm, div_one] at hsed
  exact hsed

/-- The SNR degradation factor `\xi` is strictly positive whenever `N ≥ 1` and all `S_i ≠ 0`. -/
theorem snrDegradationFactor_pos {N : ℕ} [NeZero N] {S : Fin N → ℂ}
    (hS : ∀ i : Fin N, S i ≠ 0) :
    0 < snrDegradationFactor S := by
  rw [snrDegradationFactor_def]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  exact div_pos (sq_pos_of_pos hN) (noiseEnhancementSum_pos hS)

/-- Under the unit-energy constraint `\sum_{i=0}^{N-1} |S_i|^2 = 1`, the SNR degradation factor
satisfies `\xi \le 1`. -/
theorem snrDegradationFactor_le_one {N : ℕ} [NeZero N] {S : Fin N → ℂ}
    (hnorm : ∑ i : Fin N, ‖S i‖ ^ 2 = 1) (hS : ∀ i : Fin N, S i ≠ 0) :
    snrDegradationFactor S ≤ 1 := by
  rw [snrDegradationFactor_def]
  exact div_le_one_of_le₀ (inv_normSq_sum_ge_sq hnorm hS) (noiseEnhancementSum_pos hS).le

/-- Combined range bound `\xi \in (0, 1]` under `\sum_{i=0}^{N-1} |S_i|^2 = 1` and `S_i ≠ 0`. -/
theorem snrDegradationFactor_mem_Ioc {N : ℕ} [NeZero N] {S : Fin N → ℂ}
    (hnorm : ∑ i : Fin N, ‖S i‖ ^ 2 = 1) (hS : ∀ i : Fin N, S i ≠ 0) :
    snrDegradationFactor S ∈ Set.Ioc 0 1 :=
  ⟨snrDegradationFactor_pos hS, snrDegradationFactor_le_one hnorm hS⟩

/-- Equality characterization for SNR optimality: under `\sum_{i=0}^{N-1} |S_i|^2 = 1` and
`S_i ≠ 0`, `\xi = 1` if and only if every subcarrier has constant modulus
`|S_i| = 1 / \sqrt{N}`. -/
theorem snrDegradationFactor_eq_one_iff {N : ℕ} [NeZero N] {S : Fin N → ℂ}
    (hnorm : ∑ i : Fin N, ‖S i‖ ^ 2 = 1) (hS : ∀ i : Fin N, S i ≠ 0) :
    snrDegradationFactor S = 1 ↔ ∀ i : Fin N, ‖S i‖ = (Real.sqrt N)⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hden_ne : noiseEnhancementSum S ≠ 0 := noiseEnhancementSum_ne_zero hS
  constructor
  · intro hxi
    rw [snrDegradationFactor_def, div_eq_one_iff_eq hden_ne] at hxi
    have hsum_sq :
        ∑ i : Fin N, (‖S i‖ ^ 2 - (N : ℝ)⁻¹) ^ 2 * (‖S i‖ ^ 2)⁻¹ = 0 := by
      have hterm :
          ∀ i ∈ (Finset.univ : Finset (Fin N)),
            (‖S i‖ ^ 2 - (N : ℝ)⁻¹) ^ 2 * (‖S i‖ ^ 2)⁻¹ =
              ‖S i‖ ^ 2 - 2 * (N : ℝ)⁻¹ + ((N : ℝ)⁻¹) ^ 2 * (‖S i‖ ^ 2)⁻¹ := by
        intro i _
        have hi : ‖S i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hS i))
        have hmul : ‖S i‖ ^ 2 * (‖S i‖ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hi
        calc
          (‖S i‖ ^ 2 - (N : ℝ)⁻¹) ^ 2 * (‖S i‖ ^ 2)⁻¹
              = (‖S i‖ ^ 2 * (‖S i‖ ^ 2)⁻¹) * ‖S i‖ ^ 2 -
                  2 * (N : ℝ)⁻¹ * (‖S i‖ ^ 2 * (‖S i‖ ^ 2)⁻¹) +
                  ((N : ℝ)⁻¹) ^ 2 * (‖S i‖ ^ 2)⁻¹ := by ring
          _ = ‖S i‖ ^ 2 - 2 * (N : ℝ)⁻¹ + ((N : ℝ)⁻¹) ^ 2 * (‖S i‖ ^ 2)⁻¹ := by
              rw [hmul]
              ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        hnorm, ← noiseEnhancementSum_def, ← hxi]
      field_simp [hNne]
      ring
    have hnonneg :
        ∀ i ∈ (Finset.univ : Finset (Fin N)),
          0 ≤ (‖S i‖ ^ 2 - (N : ℝ)⁻¹) ^ 2 * (‖S i‖ ^ 2)⁻¹ := fun _ _ ↦ by positivity
    rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hsum_sq
    intro i
    have hi0 := hsum_sq i (Finset.mem_univ i)
    have hinv_ne : (‖S i‖ ^ 2)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hS i)))
    have hsq_eq : ‖S i‖ ^ 2 = ((Real.sqrt N)⁻¹) ^ 2 := by
      have hsub : ‖S i‖ ^ 2 - (N : ℝ)⁻¹ = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hi0).resolve_right hinv_ne)
      rw [sub_eq_zero.mp hsub, inv_pow, Real.sq_sqrt hNpos.le]
    exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg N))).mp hsq_eq
  · intro hconst
    have hden_eq : noiseEnhancementSum S = (N : ℝ) ^ 2 := by
      rw [noiseEnhancementSum_def]
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)), (‖S i‖ ^ 2)⁻¹ = (N : ℝ) := by
        intro i _
        rw [hconst i, inv_pow, inv_inv, Real.sq_sqrt hNpos.le]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sq]
    rw [snrDegradationFactor_def, hden_eq, div_self (pow_ne_zero 2 hNne)]

/-- Post-compression OFDM range SNR never exceeds `\mathrm{SNR}_{\max} = |d_m|^2 / \sigma^2`
under the unit-energy constraint `\sum_{i=0}^{N-1} |S_i|^2 = 1`. -/
theorem ofdmRangeSNR_le_max {N : ℕ} [NeZero N] {S : Fin N → ℂ}
    (hnorm : ∑ i : Fin N, ‖S i‖ ^ 2 = 1) (hS : ∀ i : Fin N, S i ≠ 0)
    (d_m : ℂ) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    ofdmRangeSNR S d_m sigmaSq ≤ maxRangeSNR d_m sigmaSq := by
  rw [ofdmRangeSNR_eq_snrDegradationFactor_mul_max]
  have hmax : 0 ≤ maxRangeSNR d_m sigmaSq := by
    rw [maxRangeSNR_def]
    positivity
  exact mul_le_of_le_one_left hmax (snrDegradationFactor_le_one hnorm hS)

/-- Constant-modulus subcarrier weights `|S_i| = 1 / \sqrt{N}` achieve the maximal
post-compression SNR `\mathrm{SNR}_{\max}` without degradation. -/
theorem ofdmRangeSNR_eq_max_of_constModulus {N : ℕ} [NeZero N] {S : Fin N → ℂ}
    (hconst : ∀ i : Fin N, ‖S i‖ = (Real.sqrt N)⁻¹) (d_m : ℂ) (sigmaSq : ℝ) :
    ofdmRangeSNR S d_m sigmaSq = maxRangeSNR d_m sigmaSq := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsqrt_ne : (Real.sqrt N)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hNpos)
  have hS : ∀ i : Fin N, S i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp (hconst i ▸ hsqrt_ne)
  have hnorm : ∑ i : Fin N, ‖S i‖ ^ 2 = 1 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)), ‖S i‖ ^ 2 = (N : ℝ)⁻¹ := by
      intro i _
      rw [hconst i, inv_pow, Real.sq_sqrt hNpos.le]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne']
  rw [ofdmRangeSNR_eq_snrDegradationFactor_mul_max,
    (snrDegradationFactor_eq_one_iff hnorm hS).mpr hconst, one_mul]

end SNROptimality

section LFMAndSINR

/-- Discrete aperiodic autocorrelation `z(k) = \sum_{n=0}^{N_t - 1} l(n) l^*(n - k)` of a
length-`N_t` LFM sequence `l` at integer lag `k`. -/
def lfmAutocorrelation {N_t : ℕ} (l : Fin N_t → ℂ) (k : ℤ) : ℂ :=
  ∑ n : Fin N_t, l n * star (zeroExtendInt l ((n.1 : ℤ) - k))

theorem lfmAutocorrelation_def {N_t : ℕ} (l : Fin N_t → ℂ) (k : ℤ) :
    lfmAutocorrelation l k = ∑ n : Fin N_t, l n * star (zeroExtendInt l ((n.1 : ℤ) - k)) :=
  rfl

/-- At zero lag `k = 0`, `lfmAutocorrelation l 0` equals the sequence energy
`\sum_{n=0}^{N_t - 1} |l(n)|^2`. -/
theorem lfmAutocorrelation_zero {N_t : ℕ} (l : Fin N_t → ℂ) :
    lfmAutocorrelation l 0 = ∑ n : Fin N_t, ((‖l n‖ ^ 2 : ℝ) : ℂ) := by
  rw [lfmAutocorrelation_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcast : ((n.1 : ℤ) - 0) = (n.1 : ℤ) := sub_zero _
  rw [hcast, zeroExtendInt_ofNat]
  split_ifs with hlt
  · exact complex_mul_star_eq_norm_sq (l n)
  · exact absurd n.2 hlt

/-- For lags `|k| \ge N_t`, `lfmAutocorrelation l k = 0`. -/
theorem lfmAutocorrelation_eq_zero_of_natAbs_ge {N_t : ℕ} (l : Fin N_t → ℂ) {k : ℤ}
    (hk : N_t ≤ k.natAbs) :
    lfmAutocorrelation l k = 0 := by
  rw [lfmAutocorrelation_def]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hn := n.2
  by_cases hnonneg : 0 ≤ (n.1 : ℤ) - k
  · have hcast : ((n.1 : ℤ) - k) = (((n.1 : ℤ) - k).toNat : ℤ) := by omega
    rw [hcast, zeroExtendInt_ofNat]
    split_ifs with hlt
    · omega
    · simp
  · rw [zeroExtendInt_of_neg l (by omega), star_zero, mul_zero]

/-- Summation index set
`\{ k \in \mathbb{Z} : \max(-m, -(N_t - 1)) \le k \le \min(M - m - 1, N_t - 1),\ k \neq 0 \}`
for the inter-range-cell interference on range cell `m`. -/
def lfmShiftRange (M N_t : ℕ) (m : Fin M) : Finset ℤ :=
  (Finset.Icc (max (-(m.1 : ℤ)) (-((N_t : ℤ) - 1)))
    (min ((M : ℤ) - (m.1 : ℤ) - 1) ((N_t : ℤ) - 1))).erase 0

theorem lfmShiftRange_def (M N_t : ℕ) (m : Fin M) :
    lfmShiftRange M N_t m =
      (Finset.Icc (max (-(m.1 : ℤ)) (-((N_t : ℤ) - 1)))
        (min ((M : ℤ) - (m.1 : ℤ) - 1) ((N_t : ℤ) - 1))).erase 0 :=
  rfl

theorem mem_lfmShiftRange {M N_t : ℕ} (m : Fin M) (k : ℤ) :
    k ∈ lfmShiftRange M N_t m ↔
      max (-(m.1 : ℤ)) (-((N_t : ℤ) - 1)) ≤ k ∧
      k ≤ min ((M : ℤ) - (m.1 : ℤ) - 1) ((N_t : ℤ) - 1) ∧
      k ≠ 0 := by
  simp only [lfmShiftRange_def, Finset.mem_erase, Finset.mem_Icc, ne_eq]
  tauto

/-- Inter-range-cell interference
`\mathrm{I}_m = \sum_{k = \max(-m, -(N_t - 1)),\, k \neq 0}^{\min(M - m - 1, N_t - 1)} d_{m+k} z(k)`
on the `m`-th range cell after LFM range compression. -/
def lfmInterference {M N_t : ℕ} (d : Fin M → ℂ) (l : Fin N_t → ℂ) (m : Fin M) : ℂ :=
  ∑ k ∈ lfmShiftRange M N_t m,
    (if h : 0 ≤ (m.1 : ℤ) + k ∧ ((m.1 : ℤ) + k).toNat < M then
      d ⟨((m.1 : ℤ) + k).toNat, h.2⟩
    else 0) * lfmAutocorrelation l k

theorem lfmInterference_def {M N_t : ℕ} (d : Fin M → ℂ) (l : Fin N_t → ℂ) (m : Fin M) :
    lfmInterference d l m =
      ∑ k ∈ lfmShiftRange M N_t m,
        (if h : 0 ≤ (m.1 : ℤ) + k ∧ ((m.1 : ℤ) + k).toNat < M then
          d ⟨((m.1 : ℤ) + k).toNat, h.2⟩
        else 0) * lfmAutocorrelation l k :=
  rfl

/-- Every index `k ∈ lfmShiftRange M N_t m` shifts `m` to a valid range cell `0 ≤ m + k < M`. -/
theorem lfmShiftRange_add_bounds {M N_t : ℕ} (m : Fin M) {k : ℤ}
    (hk : k ∈ lfmShiftRange M N_t m) :
    0 ≤ (m.1 : ℤ) + k ∧ ((m.1 : ℤ) + k).toNat < M := by
  rw [mem_lfmShiftRange] at hk
  have hlo : -(m.1 : ℤ) ≤ k := le_trans (le_max_left _ _) hk.1
  have hhi : k ≤ (M : ℤ) - (m.1 : ℤ) - 1 := le_trans hk.2.1 (min_le_left _ _)
  omega

/-- Post-compression SINR `\mathrm{SINR}_m = \frac{|d_m|^2}{|\mathrm{I}_m|^2 + \sigma^2}` of the
`m`-th range cell when using an LFM pulse. -/
noncomputable def lfmRangeSINR {M N_t : ℕ} (d : Fin M → ℂ) (l : Fin N_t → ℂ)
    (m : Fin M) (sigmaSq : ℝ) : ℝ :=
  ‖d m‖ ^ 2 / (‖lfmInterference d l m‖ ^ 2 + sigmaSq)

theorem lfmRangeSINR_def {M N_t : ℕ} (d : Fin M → ℂ) (l : Fin N_t → ℂ)
    (m : Fin M) (sigmaSq : ℝ) :
    lfmRangeSINR d l m sigmaSq = ‖d m‖ ^ 2 / (‖lfmInterference d l m‖ ^ 2 + sigmaSq) :=
  rfl

/-- Mean sidelobe interference power
`E[|\mathrm{I}_m|^2] = \sigma_d^2 \sum_{k \in \text{shiftRange}} |z(k)|^2` for uncorrelated range
cells of mean power `\sigma_d^2`. -/
noncomputable def lfmMeanInterferencePower {M N_t : ℕ} (l : Fin N_t → ℂ)
    (m : Fin M) (sigmaDSq : ℝ) : ℝ :=
  sigmaDSq * ∑ k ∈ lfmShiftRange M N_t m, ‖lfmAutocorrelation l k‖ ^ 2

theorem lfmMeanInterferencePower_def {M N_t : ℕ} (l : Fin N_t → ℂ)
    (m : Fin M) (sigmaDSq : ℝ) :
    lfmMeanInterferencePower l m sigmaDSq =
      sigmaDSq * ∑ k ∈ lfmShiftRange M N_t m, ‖lfmAutocorrelation l k‖ ^ 2 :=
  rfl

/-- Mean post-compression SINR
`\mathrm{SINR}_{\mathrm{LFM}} = \frac{\sigma_d^2}{E[|\mathrm{I}_m|^2] + \sigma^2}` for LFM SAR
range reconstruction. -/
noncomputable def lfmMeanSINR {M N_t : ℕ} (l : Fin N_t → ℂ)
    (m : Fin M) (sigmaDSq sigmaSq : ℝ) : ℝ :=
  sigmaDSq / (lfmMeanInterferencePower l m sigmaDSq + sigmaSq)

theorem lfmMeanSINR_def {M N_t : ℕ} (l : Fin N_t → ℂ)
    (m : Fin M) (sigmaDSq sigmaSq : ℝ) :
    lfmMeanSINR l m sigmaDSq sigmaSq =
      sigmaDSq / (lfmMeanInterferencePower l m sigmaDSq + sigmaSq) :=
  rfl

/-- Mean post-compression SINR
`\mathrm{SINR}_{\mathrm{OFDM}} = \frac{N^2 \sigma_d^2}{\sigma^2 \sum_{i=0}^{N-1} |S_i|^{-2}}`
for IRCI-free arbitrary-length OFDM SAR range reconstruction, independent of swath size `M`. -/
noncomputable def ofdmMeanSINR {N : ℕ} (S : Fin N → ℂ) (sigmaDSq sigmaSq : ℝ) : ℝ :=
  ((N : ℝ) ^ 2 * sigmaDSq) / (sigmaSq * noiseEnhancementSum S)

theorem ofdmMeanSINR_def {N : ℕ} (S : Fin N → ℂ) (sigmaDSq sigmaSq : ℝ) :
    ofdmMeanSINR S sigmaDSq sigmaSq =
      ((N : ℝ) ^ 2 * sigmaDSq) / (sigmaSq * noiseEnhancementSum S) :=
  rfl

/-- LFM range SINR never exceeds `|d_m|^2 / \sigma^2`, and is strictly smaller whenever `d_m ≠ 0`,
`\sigma^2 > 0`, and sidelobe interference `\mathrm{I}_m ≠ 0`. -/
theorem lfmRangeSINR_le_maxRangeSNR {M N_t : ℕ} (d : Fin M → ℂ) (l : Fin N_t → ℂ)
    (m : Fin M) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    lfmRangeSINR d l m sigmaSq ≤ maxRangeSNR (d m) sigmaSq := by
  rw [lfmRangeSINR_def, maxRangeSNR_def]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hsigma (le_add_of_nonneg_left (sq_nonneg _))

theorem lfmRangeSINR_lt_maxRangeSNR {M N_t : ℕ} (d : Fin M → ℂ) (l : Fin N_t → ℂ)
    (m : Fin M) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) (hd : d m ≠ 0)
    (hI : lfmInterference d l m ≠ 0) :
    lfmRangeSINR d l m sigmaSq < maxRangeSNR (d m) sigmaSq := by
  rw [lfmRangeSINR_def, maxRangeSNR_def]
  have hnum : 0 < ‖d m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hIpos : 0 < ‖lfmInterference d l m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hI)
  exact div_lt_div_of_pos_left hnum hsigma (lt_add_of_pos_left sigmaSq hIpos)

/-- LFM mean SINR is bounded above by `\sigma_d^2 / \sigma^2`, and strictly smaller whenever
`\sigma_d^2 > 0`, `\sigma^2 > 0`, and mean sidelobe interference power is positive. -/
theorem lfmMeanSINR_le_ratio {M N_t : ℕ} (l : Fin N_t → ℂ) (m : Fin M)
    {sigmaDSq sigmaSq : ℝ} (hsigmaD : 0 ≤ sigmaDSq) (hsigma : 0 < sigmaSq) :
    lfmMeanSINR l m sigmaDSq sigmaSq ≤ sigmaDSq / sigmaSq := by
  rw [lfmMeanSINR_def]
  have hE : 0 ≤ lfmMeanInterferencePower l m sigmaDSq := by
    rw [lfmMeanInterferencePower_def]
    exact mul_nonneg hsigmaD (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact div_le_div_of_nonneg_left hsigmaD hsigma (le_add_of_nonneg_left hE)

theorem lfmMeanSINR_lt_ratio {M N_t : ℕ} (l : Fin N_t → ℂ) (m : Fin M)
    {sigmaDSq sigmaSq : ℝ} (hsigmaD : 0 < sigmaDSq) (hsigma : 0 < sigmaSq)
    (hE : 0 < lfmMeanInterferencePower l m sigmaDSq) :
    lfmMeanSINR l m sigmaDSq sigmaSq < sigmaDSq / sigmaSq := by
  rw [lfmMeanSINR_def]
  exact div_lt_div_of_pos_left hsigmaD hsigma (lt_add_of_pos_left sigmaSq hE)

/-- Strict upper bound `\sum_{i=0}^{N-1} |S_i|^{-2} < N S_{\min}^{-2}` when `N ≥ 1`, `S_{\min} > 0`,
and `|S_i| > S_{\min}` for every subcarrier `i`. -/
theorem noiseEnhancementSum_lt_of_minModulus {N : ℕ} [NeZero N] {S : Fin N → ℂ} {S_min : ℝ}
    (hSmin : 0 < S_min) (hS : ∀ i : Fin N, S_min < ‖S i‖) :
    noiseEnhancementSum S < (N : ℝ) * (S_min ^ 2)⁻¹ := by
  rw [noiseEnhancementSum_def]
  have hlt :
      ∑ i ∈ (Finset.univ : Finset (Fin N)), (‖S i‖ ^ 2)⁻¹ <
        ∑ _i ∈ (Finset.univ : Finset (Fin N)), (S_min ^ 2)⁻¹ := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    exact inv_strictAnti₀ (sq_pos_of_pos hSmin)
      ((sq_lt_sq₀ hSmin.le (hSmin.trans (hS i)).le).mpr (hS i))
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hlt

/-- Swath-independent strict lower bound on post-compression range-cell SNR:
`\mathrm{SNR}_m > \frac{N |d_m|^2}{\sigma^2 S_{\min}^{-2}}` whenever `|S_i| > S_{\min} > 0` for
all `i`, `d_m ≠ 0`, and `\sigma^2 > 0`. -/
theorem ofdmRangeSNR_gt_of_minModulus {N : ℕ} [NeZero N] {S : Fin N → ℂ} {S_min : ℝ}
    (hSmin : 0 < S_min) (hS : ∀ i : Fin N, S_min < ‖S i‖)
    {d_m : ℂ} (hd : d_m ≠ 0) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    ((N : ℝ) * ‖d_m‖ ^ 2) / (sigmaSq * (S_min ^ 2)⁻¹) < ofdmRangeSNR S d_m sigmaSq := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hSnz : ∀ i : Fin N, S i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp (hSmin.trans (hS i)).ne'
  have hden_pos : 0 < sigmaSq * noiseEnhancementSum S :=
    mul_pos hsigma (noiseEnhancementSum_pos hSnz)
  have hden_lt : sigmaSq * noiseEnhancementSum S < sigmaSq * ((N : ℝ) * (S_min ^ 2)⁻¹) :=
    mul_lt_mul_of_pos_left (noiseEnhancementSum_lt_of_minModulus hSmin hS) hsigma
  have hnum_pos : 0 < (N : ℝ) ^ 2 * ‖d_m‖ ^ 2 :=
    mul_pos (sq_pos_of_pos hNpos) (sq_pos_of_pos (norm_pos_iff.mpr hd))
  have hrew :
      ((N : ℝ) * ‖d_m‖ ^ 2) / (sigmaSq * (S_min ^ 2)⁻¹) =
        ((N : ℝ) ^ 2 * ‖d_m‖ ^ 2) / (sigmaSq * ((N : ℝ) * (S_min ^ 2)⁻¹)) := by
    field_simp [hNne]
  rw [hrew, ofdmRangeSNR_def]
  exact div_lt_div_of_pos_left hnum_pos hden_pos hden_lt

/-- Swath-independent strict lower bound on mean post-compression SINR for IRCI-free OFDM SAR:
`\mathrm{SINR}_{\mathrm{OFDM}} > \frac{N \sigma_d^2}{\sigma^2 S_{\min}^{-2}}` whenever
`|S_i| > S_{\min} > 0` for all `i`, `\sigma_d^2 > 0`, and `\sigma^2 > 0`, independent of the
number of range cells `M`. -/
theorem ofdmMeanSINR_gt_of_minModulus {N : ℕ} [NeZero N] {S : Fin N → ℂ} {S_min : ℝ}
    (hSmin : 0 < S_min) (hS : ∀ i : Fin N, S_min < ‖S i‖)
    {sigmaDSq sigmaSq : ℝ} (hsigmaD : 0 < sigmaDSq) (hsigma : 0 < sigmaSq) :
    ((N : ℝ) * sigmaDSq) / (sigmaSq * (S_min ^ 2)⁻¹) < ofdmMeanSINR S sigmaDSq sigmaSq := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hSnz : ∀ i : Fin N, S i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp (hSmin.trans (hS i)).ne'
  have hden_pos : 0 < sigmaSq * noiseEnhancementSum S :=
    mul_pos hsigma (noiseEnhancementSum_pos hSnz)
  have hden_lt : sigmaSq * noiseEnhancementSum S < sigmaSq * ((N : ℝ) * (S_min ^ 2)⁻¹) :=
    mul_lt_mul_of_pos_left (noiseEnhancementSum_lt_of_minModulus hSmin hS) hsigma
  have hnum_pos : 0 < (N : ℝ) ^ 2 * sigmaDSq :=
    mul_pos (sq_pos_of_pos hNpos) hsigmaD
  have hrew :
      ((N : ℝ) * sigmaDSq) / (sigmaSq * (S_min ^ 2)⁻¹) =
        ((N : ℝ) ^ 2 * sigmaDSq) / (sigmaSq * ((N : ℝ) * (S_min ^ 2)⁻¹)) := by
    field_simp [hNne]
  rw [hrew, ofdmMeanSINR_def]
  exact div_lt_div_of_pos_left hnum_pos hden_pos hden_lt

end LFMAndSINR

end Papers.arxiv_1312_2267
