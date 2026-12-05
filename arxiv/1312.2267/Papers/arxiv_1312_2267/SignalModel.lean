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

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# SAR Geometry and Arbitrary-Length OFDM Signal Model

Formalizes Sections II and III.A of Zhang, Xia, and Kong (`arXiv:1312.2267v1`), covering
monostatic stripmap SAR slant-range geometry, continuous-time and discrete-time cyclic-prefix
(CP) OFDM waveforms, non-vanishing of non-zero continuous OFDM waveforms on intervals, the
zero-head and zero-tail condition, and the discrete-time received convolution window.

## Main declarations

* `Papers.«arxiv-1312.2267».sarClosestRange`, `Papers.«arxiv-1312.2267».sarSlantRange`:
  closest-approach and instantaneous slant ranges in monostatic stripmap SAR geometry.
* `Papers.«arxiv-1312.2267».ofdmContinuousSignal`: baseband continuous-time OFDM waveform
  and its cyclic-prefix periodicity (`ofdmContinuousSignal_periodic`) and interval non-vanishing
  (`ofdmContinuousSignal_eq_zero_of_eq_zero_on_Ioo`).
* `Papers.«arxiv-1312.2267».ofdmDiscreteSeq`: discrete-time sampled OFDM sequence via the
  unitary inverse DFT `(Matrix.dftMatrix N)ᴴ *ᵥ S`.
* `Papers.«arxiv-1312.2267».HasZeroHead`: the zero-head condition `∀ n < M - 1, s n = 0` and
  its equivalence with simultaneous zero head and zero tail (`hasZeroHead_iff_zeroHeadAndTail`).
* `Papers.«arxiv-1312.2267».transmittedSeq`, `Papers.«arxiv-1312.2267».zeroPaddedTransmittedSeq`:
  the active transmitted sequence of length `N - M + 1` and its zero-padded length-`N` version.
* `Papers.«arxiv-1312.2267».receivedConvExtended`, `Papers.«arxiv-1312.2267».receivedWindow`:
  the full discrete-time received convolution and the interference-free `N`-sample window.

## Source correspondence

* Monostatic stripmap SAR slant-range geometry (`paper.tex`, Section II, Fig. 1).
* Continuous-time OFDM signal (`paper.tex`, eq. (1)).
* Baseband received signal and discrete-time convolution (`paper.tex`, eqs. (2)–(4)).
* Zero head and tail condition (`paper.tex`, eq. (5)).
* Discrete-time OFDM sequence and shifted receiver window (`paper.tex`, eqs. (6)–(7)).
-/

@[expose] public section

namespace Papers.arxiv_1312_2267

open Complex Finset Matrix

section Geometry

/-- Closest-approach slant range `\bar{R}_m = \sqrt{x_m^2 + H_p^2}` between a radar platform at
altitude `H_p` and a ground scatterer at cross-track coordinate `x_m`. -/
noncomputable def sarClosestRange (x_m H_p : ℝ) : ℝ :=
  Real.sqrt (x_m ^ 2 + H_p ^ 2)

theorem sarClosestRange_def (x_m H_p : ℝ) :
    sarClosestRange x_m H_p = Real.sqrt (x_m ^ 2 + H_p ^ 2) :=
  rfl

/-- Instantaneous slant range `R_m(\eta) = \sqrt{\bar{R}_m^2 + v_p^2 \eta^2}` at azimuth slow
time `\eta` for effective platform velocity `v_p`. -/
noncomputable def sarSlantRange (R_bar v_p eta : ℝ) : ℝ :=
  Real.sqrt (R_bar ^ 2 + v_p ^ 2 * eta ^ 2)

theorem sarSlantRange_def (R_bar v_p eta : ℝ) :
    sarSlantRange R_bar v_p eta = Real.sqrt (R_bar ^ 2 + v_p ^ 2 * eta ^ 2) :=
  rfl

/-- Pythagorean relation `R_m(\eta)^2 = x_m^2 + H_p^2 + v_p^2 \eta^2` in stripmap SAR geometry. -/
theorem sarSlantRange_sq (x_m H_p v_p eta : ℝ) :
    sarSlantRange (sarClosestRange x_m H_p) v_p eta ^ 2 =
      x_m ^ 2 + H_p ^ 2 + v_p ^ 2 * eta ^ 2 := by
  have h1 : 0 ≤ x_m ^ 2 + H_p ^ 2 := by positivity
  have h2 : 0 ≤ sarClosestRange x_m H_p ^ 2 + v_p ^ 2 * eta ^ 2 := by positivity
  rw [sarSlantRange_def, Real.sq_sqrt h2, sarClosestRange_def, Real.sq_sqrt h1]

end Geometry

section ContinuousOFDM

/-- Baseband continuous-time OFDM signal
`s(t) = N^{-1/2} \sum_{k=0}^{N-1} S_k \exp(j 2\pi k \Delta f t)` with subcarrier spacing
`\Delta f = 1 / T`. -/
noncomputable def ofdmContinuousSignal {N : ℕ} (S : Fin N → ℂ) (T t : ℝ) : ℂ :=
  ((Real.sqrt N : ℂ)⁻¹) *
    ∑ k : Fin N, S k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (T : ℂ))

theorem ofdmContinuousSignal_def {N : ℕ} (S : Fin N → ℂ) (T t : ℝ) :
    ofdmContinuousSignal S T t =
      ((Real.sqrt N : ℂ)⁻¹) *
        ∑ k : Fin N, S k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (T : ℂ)) :=
  rfl

/-- Cyclic-prefix periodicity of the continuous-time OFDM waveform: `s(t + T) = s(t)` whenever
`T ≠ 0`. -/
theorem ofdmContinuousSignal_periodic {N : ℕ} (S : Fin N → ℂ) {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    ofdmContinuousSignal S T (t + T) = ofdmContinuousSignal S T t := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  simp only [ofdmContinuousSignal_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp :
      2 * Real.pi * Complex.I * (k : ℂ) * ((t + T : ℝ) : ℂ) / (T : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (T : ℂ) +
          ((k.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hTc]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A continuous-time OFDM waveform with `N ≥ 1` subcarriers and `T ≠ 0` that vanishes on a
non-empty open interval `(a, b)` must have all subcarrier weights `S k = 0`. -/
theorem ofdmContinuousSignal_eq_zero_of_eq_zero_on_Ioo {N : ℕ} [NeZero N] (S : Fin N → ℂ)
    {T a b : ℝ} (hT : T ≠ 0) (hab : a < b)
    (hz : ∀ t ∈ Set.Ioo a b, ofdmContinuousSignal S T t = 0) :
    ∀ k : Fin N, S k = 0 := by
  classical
  have hsqrt : ((Real.sqrt N : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N))))
  let P : Polynomial ℂ := ∑ k : Fin N, Polynomial.monomial k.1 (S k)
  have hP_coeff (k : Fin N) : P.coeff k.1 = S k := by
    have hcoeff_sum :
        P.coeff k.1 = ∑ j : Fin N, (Polynomial.monomial j.1 (S j)).coeff k.1 :=
      map_sum (Polynomial.lcoeff ℂ k.1) (fun j : Fin N ↦ Polynomial.monomial j.1 (S j))
        Finset.univ
    rw [hcoeff_sum, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hP_eval (t : ℝ) :
      P.eval (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (T : ℂ))) =
        ∑ k : Fin N, S k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (T : ℂ)) := by
    set z := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (T : ℂ))
    have heval_sum :
        P.eval z = ∑ k : Fin N, (Polynomial.monomial k.1 (S k)).eval z :=
      map_sum (Polynomial.evalRingHom z) (fun j : Fin N ↦ Polynomial.monomial j.1 (S j))
        Finset.univ
    rw [heval_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.eval_monomial, z, ← Complex.exp_nat_mul]
    congr 2
    ring
  have hP_root (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      P.eval (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (T : ℂ))) = 0 := by
    have h0 := hz t ht
    rw [ofdmContinuousSignal_def, mul_eq_zero] at h0
    exact (h0.resolve_left hsqrt) ▸ hP_eval t
  let b' : ℝ := min b (a + |T| / 2)
  have hab' : a < b' := lt_min hab (by linarith [abs_pos.mpr hT])
  let f : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (T : ℂ))
  have hf_inj : Set.InjOn f (Set.Ioo a b') := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    rw [Complex.exp_eq_exp_iff_exists_int] at hfeq
    obtain ⟨m, hm⟩ := hfeq
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
    have hdiff : ((t₁ - t₂ : ℝ) : ℂ) = (m : ℂ) * (T : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc
        2 * Real.pi * Complex.I * ((t₁ - t₂ : ℝ) : ℂ)
            = (2 * Real.pi * Complex.I * (t₁ : ℂ) / (T : ℂ) -
                2 * Real.pi * Complex.I * (t₂ : ℂ) / (T : ℂ)) * (T : ℂ) := by
              push_cast
              field_simp [hTc]
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) * (T : ℂ) := by rw [hm]; ring
        _ = 2 * Real.pi * Complex.I * ((m : ℂ) * (T : ℂ)) := by ring
    have hdiff_real : t₁ - t₂ = (m : ℝ) * T := by
      exact_mod_cast hdiff
    have hbound : |t₁ - t₂| < |T| := by
      rw [abs_lt]
      have ht₁_hi : t₁ < a + |T| / 2 := lt_of_lt_of_le ht₁.2 (min_le_right _ _)
      have ht₂_lo : a < t₂ := ht₂.1
      have ht₂_hi : t₂ < a + |T| / 2 := lt_of_lt_of_le ht₂.2 (min_le_right _ _)
      have ht₁_lo : a < t₁ := ht₁.1
      constructor <;> linarith [abs_pos.mpr hT]
    have hm0 : m = 0 := by
      by_contra hmne
      have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hmne
      have : |T| ≤ |t₁ - t₂| := by
        rw [hdiff_real, abs_mul]
        nlinarith [abs_pos.mpr hT]
      linarith
    rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hdiff_real
    exact hdiff_real
  have hP0 : P = 0 := by
    by_contra hPne
    have hInf : (Set.Ioo a b').Infinite := Set.Ioo_infinite hab'
    have hRootsInf : (f '' Set.Ioo a b').Infinite := hInf.image hf_inj
    have hSub : f '' Set.Ioo a b' ⊆ (P.roots.toFinset : Set ℂ) := by
      rintro z ⟨t, ht, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot]
      exact hP_root t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    exact hRootsInf ((Finset.finite_toSet P.roots.toFinset).subset hSub)
  intro k
  rw [← hP_coeff k, hP0, Polynomial.coeff_zero]

end ContinuousOFDM

section DiscreteOFDM

/-- Discrete-time `N`-point OFDM sequence `s = (dftMatrix N)ᴴ *ᵥ S` obtained as the unitary
inverse DFT of subcarrier weights `S : Fin N → ℂ`. -/
noncomputable def ofdmDiscreteSeq {N : ℕ} (S : Fin N → ℂ) : Fin N → ℂ :=
  (dftMatrix N)ᴴ *ᵥ S

theorem ofdmDiscreteSeq_def {N : ℕ} (S : Fin N → ℂ) :
    ofdmDiscreteSeq S = (dftMatrix N)ᴴ *ᵥ S :=
  rfl

@[simp]
theorem ofdmDiscreteSeq_apply {N : ℕ} (S : Fin N → ℂ) (n : Fin N) :
    ofdmDiscreteSeq S n =
      ((Real.sqrt N : ℂ)⁻¹) *
        ∑ k : Fin N, S k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ)) := by
  rw [ofdmDiscreteSeq_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, dftMatrix_apply, RCLike.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj :
      starRingEnd ℂ (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ)) =
        2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ) := by
    simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [hconj]
  ring

/-- Sampling the continuous-time OFDM signal `s(t)` with `T = N * T_s` (`T_s ≠ 0`) at `t = n * T_s`
agrees with the discrete-time OFDM sequence `ofdmDiscreteSeq S n`. -/
theorem ofdmContinuousSignal_natMul_eq_ofdmDiscreteSeq {N : ℕ} (S : Fin N → ℂ)
    {T_s : ℝ} (hTs : T_s ≠ 0) (n : Fin N) :
    ofdmContinuousSignal S (N * T_s) (n.1 * T_s) = ofdmDiscreteSeq S n := by
  have hTsc : (T_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTs
  rw [ofdmContinuousSignal_def, ofdmDiscreteSeq_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  push_cast
  field_simp [hTsc]

/-- Zero-head condition `\left[s_0, \ldots, s_{M-2}\right]^T = \mathbf{0}` for an `N`-point
sequence `s` and `M` range cells. -/
def HasZeroHead {N : ℕ} (M : ℕ) (s : Fin N → ℂ) : Prop :=
  ∀ n : Fin N, n.1 < M - 1 → s n = 0

theorem hasZeroHead_def {N : ℕ} (M : ℕ) (s : Fin N → ℂ) :
    HasZeroHead M s ↔ ∀ n : Fin N, n.1 < M - 1 → s n = 0 :=
  Iff.rfl

/-- Periodic `(N + M - 1)`-sample extension `s'` of `s : Fin N → ℂ`, defined by
`s'(n) = s(n mod N)` for `n < N + M - 1`. -/
def ofdmExtendedSeq {N : ℕ} [NeZero N] (M : ℕ) (s : Fin N → ℂ) (n : Fin (N + M - 1)) : ℂ :=
  s ⟨n.1 % N, Nat.mod_lt _ (NeZero.pos N)⟩

theorem ofdmExtendedSeq_def {N : ℕ} [NeZero N] (M : ℕ) (s : Fin N → ℂ) :
    ofdmExtendedSeq M s = fun n : Fin (N + M - 1) ↦ s ⟨n.1 % N, Nat.mod_lt _ (NeZero.pos N)⟩ :=
  rfl

@[simp]
theorem ofdmExtendedSeq_apply {N : ℕ} [NeZero N] (M : ℕ) (s : Fin N → ℂ) (n : Fin (N + M - 1)) :
    ofdmExtendedSeq M s n = s ⟨n.1 % N, Nat.mod_lt _ (NeZero.pos N)⟩ :=
  rfl

/-- Equivalence between the zero-head condition on `s` and simultaneous zero head (`n < M - 1`) and
zero tail (`N ≤ n`) on the periodic extension `s'`, for `1 ≤ M ≤ N`. -/
theorem hasZeroHead_iff_zeroHeadAndTail {N : ℕ} [NeZero N] {M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (s : Fin N → ℂ) :
    HasZeroHead M s ↔
      (∀ n : Fin (N + M - 1), n.1 < M - 1 → ofdmExtendedSeq M s n = 0) ∧
      (∀ n : Fin (N + M - 1), N ≤ n.1 → ofdmExtendedSeq M s n = 0) := by
  constructor
  · intro hzh
    refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · rw [ofdmExtendedSeq_apply]
      apply hzh
      have hlt : n.1 < N := by omega
      simp [Nat.mod_eq_of_lt hlt, hn]
    · rw [ofdmExtendedSeq_apply]
      apply hzh
      have hmod : n.1 % N = n.1 - N := by
        rw [Nat.mod_eq_sub_mod hn, Nat.mod_eq_of_lt (by omega)]
      simp [hmod]
      omega
  · rintro ⟨hhead, _⟩ n hn
    have hlt : n.1 < N + M - 1 := by omega
    have h0 := hhead ⟨n.1, hlt⟩ hn
    rw [ofdmExtendedSeq_apply] at h0
    simpa [Nat.mod_eq_of_lt n.2] using h0

/-- Active transmitted OFDM sequence `\mathbf{s}_t = [s_{M-1}, s_M, \ldots, s_{N-1}]^T` of length
`N - M + 1`. -/
def transmittedSeq {N : ℕ} (M : ℕ) (hM1 : 1 ≤ M) (hMN : M ≤ N) (s : Fin N → ℂ) :
    Fin (N - M + 1) → ℂ :=
  fun c ↦ s ⟨M - 1 + c.1, by have hc := c.2; omega⟩

theorem transmittedSeq_def {N : ℕ} (M : ℕ) (hM1 : 1 ≤ M) (hMN : M ≤ N) (s : Fin N → ℂ) :
    transmittedSeq M hM1 hMN s =
      fun c : Fin (N - M + 1) ↦ s ⟨M - 1 + c.1, by have hc := c.2; omega⟩ :=
  rfl

@[simp]
theorem transmittedSeq_apply {N : ℕ} (M : ℕ) (hM1 : 1 ≤ M) (hMN : M ≤ N) (s : Fin N → ℂ)
    (c : Fin (N - M + 1)) :
    transmittedSeq M hM1 hMN s c = s ⟨M - 1 + c.1, by have hc := c.2; omega⟩ :=
  rfl

/-- Zero-padded transmitted vector `[\mathbf{s}_t^T, \mathbf{0}^{1 \times (M-1)}]^T` in
`\mathbb{C}^N`. -/
def zeroPaddedTransmittedSeq {N : ℕ} (M : ℕ) (hM1 : 1 ≤ M) (hMN : M ≤ N) (s : Fin N → ℂ) :
    Fin N → ℂ :=
  fun n ↦ if h : n.1 < N - M + 1 then transmittedSeq M hM1 hMN s ⟨n.1, h⟩ else 0

theorem zeroPaddedTransmittedSeq_def {N : ℕ} (M : ℕ) (hM1 : 1 ≤ M) (hMN : M ≤ N) (s : Fin N → ℂ) :
    zeroPaddedTransmittedSeq M hM1 hMN s =
      fun n : Fin N ↦ if h : n.1 < N - M + 1 then transmittedSeq M hM1 hMN s ⟨n.1, h⟩ else 0 :=
  rfl

@[simp]
theorem zeroPaddedTransmittedSeq_apply {N : ℕ} (M : ℕ) (hM1 : 1 ≤ M) (hMN : M ≤ N) (s : Fin N → ℂ)
    (n : Fin N) :
    zeroPaddedTransmittedSeq M hM1 hMN s n =
      if h : n.1 < N - M + 1 then transmittedSeq M hM1 hMN s ⟨n.1, h⟩ else 0 :=
  rfl

end DiscreteOFDM

section ReceivedModel

/-- Azimuth-modulated RCS coefficient
`d_m = g_m \exp(-j 4\pi f_c R_m(\eta) / c)` for the `m`-th range cell. -/
noncomputable def azimuthWeightedRCS (g_m : ℂ) (f_c R_m c : ℝ) : ℂ :=
  g_m * Complex.exp (-4 * Real.pi * Complex.I * (f_c : ℂ) * (R_m : ℂ) / (c : ℂ))

theorem azimuthWeightedRCS_def (g_m : ℂ) (f_c R_m c : ℝ) :
    azimuthWeightedRCS g_m f_c R_m c =
      g_m * Complex.exp (-4 * Real.pi * Complex.I * (f_c : ℂ) * (R_m : ℂ) / (c : ℂ)) :=
  rfl

/-- Zero-extended discrete sequence `s_{\mathrm{ext}}(r)` on `ℤ`, equal to `s r` for `0 ≤ r < N`
and `0` outside. -/
def zeroExtendInt {N : ℕ} (s : Fin N → ℂ) (r : ℤ) : ℂ :=
  if 0 ≤ r then
    if hN : r.toNat < N then s ⟨r.toNat, hN⟩ else 0
  else 0

theorem zeroExtendInt_def {N : ℕ} (s : Fin N → ℂ) :
    zeroExtendInt s = fun r : ℤ ↦
      if 0 ≤ r then
        if hN : r.toNat < N then s ⟨r.toNat, hN⟩ else 0
      else 0 :=
  rfl

@[simp]
theorem zeroExtendInt_ofNat {N : ℕ} (s : Fin N → ℂ) (k : ℕ) :
    zeroExtendInt s (k : ℤ) = if hN : k < N then s ⟨k, hN⟩ else 0 := by
  simp [zeroExtendInt]

@[simp]
theorem zeroExtendInt_of_neg {N : ℕ} (s : Fin N → ℂ) {r : ℤ} (hr : r < 0) :
    zeroExtendInt s r = 0 := by
  simp [zeroExtendInt, not_le.mpr hr]

/-- Under `1 ≤ M ≤ N` and `HasZeroHead M s`, the zero-extended periodic `(N + M - 1)`-sample
sequence `ofdmExtendedSeq M s` coincides everywhere on `ℤ` with `zeroExtendInt s`
(eqs. (5)–(6)). -/
theorem zeroExtendInt_ofdmExtendedSeq_eq_of_hasZeroHead {N M : ℕ} [NeZero N]
    (hM1 : 1 ≤ M) (hMN : M ≤ N) {s : Fin N → ℂ} (hzh : HasZeroHead M s) (r : ℤ) :
    zeroExtendInt (ofdmExtendedSeq M s) r = zeroExtendInt s r := by
  simp only [zeroExtendInt_def]
  split_ifs with h0 h1 h2 h2
  · simp only [ofdmExtendedSeq_apply]
    congr 1
    ext
    exact Nat.mod_eq_of_lt h2
  · exact ((hasZeroHead_iff_zeroHeadAndTail hM1 hMN s).mp hzh).2 ⟨r.toNat, h1⟩
      (show N ≤ r.toNat by omega)
  · omega
  · rfl
  · rfl

/-- Full discrete-time received linear convolution
`\tilde{u}_n = \sum_{m=0}^{M-1} d_m s'_{n - m} + \tilde{w}_n` for `n = 0, \ldots, N + 2M - 3`,
where `s' = ofdmExtendedSeq M s` is the length-`(N + M - 1)` periodic OFDM sequence
(eqs. (3) and (6)), zero-extended outside `0 ≤ r < N + M - 1`. -/
def receivedConvExtended {N M : ℕ} [NeZero N] (d : Fin M → ℂ) (s : Fin N → ℂ)
    (w_tilde : Fin (N + 2 * M - 2) → ℂ) (n : Fin (N + 2 * M - 2)) : ℂ :=
  (∑ m : Fin M, d m * zeroExtendInt (ofdmExtendedSeq M s) ((n.1 : ℤ) - (m.1 : ℤ))) + w_tilde n

theorem receivedConvExtended_def {N M : ℕ} [NeZero N] (d : Fin M → ℂ) (s : Fin N → ℂ)
    (w_tilde : Fin (N + 2 * M - 2) → ℂ) :
    receivedConvExtended d s w_tilde = fun n : Fin (N + 2 * M - 2) ↦
      (∑ m : Fin M, d m * zeroExtendInt (ofdmExtendedSeq M s) ((n.1 : ℤ) - (m.1 : ℤ))) +
        w_tilde n :=
  rfl

@[simp]
theorem receivedConvExtended_apply {N M : ℕ} [NeZero N] (d : Fin M → ℂ) (s : Fin N → ℂ)
    (w_tilde : Fin (N + 2 * M - 2) → ℂ) (n : Fin (N + 2 * M - 2)) :
    receivedConvExtended d s w_tilde n =
      (∑ m : Fin M, d m * zeroExtendInt (ofdmExtendedSeq M s) ((n.1 : ℤ) - (m.1 : ℤ))) +
        w_tilde n :=
  rfl

/-- Under the zero-head condition `HasZeroHead M s`, the first `M - 1` samples of `\tilde{u}`
contain zero target signal and equal pure noise `\tilde{w}_n`. -/
theorem receivedConvExtended_eq_noise_head {N M : ℕ} [NeZero N] (d : Fin M → ℂ) {s : Fin N → ℂ}
    (hzh : HasZeroHead M s) (w_tilde : Fin (N + 2 * M - 2) → ℂ)
    (n : Fin (N + 2 * M - 2)) (hn : n.1 < M - 1) :
    receivedConvExtended d s w_tilde n = w_tilde n := by
  rw [receivedConvExtended_apply]
  have hsum :
      ∑ m : Fin M, d m * zeroExtendInt (ofdmExtendedSeq M s) ((n.1 : ℤ) - (m.1 : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hnm : m.1 ≤ n.1
    · have hcast : ((n.1 : ℤ) - (m.1 : ℤ)) = ((n.1 - m.1 : ℕ) : ℤ) := by omega
      rw [hcast, zeroExtendInt_ofNat]
      split_ifs with hlt
      · rw [ofdmExtendedSeq_apply]
        have hmod_lt : (n.1 - m.1) % N < M - 1 :=
          lt_of_le_of_lt (Nat.mod_le (n.1 - m.1) N) (by omega)
        have h0 : s ⟨(n.1 - m.1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ = 0 := hzh _ hmod_lt
        rw [h0, mul_zero]
      · rw [mul_zero]
    · rw [zeroExtendInt_of_neg (ofdmExtendedSeq M s) (by omega), mul_zero]
  rw [hsum, zero_add]

/-- Under `1 ≤ M ≤ N` and `HasZeroHead M s`, the last `M - 1` samples (`N + M - 1 ≤ n`) of
`\tilde{u}` contain zero target signal and equal pure noise `\tilde{w}_n` (eqs. (3), (5), and
Footnote 1). -/
theorem receivedConvExtended_eq_noise_tail {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (d : Fin M → ℂ) {s : Fin N → ℂ} (hzh : HasZeroHead M s)
    (w_tilde : Fin (N + 2 * M - 2) → ℂ)
    (n : Fin (N + 2 * M - 2)) (hn : N + M - 1 ≤ n.1) :
    receivedConvExtended d s w_tilde n = w_tilde n := by
  rw [receivedConvExtended_apply]
  have htail := ((hasZeroHead_iff_zeroHeadAndTail hM1 hMN s).mp hzh).2
  have hsum :
      ∑ m : Fin M, d m * zeroExtendInt (ofdmExtendedSeq M s) ((n.1 : ℤ) - (m.1 : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hm := m.2
    have hcast : ((n.1 : ℤ) - (m.1 : ℤ)) = ((n.1 - m.1 : ℕ) : ℤ) := by omega
    rw [hcast, zeroExtendInt_ofNat]
    split_ifs with hlt
    · rw [htail ⟨n.1 - m.1, hlt⟩ (by dsimp only; omega), mul_zero]
    · rw [mul_zero]
  rw [hsum, zero_add]

/-- Shifted `N`-sample receiver window `u_n = \sum_{m=0}^{M-1} d_m s'_{n - m + M - 1} + w_n`
starting at `\tilde{u}_{M-1}` (eq. (7)), where `s' = ofdmExtendedSeq M s`. -/
def receivedWindow {N M : ℕ} [NeZero N] (d : Fin M → ℂ) (s : Fin N → ℂ) (w : Fin N → ℂ)
    (n : Fin N) : ℂ :=
  (∑ m : Fin M,
    d m * zeroExtendInt (ofdmExtendedSeq M s) ((n.1 : ℤ) - (m.1 : ℤ) + ((M - 1 : ℕ) : ℤ))) + w n

theorem receivedWindow_def {N M : ℕ} [NeZero N] (d : Fin M → ℂ) (s : Fin N → ℂ) (w : Fin N → ℂ) :
    receivedWindow d s w = fun n : Fin N ↦
      (∑ m : Fin M,
        d m * zeroExtendInt (ofdmExtendedSeq M s) ((n.1 : ℤ) - (m.1 : ℤ) + ((M - 1 : ℕ) : ℤ))) +
        w n :=
  rfl

@[simp]
theorem receivedWindow_apply {N M : ℕ} [NeZero N] (d : Fin M → ℂ) (s : Fin N → ℂ) (w : Fin N → ℂ)
    (n : Fin N) :
    receivedWindow d s w n =
      (∑ m : Fin M,
        d m * zeroExtendInt (ofdmExtendedSeq M s) ((n.1 : ℤ) - (m.1 : ℤ) + ((M - 1 : ℕ) : ℤ))) +
        w n :=
  rfl

/-- `receivedWindow` is the exact shift `n \mapsto \tilde{u}_{M - 1 + n}` of `receivedConvExtended`
for `1 ≤ M`. -/
theorem receivedWindow_eq_receivedConvExtended_shift {N M : ℕ} [NeZero N] (hM1 : 1 ≤ M)
    (d : Fin M → ℂ) (s : Fin N → ℂ) (w_tilde : Fin (N + 2 * M - 2) → ℂ) (n : Fin N) :
    receivedWindow d s (fun k : Fin N ↦ w_tilde ⟨M - 1 + k.1, by have hk := k.2; omega⟩) n =
      receivedConvExtended d s w_tilde ⟨M - 1 + n.1, by have hn := n.2; omega⟩ := by
  simp only [receivedWindow_apply, receivedConvExtended_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  push_cast
  ring

end ReceivedModel

end Papers.arxiv_1312_2267
