module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xian Zhang, Xiang-Gen Xia, "OFDM
   Synthetic Aperture Radar Imaging with Sufficient Cyclic Prefix", arXiv:1306.3604 (v1),
   https://arxiv.org/abs/1306.3604, DOI: https://doi.org/10.1109/TGRS.2014.2322813. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1306_3604.Defs

/-!
# Subcarrier Weight Design, PAPR Extremal Sequences, and Sample Interpolation

Formalization of Section II-C of Zhang and Xia (`arXiv:1306.3604v1`):
- Cauchy-Schwarz optimality of constant-modulus subcarrier weights for minimizing noise
  enhancement under total transmit power `∑ |S_k|^2 = N`;
- Discrete peak-to-average power ratio (PAPR) bounds `1 ≤ PAPR(s) ≤ N`;
- Worst-case constant subcarrier weights (`PAPR = N`, Kronecker delta time-domain pulse);
- Best-case Zadoff-Chu sequences (`PAPR = 1`, CAZAC unimodularity in both frequency and time);
- Exact sample-point interpolation of arbitrary waveforms via normalized DFT weights.
-/

public section

namespace Papers.arxiv_1306_3604

open scoped BigOperators
open Complex Real Finset ZMod

/-! ### Noise-Enhancement Optimality of Constant-Modulus Weights -/

/-- Under the power constraint `∑_{k=0}^{N-1} ‖S_k‖^2 = N` with nonvanishing subcarriers,
the noise-enhancement factor `∑_{k=0}^{N-1} ‖S_k‖^{-2}` is at least `N`. -/
theorem noise_enhancement_lower_bound (N : ℕ) [NeZero N] (S : Fin N → ℂ)
    (hS : ∀ k : Fin N, S k ≠ 0) (hpow : ∑ k : Fin N, ‖S k‖ ^ 2 = (N : ℝ)) :
    (N : ℝ) ≤ ∑ k : Fin N, (‖S k‖ ^ 2)⁻¹ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin N))
    (fun k => ‖S k‖) (fun k => ‖S k‖⁻¹)
  have hlhs : (∑ k : Fin N, ‖S k‖ * ‖S k‖⁻¹) ^ 2 = (N : ℝ) ^ 2 := by
    have h1 : ∀ k ∈ (univ : Finset (Fin N)), ‖S k‖ * ‖S k‖⁻¹ = 1 := fun k _ =>
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hS k))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hrhs : ∑ k : Fin N, (‖S k‖⁻¹) ^ 2 = ∑ k : Fin N, (‖S k‖ ^ 2)⁻¹ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inv_pow]
  rw [hlhs, hpow, hrhs] at hcs
  nlinarith

/-- Under `∑_{k=0}^{N-1} ‖S_k‖^2 = N` with `S_k ≠ 0`, the noise-enhancement factor achieves its
minimum `N` if and only if all subcarrier weights have unit modulus (`‖S_k‖ = 1`). -/
theorem noise_enhancement_eq_iff_unimodular (N : ℕ) (S : Fin N → ℂ)
    (hS : ∀ k : Fin N, S k ≠ 0) (hpow : ∑ k : Fin N, ‖S k‖ ^ 2 = (N : ℝ)) :
    (∑ k : Fin N, (‖S k‖ ^ 2)⁻¹ = (N : ℝ)) ↔ ∀ k : Fin N, ‖S k‖ = 1 := by
  constructor
  · intro heq k
    have hsum_sq : ∑ j : Fin N, (‖S j‖ - ‖S j‖⁻¹) ^ 2 = 0 := by
      have hterm : ∀ j : Fin N,
          (‖S j‖ - ‖S j‖⁻¹) ^ 2 = ‖S j‖ ^ 2 - 2 + (‖S j‖ ^ 2)⁻¹ := fun j => by
        have hj : ‖S j‖ ≠ 0 := norm_ne_zero_iff.mpr (hS j)
        calc
          (‖S j‖ - ‖S j‖⁻¹) ^ 2 = ‖S j‖ ^ 2 - 2 * (‖S j‖ * ‖S j‖⁻¹) + (‖S j‖⁻¹) ^ 2 := by
            ring
          _ = ‖S j‖ ^ 2 - 2 + (‖S j‖ ^ 2)⁻¹ := by
            rw [mul_inv_cancel₀ hj, inv_pow]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpow, heq]
      ring
    have hzero : (‖S k‖ - ‖S k‖⁻¹) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum_sq k (Finset.mem_univ k)
    have hsub : ‖S k‖ - ‖S k‖⁻¹ = 0 := sq_eq_zero_iff.mp hzero
    have hinv : ‖S k‖ = ‖S k‖⁻¹ := sub_eq_zero.mp hsub
    have hk : ‖S k‖ ≠ 0 := norm_ne_zero_iff.mpr (hS k)
    have hsq1 : ‖S k‖ ^ 2 = 1 := by
      calc
        ‖S k‖ ^ 2 = ‖S k‖ * ‖S k‖ := sq _
        _ = ‖S k‖ * ‖S k‖⁻¹ := by nth_rw 2 [hinv]
        _ = 1 := mul_inv_cancel₀ hk
    have hnonneg : 0 ≤ ‖S k‖ := norm_nonneg _
    nlinarith
  · intro hunim
    have h1 : ∀ k ∈ (univ : Finset (Fin N)), (‖S k‖ ^ 2)⁻¹ = 1 := fun k _ => by
      rw [hunim k]; norm_num
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]

/-! ### Discrete Peak-to-Average Power Ratio (PAPR) Bounds -/

/-- Discrete mean power `(1 / N) ∑_{i=0}^{N-1} ‖s_i‖^2` of an `N`-point sequence. -/
noncomputable def discreteMeanPower (N : ℕ) [NeZero N] (s : ZMod N → ℂ) : ℝ :=
  (∑ i : ZMod N, ‖s i‖ ^ 2) / (N : ℝ)

/-- Discrete peak instantaneous power `max_i ‖s_i‖^2` of an `N`-point sequence. -/
noncomputable def discretePeakPower (N : ℕ) [NeZero N] (s : ZMod N → ℂ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (fun i : ZMod N => ‖s i‖ ^ 2)

/-- Discrete peak-to-average power ratio `PAPR(s) = max_i ‖s_i‖^2 / mean_power(s)`. -/
noncomputable def discretePAPR (N : ℕ) [NeZero N] (s : ZMod N → ℂ) : ℝ :=
  discretePeakPower N s / discreteMeanPower N s

lemma discreteMeanPower_pos (N : ℕ) [NeZero N] (s : ZMod N → ℂ) (hs : ∃ i : ZMod N, s i ≠ 0) :
    0 < discreteMeanPower N s := by
  rcases hs with ⟨i₀, hi₀⟩
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hterm : 0 < ‖s i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
  have hsum : 0 < ∑ i : ZMod N, ‖s i‖ ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, hterm⟩
  exact div_pos hsum hN

/-- For every nonzero `N`-point sequence, `1 ≤ PAPR(s)`. -/
theorem discretePAPR_ge_one (N : ℕ) [NeZero N] (s : ZMod N → ℂ) (hs : ∃ i : ZMod N, s i ≠ 0) :
    1 ≤ discretePAPR N s := by
  have hmean : 0 < discreteMeanPower N s := discreteMeanPower_pos N s hs
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [discretePAPR, one_le_div hmean, discreteMeanPower, div_le_iff₀ hN]
  have hle : ∑ i : ZMod N, ‖s i‖ ^ 2 ≤ ∑ _i : ZMod N, discretePeakPower N s :=
    Finset.sum_le_sum fun i _ =>
      Finset.le_sup' (fun j : ZMod N => ‖s j‖ ^ 2) (Finset.mem_univ i)
  simpa [Finset.sum_const, ZMod.card, nsmul_eq_mul, mul_comm] using hle

/-- For every nonzero `N`-point sequence, `PAPR(s) ≤ N`. -/
theorem discretePAPR_le_N (N : ℕ) [NeZero N] (s : ZMod N → ℂ) (hs : ∃ i : ZMod N, s i ≠ 0) :
    discretePAPR N s ≤ (N : ℝ) := by
  have hmean : 0 < discreteMeanPower N s := discreteMeanPower_pos N s hs
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [discretePAPR, div_le_iff₀ hmean, discreteMeanPower]
  have hpeak : discretePeakPower N s ≤ ∑ j : ZMod N, ‖s j‖ ^ 2 := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
    exact Finset.single_le_sum (fun j _ => sq_nonneg (‖s j‖)) (Finset.mem_univ i)
  calc
    discretePeakPower N s ≤ ∑ j : ZMod N, ‖s j‖ ^ 2 := hpeak
    _ = (N : ℝ) * ((∑ j : ZMod N, ‖s j‖ ^ 2) / (N : ℝ)) := by
      field_simp [ne_of_gt hN]

/-! ### Worst-Case Constant Subcarrier Weights (`PAPR = N`) -/

private lemma sum_stdAddChar_mul_eq_ite (N : ℕ) [NeZero N] (n : ZMod N) :
    (∑ k : ZMod N, stdAddChar (k * n)) = if n = 0 then (N : ℂ) else 0 := by
  split_ifs with hn
  · subst hn
    simp [ZMod.card]
  · have hprim : (stdAddChar (N := N)).IsPrimitive := ZMod.isPrimitive_stdAddChar N
    have hmul : (fun k : ZMod N => stdAddChar (k * n)) =
        fun k : ZMod N => (stdAddChar.mulShift n) k := by
      ext k; simp [AddChar.mulShift_apply, mul_comm]
    rw [hmul]
    exact AddChar.sum_eq_zero_of_ne_one (hprim hn)

/-- Constant subcarrier weights `S_k = c` yield a Kronecker delta sequence under normalized IDFT:
`s_0 = c √N` and `s_i = 0` for `i ≠ 0`. -/
theorem constant_weights_idft (N : ℕ) [NeZero N] (c : ℂ) (i : ZMod N) :
    normIdft N (fun _ : ZMod N => c) i = if i = 0 then c * (Real.sqrt (N : ℝ) : ℂ) else 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [normIdft_apply, ZMod.invDFT_apply]
  simp only [smul_eq_mul, ← Finset.sum_mul, sum_stdAddChar_mul_eq_ite]
  split_ifs with hi
  · calc
      (Real.sqrt (N : ℝ) : ℂ) * ((N : ℂ)⁻¹ * ((N : ℂ) * c)) =
          (Real.sqrt (N : ℝ) : ℂ) * c := by
        rw [← mul_assoc ((N : ℂ)⁻¹), inv_mul_cancel₀ hNne, one_mul]
      _ = c * (Real.sqrt (N : ℝ) : ℂ) := mul_comm _ _
  · simp

/-- Constant nonzero subcarrier weights achieve the worst-case discrete PAPR equal to `N`. -/
theorem constant_weights_papr_eq_N (N : ℕ) [NeZero N] (c : ℂ) (hc : c ≠ 0) :
    discretePAPR N (normIdft N (fun _ : ZMod N => c)) = (N : ℝ) := by
  set s := normIdft N (fun _ : ZMod N => c)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h0 : ‖s 0‖ ^ 2 = ‖c‖ ^ 2 * (N : ℝ) := by
    simp only [s, constant_weights_idft, ↓reduceIte, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hne : ∀ i : ZMod N, i ≠ 0 → ‖s i‖ ^ 2 = 0 := fun i hi => by
    dsimp only [s]
    rw [constant_weights_idft, ite_eq_right_iff.mpr fun h => absurd h hi]
    norm_num
  have hsum : ∑ i : ZMod N, ‖s i‖ ^ 2 = ‖c‖ ^ 2 * (N : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · exact h0
    · intro i _ hi; exact hne i hi
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  have hpeak : discretePeakPower N s = ‖c‖ ^ 2 * (N : ℝ) := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
      by_cases hi : i = 0
      · subst hi; exact le_of_eq h0
      · rw [hne i hi]; positivity
    · rw [← h0]
      exact Finset.le_sup' (fun j : ZMod N => ‖s j‖ ^ 2) (Finset.mem_univ 0)
  have hmean : discreteMeanPower N s = ‖c‖ ^ 2 := by
    rw [discreteMeanPower, hsum, mul_div_cancel_right₀ _ (ne_of_gt hNpos)]
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [discretePAPR, hpeak, hmean, mul_div_cancel_left₀ _ hc2]

/-! ### Best-Case Zadoff-Chu Sequences (`PAPR = 1`) -/

/-- Standard Zadoff-Chu sequence of length `N` and root `u`:
`S_k = exp(-j π u k (k + c_f) / N)` where `c_f = N mod 2` (Section II-C, line 696). -/
noncomputable def zadoffChuSeq (N u : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * (u : ℂ) * (k : ℂ) *
    ((k : ℂ) + ((N % 2 : ℕ) : ℂ)) / (N : ℂ))

/-- Every Zadoff-Chu sample has unit modulus `‖S_k‖ = 1`. -/
theorem zadoffChuSeq_norm (N u : ℕ) (k : ℤ) : ‖zadoffChuSeq N u k‖ = 1 := by
  unfold zadoffChuSeq
  have hre : (-Real.pi * Complex.I * (u : ℂ) * (k : ℂ) *
      ((k : ℂ) + ((N % 2 : ℕ) : ℂ)) / (N : ℂ)).re = 0 := by
    have h1 : (-Real.pi * Complex.I * (u : ℂ) * (k : ℂ) *
        ((k : ℂ) + ((N % 2 : ℕ) : ℂ)) / (N : ℂ)) =
        (((-Real.pi * (u : ℝ) * (k : ℝ) * ((k : ℝ) + ((N % 2 : ℕ) : ℝ)) / (N : ℝ)) : ℝ) : ℂ) *
          Complex.I := by
      push_cast; ring
    rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- The Zadoff-Chu sequence is strictly `N`-periodic in `k ∈ ℤ`. -/
theorem zadoffChuSeq_periodic (N u : ℕ) [NeZero N] (k : ℤ) :
    zadoffChuSeq N u (k + (N : ℤ)) = zadoffChuSeq N u k := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have heven : ∃ m : ℤ, (2 : ℤ) * k + (N : ℤ) + ((N % 2 : ℕ) : ℤ) = 2 * m := by
    refine ⟨k + ((N / 2 : ℕ) : ℤ) + ((N % 2 : ℕ) : ℤ), ?_⟩
    omega
  rcases heven with ⟨m, hm⟩
  have hmC : (2 : ℂ) * (k : ℂ) + (N : ℂ) + ((N % 2 : ℕ) : ℂ) = 2 * (m : ℂ) := by
    have h := congrArg (fun z : ℤ => (z : ℂ)) hm
    push_cast at h
    exact h
  unfold zadoffChuSeq
  have hexp_diff :
      (-Real.pi * Complex.I * (u : ℂ) * ((k + (N : ℤ) : ℤ) : ℂ) *
          (((k + (N : ℤ) : ℤ) : ℂ) + ((N % 2 : ℕ) : ℂ)) / (N : ℂ)) =
      (-Real.pi * Complex.I * (u : ℂ) * (k : ℂ) *
          ((k : ℂ) + ((N % 2 : ℕ) : ℂ)) / (N : ℂ)) +
        ((-((u : ℤ) * m) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      -Real.pi * Complex.I * (u : ℂ) * ((k + (N : ℤ) : ℤ) : ℂ) *
          (((k + (N : ℤ) : ℤ) : ℂ) + ((N % 2 : ℕ) : ℂ)) / (N : ℂ)
        = (-Real.pi * Complex.I * (u : ℂ) * (k : ℂ) *
            ((k : ℂ) + ((N % 2 : ℕ) : ℂ)) / (N : ℂ)) +
          (-Real.pi * Complex.I * (u : ℂ) *
            ((2 : ℂ) * (k : ℂ) + (N : ℂ) + ((N % 2 : ℕ) : ℂ))) * ((N : ℂ) / (N : ℂ)) := by
          push_cast; ring
      _ = (-Real.pi * Complex.I * (u : ℂ) * (k : ℂ) *
            ((k : ℂ) + ((N % 2 : ℕ) : ℂ)) / (N : ℂ)) +
          ((-((u : ℤ) * m) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [div_self hNne, mul_one, hmC]
          push_cast; ring
  rw [hexp_diff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Periodic Zadoff-Chu sequence viewed on `ZMod N`. -/
noncomputable def zadoffChuZMod (N u : ℕ) (k : ZMod N) : ℂ :=
  zadoffChuSeq N u (k.val : ℤ)

private lemma zadoffChuZMod_eq_int (N u : ℕ) [NeZero N] (k : ℤ) :
    zadoffChuZMod N u (k : ZMod N) = zadoffChuSeq N u k := by
  unfold zadoffChuZMod
  have hmod : (((k : ZMod N).val : ℤ)) = k % (N : ℤ) := by
    rw [ZMod.val_intCast]
  rw [hmod]
  have hdiv : k = k % (N : ℤ) + (k / (N : ℤ)) * (N : ℤ) := by
    linarith [Int.mul_ediv_add_emod k (N : ℤ)]
  have hper : ∀ q : ℤ, zadoffChuSeq N u (k % (N : ℤ) + q * (N : ℤ)) =
      zadoffChuSeq N u (k % (N : ℤ)) := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : k % (N : ℤ) + ((n + 1 : ℤ) * (N : ℤ)) =
          (k % (N : ℤ) + n * (N : ℤ)) + (N : ℤ) := by ring
      rw [h1, zadoffChuSeq_periodic, ih]
    | pred n ih =>
      have h1 : (k % (N : ℤ) + (-n : ℤ) * (N : ℤ)) =
          (k % (N : ℤ) + (-n - 1 : ℤ) * (N : ℤ)) + (N : ℤ) := by ring
      have h2 := zadoffChuSeq_periodic N u (k % (N : ℤ) + (-n - 1 : ℤ) * (N : ℤ))
      rw [← h1] at h2
      rw [← h2, ih]
  conv_rhs => rw [hdiv, hper]

private lemma zadoffChuSeq_mul_star_shift (N u : ℕ) [NeZero N] (l r : ℤ) :
    zadoffChuSeq N u (l + r) * star (zadoffChuSeq N u l) =
      zadoffChuSeq N u r * stdAddChar (-((u : ZMod N) * (r : ZMod N) * (l : ZMod N))) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold zadoffChuSeq
  rw [Complex.star_def, ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (-Real.pi * Complex.I * (u : ℂ) * (l : ℂ) *
      ((l : ℂ) + ((N % 2 : ℕ) : ℂ)) / (N : ℂ)) =
      Real.pi * Complex.I * (u : ℂ) * (l : ℂ) *
        ((l : ℂ) + ((N % 2 : ℕ) : ℂ)) / (N : ℂ) := by
    simp [Complex.conj_ofReal]
  rw [hconj, ← Complex.exp_add]
  have hchar : stdAddChar (-((u : ZMod N) * (r : ZMod N) * (l : ZMod N))) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((-( (u : ℤ) * r * l ) : ℤ) : ℂ) / (N : ℂ)) := by
    have hcast : (-((u : ZMod N) * (r : ZMod N) * (l : ZMod N))) =
        ((-( (u : ℤ) * r * l ) : ℤ) : ZMod N) := by
      push_cast; ring
    rw [hcast, ZMod.stdAddChar_coe]
  rw [hchar, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hNne]
  ring

/-- When `gcd(u, N) = 1`, the normalized IDFT of a Zadoff-Chu sequence is unimodular
(`‖s_i‖ = 1` for every `i`), i.e. Zadoff-Chu sequences are CAZAC. -/
theorem zadoffChuZMod_idft_norm (N u : ℕ) [NeZero N] (hu : Nat.Coprime u N) (i : ZMod N) :
    ‖normIdft N (zadoffChuZMod N u) i‖ = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  suffices hsq : ‖normIdft N (zadoffChuZMod N u) i‖ ^ 2 = 1 by
    have hnn : 0 ≤ ‖normIdft N (zadoffChuZMod N u) i‖ := norm_nonneg _
    nlinarith
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_inj,
    Complex.normSq_eq_conj_mul_self, mul_comm, Complex.ofReal_one]
  have hterm : normIdft N (zadoffChuZMod N u) i =
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
        ∑ k : ZMod N, stdAddChar (k * i) * zadoffChuZMod N u k := by
    rw [normIdft_apply, ZMod.invDFT_apply]
    simp only [smul_eq_mul]
    have hsqN : (Real.sqrt (N : ℝ) : ℂ) * (N : ℂ)⁻¹ = (Real.sqrt (N : ℝ) : ℂ)⁻¹ := by
      have h1 : (N : ℂ) = (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
          ← Complex.ofReal_natCast]
      have hsr : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hNpos))
      rw [h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsr, one_mul]
    rw [← mul_assoc, hsqN]
  rw [hterm, ← Complex.star_def]
  have hstar : star (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
      ∑ l : ZMod N, stdAddChar (l * i) * zadoffChuZMod N u l) =
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
        ∑ l : ZMod N, stdAddChar (-(l * i)) * star (zadoffChuZMod N u l) := by
    simp only [star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal, map_sum]
    rw [mul_comm]
    refine congrArg (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ·) (Finset.sum_congr rfl fun l _ => ?_)
    rw [map_mul (starRingEnd ℂ)]
    refine congrArg (· * (starRingEnd ℂ) (zadoffChuZMod N u l)) ?_
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
      ← AddChar.map_neg_eq_inv]
  rw [hstar]
  have hpre : (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
      ∑ k : ZMod N, stdAddChar (k * i) * zadoffChuZMod N u k) *
      (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
        ∑ l : ZMod N, stdAddChar (-(l * i)) * star (zadoffChuZMod N u l)) =
      (N : ℂ)⁻¹ * ∑ l : ZMod N, ∑ r : ZMod N,
        (zadoffChuZMod N u (l + r) * star (zadoffChuZMod N u l)) * stdAddChar (r * i) := by
    have hinvN : ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
        ← Complex.ofReal_natCast]
    calc
      (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
          ∑ k : ZMod N, stdAddChar (k * i) * zadoffChuZMod N u k) *
        (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
          ∑ l : ZMod N, stdAddChar (-(l * i)) * star (zadoffChuZMod N u l))
        = (N : ℂ)⁻¹ * ∑ l : ZMod N, ∑ k : ZMod N,
            (zadoffChuZMod N u k * star (zadoffChuZMod N u l)) *
              stdAddChar ((k - l) * i) := by
          rw [← hinvN, mul_mul_mul_comm, Finset.sum_mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
          ring
      _ = (N : ℂ)⁻¹ * ∑ l : ZMod N, ∑ r : ZMod N,
            (zadoffChuZMod N u (l + r) * star (zadoffChuZMod N u l)) * stdAddChar (r * i) := by
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          refine Fintype.sum_equiv (Equiv.subRight l) _ _ fun k => ?_
          simp [Equiv.subRight_apply]
  rw [hpre]
  have hinner : ∀ l r : ZMod N,
      zadoffChuZMod N u (l + r) * star (zadoffChuZMod N u l) =
        zadoffChuZMod N u r * stdAddChar (-((u : ZMod N) * r * l)) := fun l r => by
    have hlr : (l + r : ZMod N) = (((l.val : ℤ) + (r.val : ℤ) : ℤ) : ZMod N) := by
      push_cast; simp
    rw [hlr, zadoffChuZMod_eq_int]
    change zadoffChuSeq N u ((l.val : ℤ) + (r.val : ℤ)) *
      star (zadoffChuSeq N u (l.val : ℤ)) = _
    rw [zadoffChuSeq_mul_star_shift]
    congr 2
    simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hsum_r : ∀ r : ZMod N,
      (∑ l : ZMod N, (zadoffChuZMod N u r * stdAddChar (-((u : ZMod N) * r * l))) *
        stdAddChar (r * i)) =
      if r = 0 then (N : ℂ) else 0 := by
    intro r
    have hfac : (∑ l : ZMod N, (zadoffChuZMod N u r * stdAddChar (-((u : ZMod N) * r * l))) *
        stdAddChar (r * i)) =
        zadoffChuZMod N u r * stdAddChar (r * i) *
          ∑ l : ZMod N, stdAddChar (l * (-((u : ZMod N) * r))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hcomm : -((u : ZMod N) * r * l) = l * (-((u : ZMod N) * r)) := by ring
      rw [hcomm]; ring
    rw [hfac, sum_stdAddChar_mul_eq_ite]
    have hu_unit : IsUnit (u : ZMod N) := (ZMod.isUnit_iff_coprime u N).mpr hu
    have hzero_iff : (-((u : ZMod N) * r) = 0) ↔ r = 0 := by
      rw [neg_eq_zero, hu_unit.mul_right_eq_zero]
    by_cases hr : r = 0
    · subst hr
      simp [zadoffChuZMod, zadoffChuSeq]
    · have hne : -((u : ZMod N) * r) ≠ 0 := mt hzero_iff.mp hr
      simp [hr, hne]
  simp_rw [hsum_r, Finset.sum_ite_eq', Finset.mem_univ, ite_true, inv_mul_cancel₀ hNne]

/-- Zadoff-Chu sequences with `gcd(u, N) = 1` achieve the minimum possible discrete PAPR of `1`. -/
theorem zadoffChuZMod_papr_eq_one (N u : ℕ) [NeZero N] (hu : Nat.Coprime u N) :
    discretePAPR N (normIdft N (zadoffChuZMod N u)) = 1 := by
  set s := normIdft N (zadoffChuZMod N u)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h1 : ∀ i : ZMod N, ‖s i‖ ^ 2 = 1 := fun i => by
    rw [zadoffChuZMod_idft_norm N u hu i]; norm_num
  have hsum : ∑ i : ZMod N, ‖s i‖ ^ 2 = (N : ℝ) := by
    simp only [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have hpeak : discretePeakPower N s = 1 := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => le_of_eq (h1 i)
    · have hle := Finset.le_sup' (fun j : ZMod N => ‖s j‖ ^ 2) (Finset.mem_univ (0 : ZMod N))
      rw [h1] at hle
      exact hle
  have hmean : discreteMeanPower N s = 1 := by
    rw [discreteMeanPower, hsum, div_self (ne_of_gt hNpos)]
  rw [discretePAPR, hpeak, hmean, div_one]

/-! ### Exact Discrete Sample Interpolation of Arbitrary Waveforms -/

private lemma samplingInterval_val (P : SarOfdmParams) : P.samplingInterval = 1 / P.B := rfl
private lemma symbolDuration_val (P : SarOfdmParams) :
    P.symbolDuration = (P.N : ℝ) * P.samplingInterval := rfl
private lemma subcarrierSpacing_val (P : SarOfdmParams) :
    P.subcarrierSpacing = P.B / (P.N : ℝ) := rfl
private lemma guardInterval_val (P : SarOfdmParams) :
    P.guardInterval = ((P.M - 1 : ℕ) : ℝ) * P.samplingInterval := rfl
private lemma ofdmBasebandPulse_val (N : ℕ) (df T Tgi : ℝ) (S : Fin N → ℂ) (t : ℝ) :
    ofdmBasebandPulse N df T Tgi S t =
      if 0 ≤ t ∧ t ≤ T + Tgi then
        ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
          ∑ k : Fin N, S k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (df : ℂ) * (t : ℂ))
      else 0 := rfl

/-- Given any waveform `s' : ℝ → ℂ` sampled at `t_i = i * T / N` (`0 ≤ i < N`), setting
`S = normDft(s)` reproduces `s(i * T_s) = s'(i * T / N)` at every sample instant `0 ≤ i < N`
(Section II-C, lines 707-714). -/
theorem ofdmBasebandPulse_sample_interp (P : SarOfdmParams) [NeZero P.N] (s' : ℝ → ℂ)
    (i : Fin P.N) :
    let sVec : ZMod P.N → ℂ := fun n => s' ((n.val : ℝ) * P.symbolDuration / (P.N : ℝ))
    let S : Fin P.N → ℂ := fun k => normDft P.N sVec (k.val : ZMod P.N)
    ofdmBasebandPulse P.N P.subcarrierSpacing P.symbolDuration P.guardInterval S
      ((i.val : ℝ) * P.samplingInterval) =
      s' ((i.val : ℝ) * P.symbolDuration / (P.N : ℝ)) := by
  intro sVec S
  have hBne : P.B ≠ 0 := ne_of_gt P.hB
  have hNneC : (P.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt P.hN)
  have hTs_nn : 0 ≤ P.samplingInterval := by
    rw [samplingInterval_val]
    exact div_nonneg zero_le_one (le_of_lt P.hB)
  have ht_lo : 0 ≤ (i.val : ℝ) * P.samplingInterval := mul_nonneg (Nat.cast_nonneg _) hTs_nn
  have ht_hi : (i.val : ℝ) * P.samplingInterval ≤ P.symbolDuration + P.guardInterval := by
    rw [symbolDuration_val, guardInterval_val]
    have hi_le : (i.val : ℝ) ≤ (P.N : ℝ) + ((P.M - 1 : ℕ) : ℝ) := by
      have : i.val ≤ P.N + (P.M - 1) := le_trans (Nat.le_of_lt i.isLt) (Nat.le_add_right _ _)
      exact_mod_cast this
    calc
      (i.val : ℝ) * P.samplingInterval ≤
          ((P.N : ℝ) + ((P.M - 1 : ℕ) : ℝ)) * P.samplingInterval :=
        mul_le_mul_of_nonneg_right hi_le hTs_nn
      _ = (P.N : ℝ) * P.samplingInterval + ((P.M - 1 : ℕ) : ℝ) * P.samplingInterval := by ring
  rw [ofdmBasebandPulse_val, ite_eq_left_iff.mpr fun h => absurd ⟨ht_lo, ht_hi⟩ h]
  have hexp : ∀ k : Fin P.N,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (P.subcarrierSpacing : ℂ) *
        (((i.val : ℝ) * P.samplingInterval : ℝ) : ℂ)) =
      stdAddChar ((k.val : ZMod P.N) * (i.val : ZMod P.N)) := by
    intro k
    have hprod : (2 * Real.pi * Complex.I * (k : ℂ) * (P.subcarrierSpacing : ℂ) *
        (((i.val : ℝ) * P.samplingInterval : ℝ) : ℂ)) =
        2 * Real.pi * Complex.I * (((k.val * i.val : ℕ) : ℤ) : ℂ) / (P.N : ℂ) := by
      rw [subcarrierSpacing_val, samplingInterval_val]
      push_cast
      field_simp [hBne, hNneC]
    rw [hprod, ← ZMod.stdAddChar_coe]
    congr 1
    push_cast
    rfl
  have hsum :
      ((Real.sqrt (P.N : ℝ) : ℂ)⁻¹) *
        ∑ k : Fin P.N, S k *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (P.subcarrierSpacing : ℂ) *
            (((i.val : ℝ) * P.samplingInterval : ℝ) : ℂ)) =
      normIdft P.N (normDft P.N sVec) (i.val : ZMod P.N) := by
    simp_rw [hexp]
    rw [normIdft_apply, ZMod.invDFT_apply]
    simp only [smul_eq_mul]
    have hfin_zmod :
        (∑ k : Fin P.N, S k * stdAddChar ((k.val : ZMod P.N) * (i.val : ZMod P.N))) =
        ∑ k : ZMod P.N, stdAddChar (k * (i.val : ZMod P.N)) * normDft P.N sVec k := by
      refine Finset.sum_bij (fun (k : Fin P.N) _ => (k.val : ZMod P.N))
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ _ k₂ _ h => Fin.ext (by
          have h1 := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt k₁.isLt, ZMod.val_natCast_of_lt k₂.isLt] at h1))
        (fun z _ => ⟨⟨z.val, ZMod.val_lt z⟩, Finset.mem_univ _, ZMod.natCast_zmod_val z⟩)
        (fun k _ => by dsimp only [S]; rw [mul_comm])
    rw [hfin_zmod]
    have hsqN : (Real.sqrt (P.N : ℝ) : ℂ) * (P.N : ℂ)⁻¹ = (Real.sqrt (P.N : ℝ) : ℂ)⁻¹ := by
      have hnn : (0 : ℝ) ≤ (P.N : ℝ) := Nat.cast_nonneg P.N
      have h1 : (P.N : ℂ) = (Real.sqrt (P.N : ℝ) : ℂ) * (Real.sqrt (P.N : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn, ← Complex.ofReal_natCast]
      have hsr : (Real.sqrt (P.N : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr P.hN)))
      rw [h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsr, one_mul]
    rw [← mul_assoc, hsqN]
  rw [hsum]
  have hid : normIdft P.N (normDft P.N sVec) = sVec := by
    ext n
    have hfun : (fun k => ((Real.sqrt (P.N : ℝ) : ℂ)⁻¹) * ZMod.dft sVec k) =
        ((Real.sqrt (P.N : ℝ) : ℂ)⁻¹) • ZMod.dft sVec := rfl
    rw [normIdft_apply, normDft_def, hfun, _root_.map_smul, ZMod.dft.symm_apply_apply]
    have hsr : (Real.sqrt (P.N : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr P.hN)))
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsr, one_mul]
  rw [hid]
  dsimp only [sVec]
  rw [ZMod.val_natCast_of_lt i.isLt]

end Papers.arxiv_1306_3604
