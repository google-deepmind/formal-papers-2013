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
# OFDM SAR Range Compression with Sufficient and Insufficient Cyclic Prefix

Formalization of the range-compression theory from Section II-B of Zhang and Xia
(`arXiv:1306.3604v1`), covering:
- Toeplitz band matrix representation of the truncated discrete-time received signal;
- equivalence to circular convolution with the cyclically shifted OFDM block when `M ≤ N`;
- frequency-domain channel diagonalization and cyclic-shift phase modulation;
- zero-IRCI and zero-range-sidelobe recovery of the weighting RCS vector with processing gain
  `√N`, together with unitary noise-power preservation for unimodular weights;
- time-bandwidth product comparison bounds `N < N + M - 1 < 2 * N` for `1 < M ≤ N`;
- range-cell folding modulo `N` when `N < M`.
-/

public section

namespace Papers.arxiv_1306_3604

open scoped BigOperators Matrix
open Complex Real ZMod

/-! ### Private Algebraic and Character Orthogonality Helpers -/

private lemma sqrt_natCast_ne_zero {N : ℕ} [NeZero N] :
    (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hN)

private lemma inv_sqrt_mul_inv_sqrt {N : ℕ} :
    ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
  rw [← mul_inv]
  congr 1
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg N)
  exact_mod_cast hsq

private lemma sum_stdAddChar_mul_eq_ite {N : ℕ} [NeZero N] (t : ZMod N) :
    ∑ c : ZMod N, stdAddChar (t * c) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with ht
  · subst ht
    simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ht)

private lemma star_stdAddChar {N : ℕ} [NeZero N] (y : ZMod N) :
    star (stdAddChar y) = stdAddChar (-y) := by
  rw [← ZMod.natCast_zmod_val y, ← Int.cast_natCast (y.val), ← Int.cast_neg,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← starRingEnd_apply, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast, Int.cast_neg, Int.cast_natCast]
  ring

private lemma exp_periodic_of_intCast_eq {N : ℕ} [NeZero N] (k : Fin N) {i₁ i₂ : ℤ}
    (h : (i₁ : ZMod N) = (i₂ : ZMod N)) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (i₁ : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (i₂ : ℂ) / (N : ℂ)) := by
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub i₁ i₂ N).mp h
  have hi : (i₁ : ℂ) = (i₂ : ℂ) - (N : ℂ) * (q : ℂ) := by
    have hq' : (i₂ : ℂ) - (i₁ : ℂ) = (N : ℂ) * (q : ℂ) := by exact_mod_cast hq
    linear_combination -hq'
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hexp :
      2 * Real.pi * Complex.I * (k : ℂ) * (i₁ : ℂ) / (N : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) * (i₂ : ℂ) / (N : ℂ) +
          ((-(k.1 * q) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hi]
    push_cast
    field_simp [hN]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma ofdmSampleWithCp_eq_of_intCast_eq {N L : ℕ} [NeZero N] (S : Fin N → ℂ)
    {i₁ i₂ : ℤ} (h1 : 0 ≤ i₁ ∧ i₁ < (N + L : ℕ)) (h2 : 0 ≤ i₂ ∧ i₂ < (N + L : ℕ))
    (heq : (i₁ : ZMod N) = (i₂ : ZMod N)) :
    ofdmSampleWithCp N L S i₁ = ofdmSampleWithCp N L S i₂ := by
  simp only [ofdmSampleWithCp_def, h1, h2, and_self, ite_true]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [exp_periodic_of_intCast_eq k heq]

private lemma sum_zmod_ite_lt {N M : ℕ} [NeZero N] (hMN : M ≤ N) (f : Fin M → ℂ) :
    (∑ m' : ZMod N, if h : m'.val < M then f ⟨m'.val, h⟩ else 0) = ∑ m : Fin M, f m := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun m' : ZMod N => m'.val < M))]
  · symm
    refine Finset.sum_bij
      (fun m _ => ((m.1 : ℕ) : ZMod N))
      (fun m _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        exact m.2⟩)
      (fun m₁ _ m₂ _ h => ?_)
      (fun m' hm' => ?_)
      (fun m _ => ?_)
    · have h1 : (((m₁.1 : ℕ) : ZMod N)).val = m₁.1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have h2 : (((m₂.1 : ℕ) : ZMod N)).val = m₂.1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      ext
      rw [← h1, ← h2, h]
    · obtain ⟨_, hm'⟩ := Finset.mem_filter.mp hm'
      exact ⟨⟨m'.val, hm'⟩, Finset.mem_univ _, ZMod.natCast_zmod_val m'⟩
    · have hval : (((m.1 : ℕ) : ZMod N)).val = m.1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hlt : (((m.1 : ℕ) : ZMod N)).val < M := by omega
      simp only [hlt, dite_true]
      congr 1
      ext
      exact hval.symm
  · intro m' _ hm'
    have hnot : ¬ m'.val < M := fun h => hm' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [hnot, dite_false]

private lemma normDft_add {N : ℕ} [NeZero N] (x y : ZMod N → ℂ) :
    normDft N (x + y) = normDft N x + normDft N y := by
  ext k
  simp only [normDft_apply, Pi.add_apply, map_add, mul_add]

private lemma normDft_smul {N : ℕ} [NeZero N] (c : ℂ) (x : ZMod N → ℂ) :
    normDft N (c • x) = c • normDft N x := by
  ext k
  simp only [normDft_apply, Pi.smul_apply, smul_eq_mul, LinearEquiv.map_smul, mul_left_comm]

private lemma normIdft_add {N : ℕ} [NeZero N] (X Y : ZMod N → ℂ) :
    normIdft N (X + Y) = normIdft N X + normIdft N Y := by
  ext n
  simp only [normIdft_apply, Pi.add_apply, map_add, mul_add]

private lemma normIdft_smul {N : ℕ} [NeZero N] (c : ℂ) (X : ZMod N → ℂ) :
    normIdft N (c • X) = c • normIdft N X := by
  ext n
  simp only [normIdft_apply, Pi.smul_apply, smul_eq_mul, LinearEquiv.map_smul, mul_left_comm]

private lemma normDft_shiftedOfdmBlock_aux {N M : ℕ} [NeZero N] (S : Fin N → ℂ) (k : ZMod N) :
    let s := ofdmSample N M S
    normDft N (shiftedOfdmBlock N M s) k =
      S ⟨k.val, ZMod.val_lt k⟩ *
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)) := by
  intro s
  simp only [normDft_apply, ZMod.dft_apply, smul_eq_mul, shiftedOfdmBlock_apply]
  have hsum :
      ∑ c : ZMod N,
        stdAddChar (-(c * k)) * ofdmSample N M S ((c.val : ℤ) + ((M - 1 : ℕ) : ℤ)) =
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
        ∑ l : Fin N,
          S l *
            Complex.exp
              (2 * Real.pi * Complex.I * (l : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)) *
              ∑ c : ZMod N, stdAddChar (((l.1 : ZMod N) - k) * c) := by
    have hterm : ∀ c : ZMod N,
        stdAddChar (-(c * k)) * ofdmSample N M S ((c.val : ℤ) + ((M - 1 : ℕ) : ℤ)) =
          ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
            ∑ l : Fin N,
              S l *
                Complex.exp
                  (2 * Real.pi * Complex.I * (l : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)) *
                  stdAddChar (((l.1 : ZMod N) - k) * c) := by
      intro c
      have hc : c.val < N := ZMod.val_lt c
      have hcond : 0 ≤ (c.val : ℤ) + ((M - 1 : ℕ) : ℤ) ∧
          (c.val : ℤ) + ((M - 1 : ℕ) : ℤ) < (N + (M - 1) : ℕ) := by
        omega
      simp only [ofdmSample_def, ofdmSampleWithCp_def, hcond, and_self, ite_true,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hchar1 : stdAddChar (-(c * k)) =
          Complex.exp (-2 * Real.pi * Complex.I * (c.val : ℂ) * (k.val : ℂ) / (N : ℂ)) := by
        have hcast : -(c * k) = (((-(c.val : ℤ) * (k.val : ℤ)) : ℤ) : ZMod N) := by
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          ring
        rw [hcast, ZMod.stdAddChar_coe]
        congr 1
        push_cast
        ring
      have hchar2 : stdAddChar (((l.1 : ZMod N) - k) * c) =
          Complex.exp
            (2 * Real.pi * Complex.I * ((l.1 : ℂ) - (k.val : ℂ)) * (c.val : ℂ) / (N : ℂ)) := by
        have hcast : ((l.1 : ZMod N) - k) * c =
            (((((l.1 : ℤ) - (k.val : ℤ)) * (c.val : ℤ)) : ℤ) : ZMod N) := by
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [hcast, ZMod.stdAddChar_coe]
        congr 1
        push_cast
        ring
      rw [hchar1, hchar2]
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hexp :
          -2 * Real.pi * Complex.I * (c.val : ℂ) * (k.val : ℂ) / (N : ℂ) +
            2 * Real.pi * Complex.I * (l : ℂ) * (((c.val : ℤ) + ((M - 1 : ℕ) : ℤ) : ℤ) : ℂ) /
              (N : ℂ) =
          2 * Real.pi * Complex.I * (l : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ) +
            2 * Real.pi * Complex.I * ((l.1 : ℂ) - (k.val : ℂ)) * (c.val : ℂ) / (N : ℂ) := by
        push_cast
        field_simp [hN]
        ring
      calc
        Complex.exp (-2 * Real.pi * Complex.I * (c.val : ℂ) * (k.val : ℂ) / (N : ℂ)) *
            (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
              (S l *
                Complex.exp
                  (2 * Real.pi * Complex.I * (l : ℂ) *
                    (((c.val : ℤ) + ((M - 1 : ℕ) : ℤ) : ℤ) : ℂ) / (N : ℂ))))
          = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
              (S l *
                (Complex.exp (-2 * Real.pi * Complex.I * (c.val : ℂ) * (k.val : ℂ) / (N : ℂ)) *
                  Complex.exp
                    (2 * Real.pi * Complex.I * (l : ℂ) *
                      (((c.val : ℤ) + ((M - 1 : ℕ) : ℤ) : ℤ) : ℂ) / (N : ℂ)))) := by ring
        _ = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
              (S l *
                Complex.exp
                  (-2 * Real.pi * Complex.I * (c.val : ℂ) * (k.val : ℂ) / (N : ℂ) +
                    2 * Real.pi * Complex.I * (l : ℂ) *
                      (((c.val : ℤ) + ((M - 1 : ℕ) : ℤ) : ℤ) : ℂ) / (N : ℂ))) := by
              rw [← Complex.exp_add]
        _ = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
              (S l *
                Complex.exp
                  (2 * Real.pi * Complex.I * (l : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ) +
                    2 * Real.pi * Complex.I * ((l.1 : ℂ) - (k.val : ℂ)) *
                      (c.val : ℂ) / (N : ℂ))) := by
              rw [hexp]
        _ = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
              (S l *
                Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)) *
                Complex.exp
                  (2 * Real.pi * Complex.I * ((l.1 : ℂ) - (k.val : ℂ)) *
                    (c.val : ℂ) / (N : ℂ))) := by
              rw [Complex.exp_add]
              ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum]
  rw [hsum, ← mul_assoc, inv_sqrt_mul_inv_sqrt]
  have horth : ∀ l : Fin N,
      (∑ c : ZMod N, stdAddChar (((l.1 : ZMod N) - k) * c)) =
        if ⟨k.val, ZMod.val_lt k⟩ = l then (N : ℂ) else 0 := by
    intro l
    rw [sum_stdAddChar_mul_eq_ite]
    by_cases hl : ⟨k.val, ZMod.val_lt k⟩ = l
    · subst hl
      rw [ZMod.natCast_zmod_val, sub_self]
      simp only [ite_true]
    · have hl' : (l.1 : ZMod N) - k ≠ 0 := by
        intro h
        apply hl
        rw [sub_eq_zero] at h
        have hval : ((l.1 : ZMod N)).val = k.val := congrArg ZMod.val h
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt l.2] at hval
        ext
        exact hval.symm
      simp only [hl, hl', ite_false]
  simp_rw [horth, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ ⟨k.val, ZMod.val_lt k⟩
    (fun x : Fin N =>
      S x * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)) *
        (N : ℂ))]
  simp only [Finset.mem_univ, ite_true]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← mul_assoc, mul_comm ((N : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hN, mul_one]

private noncomputable def rangeCompressionNoiseOut (N M : ℕ) [NeZero N]
    (S : Fin N → ℂ) (w : ℤ → ℂ) : ZMod N → ℂ :=
  let W := normDft N (truncateReceive N M w)
  normIdft N (fun k : ZMod N =>
    (W k / S ⟨k.val, ZMod.val_lt k⟩) *
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)))

private lemma rangeCompression_of_circulant_eq {N M : ℕ} [NeZero N]
    (S : Fin N → ℂ) (hS : ∀ k : Fin N, S k ≠ 0)
    (d : Fin M → ℂ) (w : ℤ → ℂ) (x : ZMod N → ℂ)
    (hcirc :
      truncateReceive N M (receivedSample M d (ofdmSample N M S) w) =
        Matrix.circulant x *ᵥ shiftedOfdmBlock N M (ofdmSample N M S) + truncateReceive N M w)
    (hdft : ∀ k : ZMod N,
      ZMod.dft x k = (Real.sqrt (N : ℝ) : ℂ) * normDft N x k)
    (hcirceq : ∀ k : ZMod N,
      ZMod.dft (Matrix.circulant x *ᵥ shiftedOfdmBlock N M (ofdmSample N M S)) k =
        ZMod.dft x k * ZMod.dft (shiftedOfdmBlock N M (ofdmSample N M S)) k)
    (m : ZMod N) :
    rangeCompressedRcs N
        (normDft N (truncateReceive N M (receivedSample M d (ofdmSample N M S) w)))
        (normDft N (shiftedOfdmBlock N M (ofdmSample N M S))) m =
      (Real.sqrt (N : ℝ) : ℂ) * x m + rangeCompressionNoiseOut N M S w m := by
  set s := ofdmSample N M S
  set u := receivedSample M d s w
  set U := normDft N (truncateReceive N M u)
  set S' := normDft N (shiftedOfdmBlock N M s)
  set W := normDft N (truncateReceive N M w)
  have hfreq : ∀ k : ZMod N, U k = ZMod.dft x k * S' k + W k := by
    intro k
    have hU :
        U = normDft N (Matrix.circulant x *ᵥ shiftedOfdmBlock N M s + truncateReceive N M w) :=
      congrArg (normDft N) hcirc
    rw [hU, normDft_add, Pi.add_apply]
    congr 1
    simp only [normDft_apply, S', s]
    rw [hcirceq k]
    ring
  have hest :
      freqChannelEstimate N U S' =
        (Real.sqrt (N : ℝ) : ℂ) • normDft N x +
          fun k : ZMod N =>
            (W k / S ⟨k.val, ZMod.val_lt k⟩) *
              Complex.exp
                (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)) := by
    ext k
    simp only [freqChannelEstimate_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hSk : S ⟨k.val, ZMod.val_lt k⟩ ≠ 0 := hS ⟨k.val, ZMod.val_lt k⟩
    have hexp_ne :
        Complex.exp
          (2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hS'val :
        S' k =
          S ⟨k.val, ZMod.val_lt k⟩ *
            Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)) :=
      normDft_shiftedOfdmBlock_aux S k
    have hS'k : S' k ≠ 0 := by
      rw [hS'val]
      exact mul_ne_zero hSk hexp_ne
    rw [hfreq k, add_div, mul_div_cancel_right₀ _ hS'k, hdft k]
    congr 1
    rw [hS'val, ← div_div, div_eq_mul_inv, ← Complex.exp_neg]
    congr 2
    ring
  change normIdft N (freqChannelEstimate N U S') m =
    (Real.sqrt (N : ℝ) : ℂ) * x m + rangeCompressionNoiseOut N M S w m
  rw [hest, normIdft_add, normIdft_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hinv : normIdft N (normDft N x) = x := by
    ext n
    change (Real.sqrt (N : ℝ) : ℂ) *
      (ZMod.dft (N := N)).symm (((Real.sqrt (N : ℝ) : ℂ)⁻¹) • ZMod.dft (N := N) x) n = x n
    rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, LinearEquiv.symm_apply_apply]
    exact mul_inv_cancel_left₀ sqrt_natCast_ne_zero (x n)
  rw [hinv]
  rfl

/-! ### Toeplitz Band Matrix Representation -/

/-- `N × (N + M - 1)` Toeplitz channel matrix representing linear convolution with the
weighting RCS vector `d` over the truncated receive window. -/
@[expose] def toeplitzChannelMatrix (N M : ℕ) (d : Fin M → ℂ) :
    Matrix (Fin N) (Fin (N + M - 1)) ℂ :=
  fun r j =>
    if h : 1 ≤ M ∧ r.1 ≤ j.1 ∧ j.1 ≤ r.1 + M - 1 then
      d ⟨r.1 + M - 1 - j.1, by omega⟩
    else
      0

@[simp]
theorem toeplitzChannelMatrix_apply (N M : ℕ) (d : Fin M → ℂ)
    (r : Fin N) (j : Fin (N + M - 1)) :
    toeplitzChannelMatrix N M d r j =
      if h : 1 ≤ M ∧ r.1 ≤ j.1 ∧ j.1 ≤ r.1 + M - 1 then
        d ⟨r.1 + M - 1 - j.1, by omega⟩
      else
        0 :=
  rfl

/-- Simplified entry formula for `toeplitzChannelMatrix` when `1 ≤ M`. -/
theorem toeplitzChannelMatrix_apply_of_one_le {N M : ℕ} (hM : 1 ≤ M) (d : Fin M → ℂ)
    (r : Fin N) (j : Fin (N + M - 1)) :
    toeplitzChannelMatrix N M d r j =
      if h : r.1 ≤ j.1 ∧ j.1 ≤ r.1 + M - 1 then
        d ⟨r.1 + M - 1 - j.1, by omega⟩
      else
        0 := by
  simp only [toeplitzChannelMatrix_apply, hM, true_and]

/-- The truncated `N`-sample received vector equals the product of the Toeplitz band matrix
with the `(N + M - 1)`-sample transmitted vector plus truncated noise. -/
theorem truncateReceive_eq_toeplitz_mulVec {N M : ℕ} [NeZero N] (hM : 1 ≤ M) (_hN : 1 ≤ N)
    (d : Fin M → ℂ) (s w : ℤ → ℂ) (r : ZMod N) :
    truncateReceive N M (receivedSample M d s w) r =
      (toeplitzChannelMatrix N M d *ᵥ (fun j : Fin (N + M - 1) => s j.1))
        ⟨r.val, ZMod.val_lt r⟩ + truncateReceive N M w r := by
  have hr : r.val < N := ZMod.val_lt r
  simp only [truncateReceive_apply, receivedSample_def, Matrix.mulVec, dotProduct,
    toeplitzChannelMatrix_apply_of_one_le hM]
  congr 1
  rw [← Finset.sum_subset
    (Finset.subset_univ
      (Finset.univ.filter fun j : Fin (N + M - 1) => r.val ≤ j.1 ∧ j.1 ≤ r.val + M - 1))]
  · refine Finset.sum_bij
      (fun m _ => (⟨r.val + M - 1 - m.1, by omega⟩ : Fin (N + M - 1)))
      (fun m _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      (fun m₁ _ m₂ _ h => ?_)
      (fun j hj => ?_)
      (fun m _ => ?_)
    · have hval : r.val + M - 1 - m₁.1 = r.val + M - 1 - m₂.1 := congrArg Fin.val h
      ext
      omega
    · obtain ⟨_, hj⟩ := Finset.mem_filter.mp hj
      refine ⟨⟨r.val + M - 1 - j.1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp only
      omega
    · have hidx : (⟨r.val + M - 1 - (r.val + M - 1 - m.1), by omega⟩ : Fin M) = m := by
        ext; dsimp only; omega
      have hcond : r.val ≤ r.val + M - 1 - m.1 ∧ r.val + M - 1 - m.1 ≤ r.val + M - 1 := by
        omega
      simp only [hcond, hidx]
      congr 2
      omega
  · intro j _ hj
    have hnot : ¬ (r.val ≤ j.1 ∧ j.1 ≤ r.val + M - 1) :=
      fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [hnot, dite_false, zero_mul]

/-! ### Circulant Channel Equivalence under Sufficient Cyclic Prefix (`M ≤ N`) -/

/-- Explicit piecewise entry formula for the `N × N` circulant channel matrix when `1 ≤ M ≤ N`. -/
theorem channelCirculant_entry_cases {N M : ℕ} [NeZero N] (hM : 1 ≤ M) (hMN : M ≤ N)
    (d : Fin M → ℂ) (r c : ZMod N) :
    channelCirculant N M d r c =
      if h₁ : c.val ≤ r.val ∧ r.val - c.val < M then
        d ⟨r.val - c.val, by omega⟩
      else if h₂ : r.val < c.val ∧ N - M + 1 + r.val ≤ c.val then
        d ⟨N + r.val - c.val, by omega⟩
      else
        0 := by
  simp only [channelCirculant_apply, zeroPaddedRcs_apply]
  have hr : r.val < N := ZMod.val_lt r
  have hc : c.val < N := ZMod.val_lt c
  by_cases hcr : c.val ≤ r.val
  · have hval : (r - c).val = r.val - c.val := by
      have hcast : (((r.val - c.val : ℕ) : ZMod N)) = r - c := by
        rw [Nat.cast_sub hcr, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    by_cases hlt : r.val - c.val < M
    · simp only [hval, hcr, hlt, and_self, dite_true]
    · have h2 : ¬ (r.val < c.val ∧ N - M + 1 + r.val ≤ c.val) := fun h => by omega
      simp only [hval, hcr, hlt, h2, and_false, dite_false]
  · have hrc : r.val < c.val := Nat.lt_of_not_ge hcr
    have hval : (r - c).val = N + r.val - c.val := by
      have hcast : (((N + r.val - c.val : ℕ) : ZMod N)) = r - c := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    by_cases hlt : N + r.val - c.val < M
    · have hle : N - M + 1 + r.val ≤ c.val := by omega
      simp only [hval, hcr, hrc, hlt, hle, false_and, and_self, dite_true, dite_false]
    · have hle : ¬ (N - M + 1 + r.val ≤ c.val) := by omega
      simp only [hval, hcr, hrc, hlt, hle, false_and, and_false, dite_false]

/-- Under sufficient cyclic prefix (`1 ≤ M ≤ N`), the truncated received vector equals the
circulant channel matrix applied to the cyclically shifted OFDM block plus noise. -/
theorem truncateReceive_eq_circulant_mulVec {N M : ℕ} [NeZero N] (_hM : 1 ≤ M) (hMN : M ≤ N)
    (S : Fin N → ℂ) (d : Fin M → ℂ) (w : ℤ → ℂ) :
    let s := ofdmSample N M S
    truncateReceive N M (receivedSample M d s w) =
      channelCirculant N M d *ᵥ shiftedOfdmBlock N M s + truncateReceive N M w := by
  intro s
  ext r
  simp only [truncateReceive_apply, receivedSample_def, Pi.add_apply, Matrix.mulVec, dotProduct,
    channelCirculant_apply, shiftedOfdmBlock_apply]
  congr 1
  have hreindex :
      (∑ c : ZMod N, zeroPaddedRcs N M d (r - c) * s ((c.val : ℤ) + ((M - 1 : ℕ) : ℤ))) =
        ∑ m' : ZMod N, zeroPaddedRcs N M d m' * s (((r - m').val : ℤ) + ((M - 1 : ℕ) : ℤ)) := by
    have hstep :
        (∑ c : ZMod N,
            zeroPaddedRcs N M d (r - c) * s (((r - (r - c)).val : ℤ) + ((M - 1 : ℕ) : ℤ))) =
          ∑ m' : ZMod N, zeroPaddedRcs N M d m' * s (((r - m').val : ℤ) + ((M - 1 : ℕ) : ℤ)) :=
      Equiv.sum_comp (Equiv.subLeft r) fun m' =>
        zeroPaddedRcs N M d m' * s (((r - m').val : ℤ) + ((M - 1 : ℕ) : ℤ))
    refine (Finset.sum_congr rfl fun c _ => ?_).trans hstep
    simp only [sub_sub_self]
  rw [hreindex]
  simp only [zeroPaddedRcs_apply, dite_mul, zero_mul]
  have hrew :
      (∑ m' : ZMod N,
          if h : m'.val < M then
            d ⟨m'.val, h⟩ * s (((r - m').val : ℤ) + ((M - 1 : ℕ) : ℤ))
          else
            0) =
        ∑ m' : ZMod N,
          if h : m'.val < M then
            d ⟨m'.val, h⟩ *
              s (((r - ((⟨m'.val, h⟩ : Fin M).1 : ZMod N)).val : ℤ) + ((M - 1 : ℕ) : ℤ))
          else
            0 := by
    refine Finset.sum_congr rfl fun m' _ => ?_
    split_ifs with h
    · simp only [ZMod.natCast_zmod_val]
    · rfl
  rw [hrew,
    sum_zmod_ite_lt hMN (fun m => d m * s (((r - (m.1 : ZMod N)).val : ℤ) + ((M - 1 : ℕ) : ℤ)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have hr : r.val < N := ZMod.val_lt r
  have hm : m.1 < M := m.2
  have h1 : 0 ≤ (r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ) ∧
      (r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ) < (N + (M - 1) : ℕ) := by
    omega
  have h2 : 0 ≤ ((r - (m.1 : ZMod N)).val : ℤ) + ((M - 1 : ℕ) : ℤ) ∧
      ((r - (m.1 : ZMod N)).val : ℤ) + ((M - 1 : ℕ) : ℤ) < (N + (M - 1) : ℕ) := by
    have hlt := ZMod.val_lt (r - (m.1 : ZMod N))
    omega
  have heq :
      (((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ) : ℤ) : ZMod N) =
        ((((r - (m.1 : ZMod N)).val : ℤ) + ((M - 1 : ℕ) : ℤ) : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  exact ofdmSampleWithCp_eq_of_intCast_eq S h1 h2 heq

/-! ### Frequency-Domain Cyclic Shift and Circulant Diagonalization -/

/-- Normalized `N`-point DFT of the cyclically shifted OFDM block `s'`, showing multiplication by
the linear phase factor `exp(j 2π k (M - 1) / N)`. -/
theorem normDft_shiftedOfdmBlock {N M : ℕ} [NeZero N] (_hM : 1 ≤ M) (_hMN : M ≤ N)
    (S : Fin N → ℂ) (k : ZMod N) :
    let s := ofdmSample N M S
    normDft N (shiftedOfdmBlock N M s) k =
      S ⟨k.val, ZMod.val_lt k⟩ *
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)) :=
  normDft_shiftedOfdmBlock_aux S k

/-- Circular convolution theorem on `ZMod N`:
`ZMod.dft (circulant γ *ᵥ x) k = dft γ k * dft x k`. -/
theorem dft_circulant_mulVec {N : ℕ} [NeZero N] (γ x : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (Matrix.circulant γ *ᵥ x) k = ZMod.dft γ k * ZMod.dft x k := by
  simp only [ZMod.dft_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.circulant_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight j) fun i =>
    stdAddChar (-(i * k)) * (γ (i - j) * x j)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have hchar : stdAddChar (-((m + j) * k)) = stdAddChar (-(m * k)) * stdAddChar (-(j * k)) := by
    have hneg : -((m + j) * k) = -(m * k) + -(j * k) := by ring
    rw [hneg, AddChar.map_add_eq_mul]
  rw [hchar]
  ring

private lemma freqChannelResponse_eq_sum (N M : ℕ) (d : Fin M → ℂ) (k : ℕ) :
    freqChannelResponse N M d k =
      ∑ m : Fin M, d m * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (N : ℂ)) :=
  rfl

/-- The unnormalized `N`-point DFT of the zero-padded RCS vector equals the frequency-domain
channel response `D_k` when `M ≤ N`. -/
theorem dft_zeroPaddedRcs_eq_freqChannelResponse {N M : ℕ} [NeZero N] (_hM : 1 ≤ M) (hMN : M ≤ N)
    (d : Fin M → ℂ) (k : ZMod N) :
    ZMod.dft (zeroPaddedRcs N M d) k = freqChannelResponse N M d k.val := by
  rw [freqChannelResponse_eq_sum]
  simp only [ZMod.dft_apply, smul_eq_mul, zeroPaddedRcs_apply, mul_dite, mul_zero]
  have hrewrite :
      (∑ j : ZMod N, if h : j.val < M then stdAddChar (-(j * k)) * d ⟨j.val, h⟩ else 0) =
        ∑ j : ZMod N,
          if h : j.val < M then
            stdAddChar (-(((⟨j.val, h⟩ : Fin M).1 : ZMod N) * k)) * d ⟨j.val, h⟩
          else
            0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · simp only [ZMod.natCast_zmod_val]
    · rfl
  rw [hrewrite, sum_zmod_ite_lt hMN (fun m => stdAddChar (-((m.1 : ZMod N) * k)) * d m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm]
  congr 1
  have hcast : -((m.1 : ZMod N) * k) = (((-(m.1 : ℤ) * (k.val : ℤ)) : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Frequency-domain received signal model `U_k = D_k S'_k + W_k` under sufficient cyclic
prefix (`1 ≤ M ≤ N`). -/
theorem freq_domain_received_eq {N M : ℕ} [NeZero N] (hM : 1 ≤ M) (hMN : M ≤ N)
    (S : Fin N → ℂ) (d : Fin M → ℂ) (w : ℤ → ℂ) (k : ZMod N) :
    let s := ofdmSample N M S
    let U := normDft N (truncateReceive N M (receivedSample M d s w))
    let S' := normDft N (shiftedOfdmBlock N M s)
    let W := normDft N (truncateReceive N M w)
    let D : ZMod N → ℂ := fun j => freqChannelResponse N M d j.val
    U k = D k * S' k + W k := by
  intro s U S' W D
  have hcirc := truncateReceive_eq_circulant_mulVec hM hMN S d w
  have hU :
      U = normDft N (channelCirculant N M d *ᵥ shiftedOfdmBlock N M s + truncateReceive N M w) :=
    congrArg (normDft N) hcirc
  rw [hU, normDft_add, Pi.add_apply]
  congr 1
  simp only [normDft_apply, channelCirculant_def, D, S', s]
  rw [dft_circulant_mulVec, dft_zeroPaddedRcs_eq_freqChannelResponse hM hMN]
  ring

/-! ### Main Zero-IRCI & Zero-Sidelobe Range Compression Theorem -/

/-- `normIdft N` is the left inverse of `normDft N`. -/
theorem normIdft_normDft {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    normIdft N (normDft N x) = x := by
  ext n
  change (Real.sqrt (N : ℝ) : ℂ) *
    (ZMod.dft (N := N)).symm (((Real.sqrt (N : ℝ) : ℂ)⁻¹) • ZMod.dft (N := N) x) n = x n
  rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, LinearEquiv.symm_apply_apply]
  exact mul_inv_cancel_left₀ sqrt_natCast_ne_zero (x n)

/-- `normIdft N` is the right inverse of `normDft N`. -/
theorem normDft_normIdft {N : ℕ} [NeZero N] (X : ZMod N → ℂ) :
    normDft N (normIdft N X) = X := by
  ext k
  change ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
    ZMod.dft (N := N) ((Real.sqrt (N : ℝ) : ℂ) • (ZMod.dft (N := N)).symm X) k = X k
  rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply]
  exact inv_mul_cancel_left₀ sqrt_natCast_ne_zero (X k)

/-- Main range compression theorem with sufficient cyclic prefix (`1 ≤ M ≤ N`) and non-vanishing
subcarrier weights (`∀ k, S k ≠ 0`): range cell `m < M` recovers `√N · d_m` with zero inter-range
cell interference (IRCI), while bins `m ≥ M` have zero signal sidelobes. -/
theorem rangeCompression_zero_irci {N M : ℕ} [NeZero N] (hM : 1 ≤ M) (hMN : M ≤ N)
    (S : Fin N → ℂ) (hS : ∀ k : Fin N, S k ≠ 0) (d : Fin M → ℂ) (w : ℤ → ℂ) (m : ZMod N) :
    let s := ofdmSample N M S
    let u := receivedSample M d s w
    let U := normDft N (truncateReceive N M u)
    let S' := normDft N (shiftedOfdmBlock N M s)
    let W := normDft N (truncateReceive N M w)
    let noiseOut :=
      normIdft N (fun k : ZMod N =>
        (W k / S ⟨k.val, ZMod.val_lt k⟩) *
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)))
    if h : m.val < M then
      rangeCompressedRcs N U S' m = (Real.sqrt (N : ℝ) : ℂ) * d ⟨m.val, h⟩ + noiseOut m
    else
      rangeCompressedRcs N U S' m = noiseOut m := by
  intro s u U S' W noiseOut
  have hmain := rangeCompression_of_circulant_eq S hS d w (zeroPaddedRcs N M d)
    (truncateReceive_eq_circulant_mulVec hM hMN S d w)
    (fun k => by
      simp only [normDft_apply]
      exact (mul_inv_cancel_left₀ sqrt_natCast_ne_zero (ZMod.dft (zeroPaddedRcs N M d) k)).symm)
    (fun k => dft_circulant_mulVec (zeroPaddedRcs N M d) (shiftedOfdmBlock N M s) k)
    m
  split_ifs with h
  · simpa only [rangeCompressionNoiseOut, zeroPaddedRcs_apply, h, dite_true] using hmain
  · simpa only [rangeCompressionNoiseOut, zeroPaddedRcs_apply, h, dite_false, mul_zero,
      zero_add] using hmain

/-- Noiseless corollary (`w = 0`): exact recovery `(√N) * d_m` for `m < M` and exact zero
range sidelobes for `m ≥ M`. -/
theorem rangeCompression_noiseless_zero_sidelobes {N M : ℕ} [NeZero N] (hM : 1 ≤ M) (hMN : M ≤ N)
    (S : Fin N → ℂ) (hS : ∀ k : Fin N, S k ≠ 0) (d : Fin M → ℂ) (m : ZMod N) :
    let s := ofdmSample N M S
    let u := receivedSample M d s 0
    let U := normDft N (truncateReceive N M u)
    let S' := normDft N (shiftedOfdmBlock N M s)
    if h : m.val < M then
      rangeCompressedRcs N U S' m = (Real.sqrt (N : ℝ) : ℂ) * d ⟨m.val, h⟩
    else
      rangeCompressedRcs N U S' m = 0 := by
  intro s u U S'
  have hmain := rangeCompression_zero_irci hM hMN S hS d 0 m
  have hnoise0 :
      normIdft N (fun k : ZMod N =>
        (normDft N (truncateReceive N M (0 : ℤ → ℂ)) k / S ⟨k.val, ZMod.val_lt k⟩) *
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ))) m =
        0 := by
    have htr : truncateReceive N M (0 : ℤ → ℂ) = 0 := by ext r; rfl
    have hW : normDft N (0 : ZMod N → ℂ) = 0 := by
      ext k; simp only [normDft_apply, Pi.zero_apply, map_zero, mul_zero]
    rw [htr, hW]
    simp only [normIdft_apply, Pi.zero_apply, zero_div, zero_mul]
    have hfn : (fun _ : ZMod N => (0 : ℂ)) = 0 := rfl
    rw [hfn, map_zero, Pi.zero_apply, mul_zero]
  split_ifs with h
  · simp only [h, dite_true] at hmain
    simpa only [hnoise0, add_zero] using hmain
  · simp only [h, dite_false] at hmain
    simpa only [hnoise0] using hmain

/-! ### Unitary Noise Power Preservation and Time-Bandwidth Product Bounds -/

/-- Plancherel / Parseval energy preservation for the normalized `N`-point DFT. -/
theorem normDft_sum_norm_sq {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖normDft N x k‖ ^ 2 = ∑ n : ZMod N, ‖x n‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    starRingEnd_apply]
  have hlhs :
      ∑ k : ZMod N, normDft N x k * star (normDft N x k) =
        (N : ℂ)⁻¹ *
          ∑ n : ZMod N, ∑ m : ZMod N,
            x n * star (x m) * ∑ k : ZMod N, stdAddChar ((m - n) * k) := by
    have hterm : ∀ k : ZMod N,
        normDft N x k * star (normDft N x k) =
          (N : ℂ)⁻¹ *
            ∑ n : ZMod N, ∑ m : ZMod N,
              x n * star (x m) * stdAddChar ((m - n) * k) := by
      intro k
      simp only [normDft_apply, ZMod.dft_apply, smul_eq_mul, star_mul', star_sum]
      have hsqrt : star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (Real.sqrt (N : ℝ) : ℂ)⁻¹ := by
        simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [hsqrt]
      calc
        (Real.sqrt (N : ℝ) : ℂ)⁻¹ * (∑ n : ZMod N, stdAddChar (-(n * k)) * x n) *
            ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * (∑ m : ZMod N, star (stdAddChar (-(m * k))) * star (x m)))
          = ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * (Real.sqrt (N : ℝ) : ℂ)⁻¹) *
              ((∑ n : ZMod N, stdAddChar (-(n * k)) * x n) *
                (∑ m : ZMod N, stdAddChar (m * k) * star (x m))) := by
              simp_rw [star_stdAddChar, neg_neg]
              ring
        _ = (N : ℂ)⁻¹ *
              ∑ n : ZMod N, ∑ m : ZMod N,
                (stdAddChar (-(n * k)) * x n) * (stdAddChar (m * k) * star (x m)) := by
              rw [inv_sqrt_mul_inv_sqrt, Finset.sum_mul_sum]
        _ = (N : ℂ)⁻¹ *
              ∑ n : ZMod N, ∑ m : ZMod N,
                x n * star (x m) * stdAddChar ((m - n) * k) := by
              congr 1
              refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
              have hchar : stdAddChar (-(n * k)) * stdAddChar (m * k) =
                  stdAddChar ((m - n) * k) := by
                rw [← AddChar.map_add_eq_mul]
                congr 1
                ring
              calc
                stdAddChar (-(n * k)) * x n * (stdAddChar (m * k) * star (x m))
                  = x n * star (x m) * (stdAddChar (-(n * k)) * stdAddChar (m * k)) := by ring
                _ = x n * star (x m) * stdAddChar ((m - n) * k) := by rw [hchar]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]
  rw [hlhs]
  have horth : ∀ n m : ZMod N,
      (∑ k : ZMod N, stdAddChar ((m - n) * k)) = if m = n then (N : ℂ) else 0 := by
    intro n m
    rw [sum_stdAddChar_mul_eq_ite]
    by_cases hmn : m = n
    · subst hmn
      rw [sub_self]
      simp only [ite_true]
    · have hmn' : m - n ≠ 0 := sub_ne_zero.mpr hmn
      simp only [hmn, hmn', ite_false]
  simp_rw [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [mul_comm, mul_assoc, mul_inv_cancel₀ hN, mul_one]

/-- Plancherel / Parseval energy preservation for the normalized `N`-point IDFT. -/
theorem normIdft_sum_norm_sq {N : ℕ} [NeZero N] (X : ZMod N → ℂ) :
    ∑ n : ZMod N, ‖normIdft N X n‖ ^ 2 = ∑ k : ZMod N, ‖X k‖ ^ 2 := by
  have h := normDft_sum_norm_sq (normIdft N X)
  rw [normDft_normIdft] at h
  exact h.symm

/-- When every subcarrier weight `S_k` has unit modulus (`‖S_k‖ = 1`), the output noise power
after zero-forcing equalization and IDFT equals the input truncated noise power. -/
theorem noise_power_preserved_of_unimodular {N M : ℕ} [NeZero N]
    (S : Fin N → ℂ) (hS : ∀ k : Fin N, ‖S k‖ = 1) (w : ℤ → ℂ) :
    let W := normDft N (truncateReceive N M w)
    let noiseOut :=
      normIdft N (fun k : ZMod N =>
        (W k / S ⟨k.val, ZMod.val_lt k⟩) *
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)))
    ∑ m : ZMod N, ‖noiseOut m‖ ^ 2 = ∑ r : ZMod N, ‖truncateReceive N M w r‖ ^ 2 := by
  intro W noiseOut
  rw [normIdft_sum_norm_sq, ← normDft_sum_norm_sq (truncateReceive N M w)]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [W]
  rw [norm_mul, norm_div, hS ⟨k.val, ZMod.val_lt k⟩, div_one]
  have hexp :
      -2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ) =
        ((-2 * Real.pi * (k.val : ℝ) * ((M - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Time-bandwidth product bounds `N < N + M - 1 < 2 * N` for `1 < M ≤ N`. -/
theorem tbp_bounds_of_sufficient_cp {N M : ℕ} (hM : 1 < M) (hMN : M ≤ N) :
    N < N + M - 1 ∧ N + M - 1 < 2 * N := by
  constructor
  · omega
  · omega

/-! ### Range Folding Theorem for Insufficient Subcarriers (`N < M`) -/

/-- Superposed (folded) weighting RCS vector modulo `N` when `N < M`:
`d̃_n = ∑_{0 ≤ m < M, m ≡ n (mod N)} d_m`. -/
@[expose] def foldedRcs (N M : ℕ) (d : Fin M → ℂ) (n : ZMod N) : ℂ :=
  ∑ m : Fin M, if m.1 % N = n.val then d m else 0

@[simp]
theorem foldedRcs_apply (N M : ℕ) (d : Fin M → ℂ) (n : ZMod N) :
    foldedRcs N M d n = ∑ m : Fin M, if m.1 % N = n.val then d m else 0 :=
  rfl

/-- When `N < M`, the truncated received vector equals the circulant matrix generated by the
modulo-`N` folded RCS vector `foldedRcs N M d` applied to the shifted OFDM block plus noise. -/
theorem truncateReceive_eq_folded_circulant_of_lt {N M : ℕ} [NeZero N] (_hN : 1 ≤ N) (_hNM : N < M)
    (S : Fin N → ℂ) (d : Fin M → ℂ) (w : ℤ → ℂ) :
    let s := ofdmSample N M S
    truncateReceive N M (receivedSample M d s w) =
      Matrix.circulant (foldedRcs N M d) *ᵥ shiftedOfdmBlock N M s + truncateReceive N M w := by
  intro s
  ext r
  simp only [truncateReceive_apply, receivedSample_def, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.circulant_apply, shiftedOfdmBlock_apply]
  congr 1
  have hreindex :
      (∑ c : ZMod N, foldedRcs N M d (r - c) * s ((c.val : ℤ) + ((M - 1 : ℕ) : ℤ))) =
        ∑ n : ZMod N, foldedRcs N M d n * s (((r - n).val : ℤ) + ((M - 1 : ℕ) : ℤ)) := by
    have hstep :
        (∑ c : ZMod N, foldedRcs N M d (r - c) * s (((r - (r - c)).val : ℤ) + ((M - 1 : ℕ) : ℤ))) =
          ∑ n : ZMod N, foldedRcs N M d n * s (((r - n).val : ℤ) + ((M - 1 : ℕ) : ℤ)) :=
      Equiv.sum_comp (Equiv.subLeft r) fun n =>
        foldedRcs N M d n * s (((r - n).val : ℤ) + ((M - 1 : ℕ) : ℤ))
    refine (Finset.sum_congr rfl fun c _ => ?_).trans hstep
    simp only [sub_sub_self]
  rw [hreindex]
  simp only [foldedRcs_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have huniq :
      (∑ n : ZMod N, if m.1 % N = n.val then d m * s (((r - n).val : ℤ) + ((M - 1 : ℕ) : ℤ))
        else 0) =
      d m * s (((r - (m.1 : ZMod N)).val : ℤ) + ((M - 1 : ℕ) : ℤ)) := by
    have hiff : ∀ n : ZMod N, m.1 % N = n.val ↔ n = (m.1 : ZMod N) := by
      intro n
      constructor
      · intro h
        apply ZMod.val_injective
        rw [ZMod.val_natCast, h]
      · intro h
        subst h
        rw [ZMod.val_natCast]
    simp_rw [hiff]
    rw [Finset.sum_ite_eq' Finset.univ ((m.1 : ℕ) : ZMod N)]
    simp only [Finset.mem_univ, ite_true]
  rw [huniq]
  congr 1
  have hr : r.val < N := ZMod.val_lt r
  have hm : m.1 < M := m.2
  have h1 : 0 ≤ (r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ) ∧
      (r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ) < (N + (M - 1) : ℕ) := by
    omega
  have h2 : 0 ≤ ((r - (m.1 : ZMod N)).val : ℤ) + ((M - 1 : ℕ) : ℤ) ∧
      ((r - (m.1 : ZMod N)).val : ℤ) + ((M - 1 : ℕ) : ℤ) < (N + (M - 1) : ℕ) := by
    have hlt := ZMod.val_lt (r - (m.1 : ZMod N))
    omega
  have heq :
      (((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ) : ℤ) : ZMod N) =
        ((((r - (m.1 : ZMod N)).val : ℤ) + ((M - 1 : ℕ) : ℤ) : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  exact ofdmSampleWithCp_eq_of_intCast_eq S h1 h2 heq

/-- Range folding theorem when `N < M`: range compression yields `(√N) * foldedRcs N M d n`
plus output noise, superposing all range cells congruent modulo `N` (IRCI). -/
theorem rangeCompression_folded_of_lt {N M : ℕ} [NeZero N] (hN : 1 ≤ N) (hNM : N < M)
    (S : Fin N → ℂ) (hS : ∀ k : Fin N, S k ≠ 0) (d : Fin M → ℂ) (w : ℤ → ℂ) (n : ZMod N) :
    let W := normDft N (truncateReceive N M w)
    let noiseOut :=
      normIdft N (fun k : ZMod N =>
        (W k / S ⟨k.val, ZMod.val_lt k⟩) *
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)))
    rangeCompressedRcs N
        (normDft N (truncateReceive N M (receivedSample M d (ofdmSample N M S) w)))
        (normDft N (shiftedOfdmBlock N M (ofdmSample N M S))) n =
      (Real.sqrt (N : ℝ) : ℂ) * foldedRcs N M d n + noiseOut n := by
  exact rangeCompression_of_circulant_eq S hS d w (foldedRcs N M d)
    (truncateReceive_eq_folded_circulant_of_lt hN hNM S d w)
    (fun k => by
      simp only [normDft_apply]
      exact (mul_inv_cancel_left₀ sqrt_natCast_ne_zero (ZMod.dft (foldedRcs N M d) k)).symm)
    (fun k => dft_circulant_mulVec (foldedRcs N M d) (shiftedOfdmBlock N M (ofdmSample N M S)) k)
    n

end Papers.arxiv_1306_3604
