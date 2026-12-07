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

public import Papers.arxiv_1306_3604.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# OFDM SAR Range Compression with Sufficient and Insufficient Cyclic Prefix

Formalization of the range-compression theory from Section II-B of Zhang and Xia
(`arXiv:1306.3604v2`), covering:
- Toeplitz band matrix representation and circular convolution equivalence when `M ≤ N`;
- frequency-domain channel diagonalization and zero-IRCI, zero-sidelobe recovery with gain `√N`;
- unitary noise-power preservation, probabilistic white-noise variance, and SNR gain `N`;
- time-bandwidth product comparison bounds `N < N + M - 1 < 2 * N` for `1 < M ≤ N`
  (`tbp_bounds_sharp_at_one` for `M = 1`), modulo-`N` folding when `N < M`, Dirac-delta Eq. (23).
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
  freqChannelResponse_def N M d k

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

/-- Sharpness witness for `tbp_bounds_of_sufficient_cp`: when `M = 1`, `N + M - 1 = N`, so the
strict lower inequality requires `1 < M`. -/
theorem tbp_bounds_sharp_at_one (N : ℕ) : N + 1 - 1 = N := by
  omega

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

/-! ### Probabilistic Noise Variance Preservation and SNR Gain -/

section ProbabilisticNoise

open MeasureTheory

private lemma memLp_finset_sum_two {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω => ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a s)
    have hs' : MemLp (fun ω => ∑ i ∈ s, f i ω) 2 μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact ha'.add hs'

private lemma memLp_const_mul_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℂ) {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun ω => c * f ω) 2 μ :=
  hf.const_smul c

private lemma memLp_star_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun ω => star (f ω)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun ω => star (f ω)) μ :=
    Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hsq : Integrable (fun ω => ‖f ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  simpa using hsq

private lemma integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => f ω * g ω) μ := by
  rw [← memLp_one_iff_integrable]
  have h : MemLp (fun ω => ContinuousLinearMap.mul ℂ ℂ (f ω) (g ω)) 1 μ :=
    (ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1 hf hg
  simpa using h

private lemma integrable_norm_sq_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    Integrable (fun ω => ‖f ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma normDft_memLp_two {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (x : ZMod N → Ω → ℂ) (hx : ∀ r : ZMod N, MemLp (x r) 2 μ) (k : ZMod N) :
    MemLp (fun ω => normDft N (fun r => x r ω) k) 2 μ := by
  have hsum : MemLp (fun ω => ∑ r : ZMod N, (stdAddChar (-(r * k)) : ℂ) * x r ω) 2 μ :=
    memLp_finset_sum_two Finset.univ fun r _ => memLp_const_mul_two _ (hx r)
  have hscaled := memLp_const_mul_two ((Real.sqrt (N : ℝ) : ℂ)⁻¹) hsum
  simpa [normDft_apply, ZMod.dft_apply, smul_eq_mul] using hscaled

private lemma normIdft_memLp_two {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ZMod N → Ω → ℂ) (hX : ∀ k : ZMod N, MemLp (X k) 2 μ) (m : ZMod N) :
    MemLp (fun ω => normIdft N (fun k => X k ω) m) 2 μ := by
  have hsum : MemLp (fun ω => ∑ k : ZMod N, (stdAddChar (k * m) : ℂ) * X k ω) 2 μ :=
    memLp_finset_sum_two Finset.univ fun k _ => memLp_const_mul_two _ (hX k)
  have hscaled := memLp_const_mul_two ((Real.sqrt (N : ℝ) : ℂ) * (N : ℂ)⁻¹) hsum
  simpa [normIdft_apply, ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] using hscaled

private lemma sum_zmod_to_fin_eq {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    (∑ k : ZMod N, f ⟨k.val, ZMod.val_lt k⟩) = ∑ k : Fin N, f k :=
  Finset.sum_bij (fun (k : ZMod N) _ => ⟨k.val, ZMod.val_lt k⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun k₁ _ k₂ _ h => by
      have hv : k₁.val = k₂.val := congrArg Fin.val h
      rw [← ZMod.natCast_zmod_val k₁, ← ZMod.natCast_zmod_val k₂, hv])
    (fun k _ => ⟨(k.val : ZMod N), Finset.mem_univ _, Fin.ext (ZMod.val_natCast_of_lt k.isLt)⟩)
    (fun _ _ => rfl)

private lemma mul_star_eq_norm_sq_ofReal (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply]

private lemma eta_memLp_two {N M : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (S : Fin N → ℂ) (w : ℤ → Ω → ℂ)
    (hw : ∀ r : ZMod N, MemLp (fun ω => truncateReceive N M (fun i => w i ω) r) 2 μ)
    (k : ZMod N) :
    MemLp (fun ω =>
      (normDft N (fun r => truncateReceive N M (fun i => w i ω) r) k / S ⟨k.val, ZMod.val_lt k⟩) *
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)))
      2 μ := by
  have hc := memLp_const_mul_two
    ((S ⟨k.val, ZMod.val_lt k⟩)⁻¹ *
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)))
    (normDft_memLp_two _ hw k)
  have heq : (fun ω =>
      (normDft N (fun r => truncateReceive N M (fun i => w i ω) r) k /
        S ⟨k.val, ZMod.val_lt k⟩) *
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ))) =
      fun ω => ((S ⟨k.val, ZMod.val_lt k⟩)⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ))) *
        normDft N (fun r => truncateReceive N M (fun i => w i ω) r) k := by
    ext ω; simp [div_eq_mul_inv]; ring
  rw [heq]; exact hc

/-- Total output noise second moment equals total equalized frequency-domain noise second
moment, reflecting the unitarity of the normalized IDFT in Eq. (20) (`paper_final.tex:535-536`).
-/
theorem noise_secondMoment_sum_eq_freq_sum {N M : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Fin N → ℂ) (w : ℤ → Ω → ℂ)
    (hw : ∀ r : ZMod N, MemLp (fun ω => truncateReceive N M (fun i => w i ω) r) 2 μ) :
    let W : ZMod N → Ω → ℂ := fun k ω =>
      normDft N (fun r => truncateReceive N M (fun i => w i ω) r) k
    let eta : ZMod N → Ω → ℂ := fun k ω =>
      (W k ω / S ⟨k.val, ZMod.val_lt k⟩) *
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ))
    let noiseOut : ZMod N → Ω → ℂ := fun m ω => normIdft N (fun k => eta k ω) m
    ∑ m : ZMod N, ∫ ω, ‖noiseOut m ω‖ ^ 2 ∂μ =
      ∑ k : ZMod N, ∫ ω, ‖eta k ω‖ ^ 2 ∂μ := by
  intro W eta noiseOut
  have heta_lp : ∀ k : ZMod N, MemLp (eta k) 2 μ := eta_memLp_two S w hw
  have hOut_lp : ∀ m : ZMod N, MemLp (noiseOut m) 2 μ := normIdft_memLp_two eta heta_lp
  rw [← integral_finsetSum _ fun m _ => integrable_norm_sq_of_memLp_two (hOut_lp m),
    ← integral_finsetSum _ fun k _ => integrable_norm_sq_of_memLp_two (heta_lp k)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact normIdft_sum_norm_sq (fun k => eta k ω)

/-- Unconditional second-moment noise power preservation when subcarrier weights have unit
modulus (`‖S_k‖ = 1`), for arbitrary `L²` noise (`paper_final.tex:535-536, 633-635`). -/
theorem noise_secondMoment_sum_preserved_of_unimodular {N M : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Fin N → ℂ) (hS : ∀ k : Fin N, ‖S k‖ = 1) (w : ℤ → Ω → ℂ)
    (hw : ∀ r : ZMod N, MemLp (fun ω => truncateReceive N M (fun i => w i ω) r) 2 μ) :
    let W : ZMod N → Ω → ℂ := fun k ω =>
      normDft N (fun r => truncateReceive N M (fun i => w i ω) r) k
    let noiseOut : ZMod N → Ω → ℂ := fun m ω =>
      normIdft N (fun k : ZMod N =>
        (W k ω / S ⟨k.val, ZMod.val_lt k⟩) *
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)))
          m
    ∑ m : ZMod N, ∫ ω, ‖noiseOut m ω‖ ^ 2 ∂μ =
      ∑ r : ZMod N, ∫ ω, ‖truncateReceive N M (fun i => w i ω) r‖ ^ 2 ∂μ := by
  intro W noiseOut
  have hOut_lp : ∀ m : ZMod N, MemLp (noiseOut m) 2 μ :=
    normIdft_memLp_two _ (eta_memLp_two S w hw)
  rw [← integral_finsetSum _ fun m _ => integrable_norm_sq_of_memLp_two (hOut_lp m),
    ← integral_finsetSum _ fun r _ => integrable_norm_sq_of_memLp_two (hw r)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact noise_power_preserved_of_unimodular S hS (fun i => w i ω)

/-- Under zero-mean, pairwise uncorrelated, uniform-variance `σ²` noise, the normalized `N`-point
DFT bins `W_k` also have zero mean and are pairwise uncorrelated with variance `σ²`. -/
theorem normDft_whiteNoise_mean_and_cov {N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : ZMod N → Ω → ℂ) (σ2 : ℝ)
    (hx : ∀ r : ZMod N, MemLp (x r) 2 μ)
    (hmean : ∀ r : ZMod N, ∫ ω, x r ω ∂μ = 0)
    (hvar : ∀ r : ZMod N, ∫ ω, ‖x r ω‖ ^ 2 ∂μ = σ2)
    (huncorr : ∀ r₁ r₂ : ZMod N, r₁ ≠ r₂ → ∫ ω, x r₁ ω * star (x r₂ ω) ∂μ = 0) :
    (∀ k : ZMod N, ∫ ω, normDft N (fun r => x r ω) k ∂μ = 0) ∧
      (∀ k₁ k₂ : ZMod N,
        ∫ ω, normDft N (fun r => x r ω) k₁ * star (normDft N (fun r => x r ω) k₂) ∂μ =
          if k₁ = k₂ then (σ2 : ℂ) else 0) := by
  have hx_int : ∀ r : ZMod N, Integrable (x r) μ := fun r => (hx r).integrable one_le_two
  constructor
  · intro k
    have hfun : (fun ω => normDft N (fun r => x r ω) k) =
        fun ω => ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
          ∑ r : ZMod N, (stdAddChar (-(r * k)) : ℂ) * x r ω := by
      ext ω; simp [normDft_apply, ZMod.dft_apply, smul_eq_mul]
    rw [hfun, integral_const_mul, integral_finsetSum _ fun r _ => (hx_int r).const_mul _]
    simp_rw [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero, mul_zero]
  · intro k₁ k₂
    have hprod_eq :
        (fun ω => normDft N (fun r => x r ω) k₁ * star (normDft N (fun r => x r ω) k₂)) =
        fun ω => (N : ℂ)⁻¹ * ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
          (stdAddChar (r₂ * k₂ - r₁ * k₁) : ℂ) * (x r₁ ω * star (x r₂ ω)) := by
      ext ω
      simp only [normDft_apply, ZMod.dft_apply, smul_eq_mul, star_mul', star_sum]
      have hsqrt : star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (Real.sqrt (N : ℝ) : ℂ)⁻¹ := by
        simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [hsqrt]
      calc
        (Real.sqrt (N : ℝ) : ℂ)⁻¹ * (∑ r₁ : ZMod N, stdAddChar (-(r₁ * k₁)) * x r₁ ω) *
            ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
              (∑ r₂ : ZMod N, star (stdAddChar (-(r₂ * k₂))) * star (x r₂ ω)))
          = ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * (Real.sqrt (N : ℝ) : ℂ)⁻¹) *
              ((∑ r₁ : ZMod N, stdAddChar (-(r₁ * k₁)) * x r₁ ω) *
                (∑ r₂ : ZMod N, stdAddChar (r₂ * k₂) * star (x r₂ ω))) := by
              simp_rw [star_stdAddChar, neg_neg]; ring
        _ = (N : ℂ)⁻¹ * ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
              (stdAddChar (-(r₁ * k₁)) * x r₁ ω) * (stdAddChar (r₂ * k₂) * star (x r₂ ω)) := by
              rw [inv_sqrt_mul_inv_sqrt, Finset.sum_mul_sum]
        _ = (N : ℂ)⁻¹ * ∑ r₁ : ZMod N, ∑ r₂ : ZMod N,
              (stdAddChar (r₂ * k₂ - r₁ * k₁) : ℂ) * (x r₁ ω * star (x r₂ ω)) := by
              congr 1
              refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
              have hchar : stdAddChar (-(r₁ * k₁)) * stdAddChar (r₂ * k₂) =
                  stdAddChar (r₂ * k₂ - r₁ * k₁) := by
                rw [← AddChar.map_add_eq_mul]; congr 1; ring
              rw [← hchar]; ring
    have hint_pair : ∀ r₁ r₂ : ZMod N,
        Integrable (fun ω => (stdAddChar (r₂ * k₂ - r₁ * k₁) : ℂ) *
          (x r₁ ω * star (x r₂ ω))) μ := fun r₁ r₂ =>
      (integrable_mul_of_memLp_two (hx r₁) (memLp_star_two (hx r₂))).const_mul _
    rw [hprod_eq, integral_const_mul, integral_finsetSum _ fun r₁ _ =>
      integrable_finsetSum _ fun r₂ _ => hint_pair r₁ r₂]
    have hinner : ∀ r₁ : ZMod N,
        (∫ ω, ∑ r₂ : ZMod N, (stdAddChar (r₂ * k₂ - r₁ * k₁) : ℂ) *
          (x r₁ ω * star (x r₂ ω)) ∂μ) =
          (stdAddChar (r₁ * (k₂ - k₁)) : ℂ) * (σ2 : ℂ) := by
      intro r₁
      rw [integral_finsetSum _ fun r₂ _ => hint_pair r₁ r₂]
      have hterm : ∀ r₂ : ZMod N,
          (∫ ω, (stdAddChar (r₂ * k₂ - r₁ * k₁) : ℂ) * (x r₁ ω * star (x r₂ ω)) ∂μ) =
            if r₂ = r₁ then (stdAddChar (r₁ * (k₂ - k₁)) : ℂ) * (σ2 : ℂ) else 0 := by
        intro r₂
        rw [integral_const_mul]
        by_cases hr : r₂ = r₁
        · subst hr
          have hself : ∫ ω, x r₂ ω * star (x r₂ ω) ∂μ = (σ2 : ℂ) := by
            simp_rw [mul_star_eq_norm_sq_ofReal, integral_complex_ofReal, hvar r₂]
          simp only [ite_true, hself]
          congr 1; ring_nf
        · simp only [hr, ite_false, huncorr r₁ r₂ (Ne.symm hr), mul_zero]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hinner, ← Finset.sum_mul]
    have hsum_char : (∑ r₁ : ZMod N, (stdAddChar (r₁ * (k₂ - k₁)) : ℂ)) =
        if k₁ = k₂ then (N : ℂ) else 0 := by
      have hrew : (∑ r₁ : ZMod N, (stdAddChar (r₁ * (k₂ - k₁)) : ℂ)) =
          ∑ r₁ : ZMod N, stdAddChar ((k₂ - k₁) * r₁) :=
        Finset.sum_congr rfl fun r₁ _ => by ring_nf
      rw [hrew, sum_stdAddChar_mul_eq_ite]
      by_cases hk : k₁ = k₂
      · subst hk; simp
      · have hne : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
        simp [hk, hne]
    rw [hsum_char]
    by_cases hk : k₁ = k₂
    · subst hk
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      simp only [ite_true]
      rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]
    · simp [hk]

/-- Under zero-mean, pairwise uncorrelated, uniform-variance `σ²` noise and nonvanishing weights
`S_k ≠ 0`, every range-compressed noise sample `w̃'_m` (Eq. (21)) has zero mean and exact
variance `(σ² / N) ∑_k |S_k|^{-2}`, equal to the average variance of the frequency-domain
noise in Eq. (18) (`paper_final.tex:535-536`). -/
theorem noiseOut_mean_and_variance {N M : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin N → ℂ) (_hS : ∀ k : Fin N, S k ≠ 0) (w : ℤ → Ω → ℂ) (σ2 : ℝ)
    (hw : ∀ r : ZMod N, MemLp (fun ω => truncateReceive N M (fun i => w i ω) r) 2 μ)
    (hmean : ∀ r : ZMod N, ∫ ω, truncateReceive N M (fun i => w i ω) r ∂μ = 0)
    (hvar : ∀ r : ZMod N, ∫ ω, ‖truncateReceive N M (fun i => w i ω) r‖ ^ 2 ∂μ = σ2)
    (huncorr : ∀ r₁ r₂ : ZMod N, r₁ ≠ r₂ →
      ∫ ω, truncateReceive N M (fun i => w i ω) r₁ *
        star (truncateReceive N M (fun i => w i ω) r₂) ∂μ = 0) :
    let W : ZMod N → Ω → ℂ := fun k ω =>
      normDft N (fun r => truncateReceive N M (fun i => w i ω) r) k
    let eta : ZMod N → Ω → ℂ := fun k ω =>
      (W k ω / S ⟨k.val, ZMod.val_lt k⟩) *
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ))
    let noiseOut : ZMod N → Ω → ℂ := fun m ω => normIdft N (fun k => eta k ω) m
    (∀ k : ZMod N, ∫ ω, ‖eta k ω‖ ^ 2 ∂μ = σ2 * (‖S ⟨k.val, ZMod.val_lt k⟩‖ ^ 2)⁻¹) ∧
      (∀ m : ZMod N, ∫ ω, noiseOut m ω ∂μ = 0) ∧
      (∀ m : ZMod N, ∫ ω, ‖noiseOut m ω‖ ^ 2 ∂μ = (σ2 / (N : ℝ)) * ∑ k : Fin N, (‖S k‖ ^ 2)⁻¹) ∧
      (∀ m : ZMod N, ∫ ω, ‖noiseOut m ω‖ ^ 2 ∂μ =
        ((N : ℝ)⁻¹) * ∑ k : ZMod N, ∫ ω, ‖eta k ω‖ ^ 2 ∂μ) := by
  intro W eta noiseOut
  have hW_mc := normDft_whiteNoise_mean_and_cov μ
    (fun r ω => truncateReceive N M (fun i => w i ω) r) σ2 hw hmean hvar huncorr
  have hW_lp : ∀ k : ZMod N, MemLp (W k) 2 μ := normDft_memLp_two _ hw
  let c : ZMod N → ℂ := fun k =>
    (S ⟨k.val, ZMod.val_lt k⟩)⁻¹ *
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ))
  have hc_norm : ∀ k : ZMod N, ‖c k‖ ^ 2 = (‖S ⟨k.val, ZMod.val_lt k⟩‖ ^ 2)⁻¹ := fun k => by
    have hexp :
        -2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ) =
          ((-2 * Real.pi * (k.val : ℝ) * ((M - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp [c]
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, inv_pow]
  have heta_eq : ∀ k ω, eta k ω = c k * W k ω := fun k ω => by
    simp [eta, c, div_eq_mul_inv]; ring
  have heta_lp : ∀ k : ZMod N, MemLp (eta k) 2 μ := fun k => by
    have hfun : eta k = fun ω => c k * W k ω := funext (heta_eq k)
    rw [hfun]; exact memLp_const_mul_two (c k) (hW_lp k)
  have heta_int : ∀ k : ZMod N, Integrable (eta k) μ := fun k =>
    (heta_lp k).integrable one_le_two
  have heta_cov : ∀ k₁ k₂ : ZMod N,
      ∫ ω, eta k₁ ω * star (eta k₂ ω) ∂μ =
        if k₁ = k₂ then ((σ2 * (‖S ⟨k₁.val, ZMod.val_lt k₁⟩‖ ^ 2)⁻¹ : ℝ) : ℂ) else 0 := by
    intro k₁ k₂
    have hpt : (fun ω => eta k₁ ω * star (eta k₂ ω)) =
        fun ω => (c k₁ * star (c k₂)) * (W k₁ ω * star (W k₂ ω)) := by
      ext ω; rw [heta_eq, heta_eq, star_mul']; ring
    rw [hpt, integral_const_mul, hW_mc.2 k₁ k₂]
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [ite_true]
      rw [mul_star_eq_norm_sq_ofReal, hc_norm k₁]
      push_cast; ring
    · simp [hk]
  have heta_var : ∀ k : ZMod N,
      ∫ ω, ‖eta k ω‖ ^ 2 ∂μ = σ2 * (‖S ⟨k.val, ZMod.val_lt k⟩‖ ^ 2)⁻¹ := fun k => by
    have h1 := heta_cov k k
    simp_rw [mul_star_eq_norm_sq_ofReal, integral_complex_ofReal, ite_true] at h1
    exact Complex.ofReal_injective h1
  have hOut_mean : ∀ m : ZMod N, ∫ ω, noiseOut m ω ∂μ = 0 := fun m => by
    have hfun : (fun ω => noiseOut m ω) =
        fun ω => ((Real.sqrt (N : ℝ) : ℂ) * (N : ℂ)⁻¹) *
          ∑ k : ZMod N, (stdAddChar (k * m) : ℂ) * eta k ω := by
      ext ω; simp [noiseOut, normIdft_apply, ZMod.invDFT_apply, smul_eq_mul, mul_assoc]
    have heta_mean : ∀ k : ZMod N, ∫ ω, eta k ω ∂μ = 0 := fun k => by
      have hfun_k : (fun ω => eta k ω) = fun ω => c k * W k ω := funext (heta_eq k)
      rw [hfun_k, integral_const_mul, hW_mc.1 k, mul_zero]
    rw [hfun, integral_const_mul, integral_finsetSum _ fun k _ => (heta_int k).const_mul _]
    simp_rw [integral_const_mul, heta_mean, mul_zero, Finset.sum_const_zero, mul_zero]
  have hOut_var : ∀ m : ZMod N,
      ∫ ω, ‖noiseOut m ω‖ ^ 2 ∂μ = (σ2 / (N : ℝ)) * ∑ k : Fin N, (‖S k‖ ^ 2)⁻¹ := fun m => by
    have hcoef : ((Real.sqrt (N : ℝ) : ℂ) * (N : ℂ)⁻¹) *
        star ((Real.sqrt (N : ℝ) : ℂ) * (N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
      have hsq : (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) = (N : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_natCast]
      calc (Real.sqrt (N : ℝ) : ℂ) * (N : ℂ)⁻¹ * ((Real.sqrt (N : ℝ) : ℂ) * (N : ℂ)⁻¹)
          = ((Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ)) * (N : ℂ)⁻¹ * (N : ℂ)⁻¹ := by ring
        _ = (N : ℂ)⁻¹ := by rw [hsq, mul_inv_cancel₀ hNne, one_mul]
    have hpt : (fun ω => ((‖noiseOut m ω‖ ^ 2 : ℝ) : ℂ)) =
        fun ω => (N : ℂ)⁻¹ * ∑ k₁ : ZMod N, ∑ k₂ : ZMod N,
          ((stdAddChar (k₁ * m) * star (stdAddChar (k₂ * m)) : ℂ)) *
            (eta k₁ ω * star (eta k₂ ω)) := by
      ext ω
      rw [← mul_star_eq_norm_sq_ofReal]
      simp only [noiseOut, normIdft_apply, ZMod.invDFT_apply, smul_eq_mul, star_mul', star_sum]
      have hreassoc :
          (Real.sqrt (N : ℝ) : ℂ) * ((N : ℂ)⁻¹ * ∑ k₁ : ZMod N, stdAddChar (k₁ * m) * eta k₁ ω) *
              (star (Real.sqrt (N : ℝ) : ℂ) *
                (star ((N : ℂ)⁻¹) * ∑ k₂ : ZMod N, star (stdAddChar (k₂ * m)) * star (eta k₂ ω))) =
            (((Real.sqrt (N : ℝ) : ℂ) * (N : ℂ)⁻¹) *
              star ((Real.sqrt (N : ℝ) : ℂ) * (N : ℂ)⁻¹)) *
              ((∑ k₁ : ZMod N, stdAddChar (k₁ * m) * eta k₁ ω) *
                (∑ k₂ : ZMod N, star (stdAddChar (k₂ * m)) * star (eta k₂ ω))) := by
        rw [star_mul' (Real.sqrt (N : ℝ) : ℂ) (N : ℂ)⁻¹]; ring
      rw [hreassoc, hcoef, Finset.sum_mul_sum]
      congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hint_pair : ∀ k₁ k₂ : ZMod N,
        Integrable (fun ω => (stdAddChar (k₁ * m) * star (stdAddChar (k₂ * m))) *
          (eta k₁ ω * star (eta k₂ ω))) μ := fun k₁ k₂ =>
      (integrable_mul_of_memLp_two (heta_lp k₁) (memLp_star_two (heta_lp k₂))).const_mul _
    have hcalc : ((∫ ω, ‖noiseOut m ω‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ((N : ℂ)⁻¹) * ∑ k : ZMod N, ((σ2 * (‖S ⟨k.val, ZMod.val_lt k⟩‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, hpt, integral_const_mul,
        integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun k₂ _ => hint_pair k₁ k₂]
      congr 1; refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [integral_finsetSum _ fun k₂ _ => hint_pair k₁ k₂]
      have hterm : ∀ k₂ : ZMod N,
          (∫ ω, (stdAddChar (k₁ * m) * star (stdAddChar (k₂ * m))) *
            (eta k₁ ω * star (eta k₂ ω)) ∂μ) =
            if k₁ = k₂ then ((σ2 * (‖S ⟨k₁.val, ZMod.val_lt k₁⟩‖ ^ 2)⁻¹ : ℝ) : ℂ) else 0 := by
        intro k₂
        rw [integral_const_mul, heta_cov k₁ k₂]
        by_cases hk : k₁ = k₂
        · subst hk
          have hnorm1 : (stdAddChar (k₁ * m) : ℂ) * star (stdAddChar (k₁ * m)) = 1 := by
            rw [star_stdAddChar, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
          simp only [ite_true]; rw [hnorm1, one_mul]
        · simp [hk]
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hreal : ∫ ω, ‖noiseOut m ω‖ ^ 2 ∂μ =
        ((N : ℝ)⁻¹) * ∑ k : ZMod N, σ2 * (‖S ⟨k.val, ZMod.val_lt k⟩‖ ^ 2)⁻¹ := by
      apply Complex.ofReal_injective; rw [hcalc]; push_cast; rfl
    rw [hreal, ← Finset.mul_sum, sum_zmod_to_fin_eq (fun k => (‖S k‖ ^ 2)⁻¹)]; ring
  refine ⟨heta_var, hOut_mean, hOut_var, fun m => ?_⟩
  rw [hOut_var m]; simp_rw [heta_var, ← Finset.mul_sum, sum_zmod_to_fin_eq (fun k => (‖S k‖ ^ 2)⁻¹)]
  ring

/-- Exact per-cell noise variance preservation when subcarrier weights have constant modulus
`‖S_k‖ = 1`, together with SNR gain `N` (`paper_final.tex:535-536, 633-636`). -/
theorem noise_variance_preserved_and_snr_gain_of_unimodular {N M : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin N → ℂ) (hS : ∀ k : Fin N, ‖S k‖ = 1) (d : Fin M → ℂ)
    (w : ℤ → Ω → ℂ) (σ2 : ℝ) (hσ2 : 0 < σ2)
    (hw : ∀ r : ZMod N, MemLp (fun ω => truncateReceive N M (fun i => w i ω) r) 2 μ)
    (hmean : ∀ r : ZMod N, ∫ ω, truncateReceive N M (fun i => w i ω) r ∂μ = 0)
    (hvar : ∀ r : ZMod N, ∫ ω, ‖truncateReceive N M (fun i => w i ω) r‖ ^ 2 ∂μ = σ2)
    (huncorr : ∀ r₁ r₂ : ZMod N, r₁ ≠ r₂ →
      ∫ ω, truncateReceive N M (fun i => w i ω) r₁ *
        star (truncateReceive N M (fun i => w i ω) r₂) ∂μ = 0) :
    let W : ZMod N → Ω → ℂ := fun k ω =>
      normDft N (fun r => truncateReceive N M (fun i => w i ω) r) k
    let noiseOut : ZMod N → Ω → ℂ := fun m ω =>
      normIdft N (fun k : ZMod N =>
        (W k ω / S ⟨k.val, ZMod.val_lt k⟩) *
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)))
          m
    (∀ m : ZMod N, ∫ ω, ‖noiseOut m ω‖ ^ 2 ∂μ = σ2) ∧
      (∀ (m : ZMod N) (hm : m.val < M),
        let inputSigPow :=
          ((N : ℝ)⁻¹) * ∑ n : ZMod N, ‖d ⟨m.val, hm⟩ * ofdmSample N M S (n.val : ℤ)‖ ^ 2
        let outputSigPow := ‖(Real.sqrt (N : ℝ) : ℂ) * d ⟨m.val, hm⟩‖ ^ 2
        outputSigPow / ∫ ω, ‖noiseOut m ω‖ ^ 2 ∂μ = (N : ℝ) * (inputSigPow / σ2)) := by
  intro W noiseOut
  have hSne : ∀ k : Fin N, S k ≠ 0 := fun k hk => by
    have := hS k; rw [hk, norm_zero] at this; norm_num at this
  have hnv := noiseOut_mean_and_variance μ S hSne w σ2 hw hmean hvar huncorr
  have hsum1 : ∑ k : Fin N, (‖S k‖ ^ 2)⁻¹ = (N : ℝ) := by
    have h1 : ∀ k ∈ (Finset.univ : Finset (Fin N)), (‖S k‖ ^ 2)⁻¹ = 1 := fun k _ => by
      rw [hS k]; norm_num
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hnoise : ∀ m : ZMod N, ∫ ω, ‖noiseOut m ω‖ ^ 2 ∂μ = σ2 := fun m => by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [hnv.2.2.1 m, hsum1]
    field_simp [hN]
  refine ⟨hnoise, fun m hm => ?_⟩
  intro inputSigPow outputSigPow
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsample_eq : ∀ n : ZMod N,
      ofdmSample N M S (n.val : ℤ) =
        normIdft N (fun k : ZMod N => S ⟨k.val, ZMod.val_lt k⟩) n := fun n => by
    have hlt : (n.val : ℤ) < (N + (M - 1) : ℕ) := by have := ZMod.val_lt n; omega
    simp only [ofdmSample_def, ofdmSampleWithCp_def, Nat.cast_nonneg, true_and, hlt, ↓reduceIte,
      normIdft_apply, ZMod.invDFT_apply, smul_eq_mul]
    have hexp_eq : ∀ k : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((n.val : ℤ) : ℂ) / (N : ℂ)) =
          stdAddChar ((k.val : ZMod N) * n) := fun k => by
      have harg : (2 * Real.pi * Complex.I * (k : ℂ) * ((n.val : ℤ) : ℂ) / (N : ℂ)) =
          2 * Real.pi * Complex.I * (((k.val * n.val : ℕ) : ℤ) : ℂ) / (N : ℂ) := by
        push_cast; ring
      rw [harg, ← ZMod.stdAddChar_coe]
      congr 1; push_cast; simp
    simp_rw [hexp_eq]
    have hbij : (∑ k : Fin N, S k * stdAddChar ((k.val : ZMod N) * n)) =
        ∑ k : ZMod N, stdAddChar (k * n) * S ⟨k.val, ZMod.val_lt k⟩ :=
      Finset.sum_bij (fun (k : Fin N) _ => (k.val : ZMod N))
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ _ k₂ _ h => Fin.ext (by
          have hv := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt k₁.isLt, ZMod.val_natCast_of_lt k₂.isLt] at hv))
        (fun z _ => ⟨⟨z.val, ZMod.val_lt z⟩, Finset.mem_univ _, ZMod.natCast_zmod_val z⟩)
        (fun k _ => by
          rw [mul_comm]; congr 1
          exact congrArg S (Fin.ext (ZMod.val_natCast_of_lt k.isLt).symm))
    rw [hbij]
    have hsqN : (Real.sqrt (N : ℝ) : ℂ) * (N : ℂ)⁻¹ = (Real.sqrt (N : ℝ) : ℂ)⁻¹ := by
      have hsq : (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) = (N : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]
      rw [← hsq, mul_inv, ← mul_assoc, mul_inv_cancel₀ sqrt_natCast_ne_zero, one_mul]
    rw [← mul_assoc, hsqN]
  have hidft_sum : ∑ n : ZMod N, ‖ofdmSample N M S (n.val : ℤ)‖ ^ 2 = (N : ℝ) := by
    simp_rw [hsample_eq]
    rw [normIdft_sum_norm_sq]
    have h1 : ∀ k ∈ (Finset.univ : Finset (ZMod N)),
        ‖S ⟨k.val, ZMod.val_lt k⟩‖ ^ 2 = 1 := fun k _ => by
      rw [hS ⟨k.val, ZMod.val_lt k⟩]; norm_num
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one]
  have hin : inputSigPow = ‖d ⟨m.val, hm⟩‖ ^ 2 := by
    dsimp only [inputSigPow]
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, hidft_sum]
    field_simp [hN]
  have hout : outputSigPow = (N : ℝ) * ‖d ⟨m.val, hm⟩‖ ^ 2 := by
    dsimp only [outputSigPow]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [hnoise m, hin, hout]
  field_simp [ne_of_gt hσ2]

end ProbabilisticNoise

/-! ### Distributional Range-Compressed Signal (Eq. 23) -/

section DistributionalRangeCompression

open MeasureTheory

/-- Estimated reflectivity coefficient `ĝ_m` recovered via Eq. (9) from the compressed
estimate `d̂_m` (`paper_final.tex:625-627`). -/
@[expose] noncomputable def estimatedRcsFromCompressed (N : ℕ) (fc c : ℝ)
    (epsa Rm dHat : ℂ) : ℂ :=
  dHat / ((Real.sqrt (N : ℝ) : ℂ) * epsa *
    Complex.exp (-4 * Real.pi * Complex.I * (fc : ℂ) * Rm / (c : ℂ)))

lemma estimatedRcsFromCompressed_def (N : ℕ) (fc c : ℝ) (epsa Rm dHat : ℂ) :
    estimatedRcsFromCompressed N fc c epsa Rm dHat =
      dHat / ((Real.sqrt (N : ℝ) : ℂ) * epsa *
        Complex.exp (-4 * Real.pi * Complex.I * (fc : ℂ) * Rm / (c : ℂ))) := rfl

/-- Exact unbiased recovery `ĝ_m = g_m` in the noiseless case (`paper_final.tex:625-627`). -/
theorem estimatedRcsFromCompressed_noiseless {N : ℕ} (hN : 0 < N) (fc c : ℝ)
    (gm epsa Rm : ℂ) (hepsa : epsa ≠ 0) :
    estimatedRcsFromCompressed N fc c epsa Rm
        ((Real.sqrt (N : ℝ) : ℂ) * effectiveRcs fc c gm epsa Rm) = gm := by
  have hsq : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)))
  have hexp : Complex.exp (-4 * Real.pi * Complex.I * (fc : ℂ) * Rm / (c : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  rw [estimatedRcsFromCompressed_def, effectiveRcs_def]
  field_simp [hsq, hepsa, hexp]

/-- Distributional range-compressed signal `u_{ra}(·, η)` of Eq. (23) (`paper_final.tex:618-622`),
represented as a linear functional on test functions `φ : ℝ → ℂ` using Dirac point measures
`δ(t - 2 R_m(η) / c)`. -/
@[expose] noncomputable def rangeCompressedSignalFunctional (N M : ℕ) (fc c : ℝ)
    (epsa : ℂ) (Rm : Fin M → ℝ) (gHat : Fin M → ℂ) (wra : (ℝ → ℂ) → ℂ)
    (φ : ℝ → ℂ) : ℂ :=
  (Real.sqrt (N : ℝ) : ℂ) *
    ∑ m : Fin M, gHat m *
      (∫ t : ℝ, φ t ∂(Measure.dirac (2 * Rm m / c))) * epsa *
      Complex.exp (-4 * Real.pi * Complex.I * (fc : ℂ) * (Rm m : ℂ) / (c : ℂ)) + wra φ

lemma rangeCompressedSignalFunctional_def (N M : ℕ) (fc c : ℝ)
    (epsa : ℂ) (Rm : Fin M → ℝ) (gHat : Fin M → ℂ) (wra : (ℝ → ℂ) → ℂ)
    (φ : ℝ → ℂ) :
    rangeCompressedSignalFunctional N M fc c epsa Rm gHat wra φ =
      (Real.sqrt (N : ℝ) : ℂ) *
        ∑ m : Fin M, gHat m *
          (∫ t : ℝ, φ t ∂(Measure.dirac (2 * Rm m / c))) * epsa *
          Complex.exp (-4 * Real.pi * Complex.I * (fc : ℂ) * (Rm m : ℂ) / (c : ℂ)) + wra φ :=
  rfl

/-- Evaluation of the distributional range-compressed signal Eq. (23) against any test function
`φ : ℝ → ℂ` via `estimatedRcsFromCompressed`. -/
theorem rangeCompressedSignalFunctional_eq_eval {N M : ℕ} (hN : 0 < N) (fc c : ℝ)
    (epsa : ℂ) (hepsa : epsa ≠ 0) (Rm : Fin M → ℝ) (dHat : Fin M → ℂ)
    (wra : (ℝ → ℂ) → ℂ) (φ : ℝ → ℂ) :
    let gHat := fun m : Fin M => estimatedRcsFromCompressed N fc c epsa (Rm m : ℂ) (dHat m)
    rangeCompressedSignalFunctional N M fc c epsa Rm gHat wra φ =
      (∑ m : Fin M, dHat m * φ (2 * Rm m / c)) + wra φ := by
  intro gHat
  rw [rangeCompressedSignalFunctional_def]
  have hsq : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)))
  have hdirac : ∀ m : Fin M, ∫ t : ℝ, φ t ∂(Measure.dirac (2 * Rm m / c)) = φ (2 * Rm m / c) :=
    fun m => integral_dirac φ (2 * Rm m / c)
  rw [Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have hexp : Complex.exp (-4 * Real.pi * Complex.I * (fc : ℂ) * (Rm m : ℂ) / (c : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  dsimp only [gHat]
  rw [hdirac m, estimatedRcsFromCompressed_def]
  field_simp [hsq, hepsa, hexp]

/-- Combined noiseless sufficient-CP Eq. (23) theorem: plugging the range-compressed estimates
`d̂_m` from `rangeCompression_noiseless_zero_sidelobes` into `estimatedRcsFromCompressed` yields
exact zero-IRCI recovery `ĝ_m = g_m` and concentrates `u_{ra}(·, η)` cleanly at the target
delays `2 R_m(η) / c`. -/
theorem rangeCompressedSignalFunctional_zero_irci {N M : ℕ} [NeZero N]
    (hM : 1 ≤ M) (hMN : M ≤ N) (fc c : ℝ) (epsa : ℂ) (hepsa : epsa ≠ 0)
    (Rm : Fin M → ℝ) (g : Fin M → ℂ)
    (S : Fin N → ℂ) (hS : ∀ k : Fin N, S k ≠ 0) (φ : ℝ → ℂ) :
    let d : Fin M → ℂ := fun m => effectiveRcs fc c (g m) epsa (Rm m : ℂ)
    let s := ofdmSample N M S
    let U := normDft N (truncateReceive N M (receivedSample M d s 0))
    let S' := normDft N (shiftedOfdmBlock N M s)
    let dHat : Fin M → ℂ := fun m => rangeCompressedRcs N U S' (m.1 : ZMod N)
    let gHat : Fin M → ℂ := fun m =>
      estimatedRcsFromCompressed N fc c epsa (Rm m : ℂ) (dHat m)
    (∀ m : Fin M, gHat m = g m) ∧
      rangeCompressedSignalFunctional N M fc c epsa Rm gHat (fun _ => 0) φ =
        (Real.sqrt (N : ℝ) : ℂ) * ∑ m : Fin M, d m * φ (2 * Rm m / c) := by
  intro d s U S' dHat gHat
  have hdHat : ∀ m : Fin M, dHat m = (Real.sqrt (N : ℝ) : ℂ) * d m := fun m => by
    have hm_lt : ((m.1 : ZMod N)).val < M := by
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le m.isLt hMN)]; exact m.isLt
    have hrc := rangeCompression_noiseless_zero_sidelobes hM hMN S hS d (m.1 : ZMod N)
    simp only [hm_lt, ↓reduceDIte] at hrc
    have hval : ((m.1 : ZMod N)).val = m.1 :=
      ZMod.val_natCast_of_lt (lt_of_lt_of_le m.isLt hMN)
    simpa [dHat, s, U, S', hval] using hrc
  have hgHat : ∀ m : Fin M, gHat m = g m := fun m => by
    dsimp only [gHat]; rw [hdHat m]
    exact estimatedRcsFromCompressed_noiseless (NeZero.pos N) fc c (g m) epsa (Rm m : ℂ) hepsa
  refine ⟨hgHat, ?_⟩
  rw [rangeCompressedSignalFunctional_eq_eval (NeZero.pos N) fc c epsa hepsa Rm dHat (fun _ => 0) φ,
    add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_; rw [hdHat m]; ring

end DistributionalRangeCompression

end Papers.arxiv_1306_3604
