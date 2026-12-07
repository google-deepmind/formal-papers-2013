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

/-!
# Insufficient Cyclic Prefix Analysis for OFDM SAR (`arXiv:1306.3604v2`)

Formalization of the insufficient cyclic prefix (`Mbar < M - 1`) signal decomposition,
inter-range-cell interference (IRCI) matrix operator, frequency-domain IRCI expansion, and a
concrete counterexample to the unshifted exponent printed in the source formula.
-/

public section

namespace Papers.arxiv_1306_3604

open scoped BigOperators Matrix
open Complex Real ZMod

/-! ### Insufficient-CP Transmitted Sequence on the `(N + M - 1)`-Sample Grid -/

/-- Discrete-time insufficient-CP transmitted sequence (`Mbar < M - 1`) aligned on the
`(N + M - 1)`-sample grid: positions `0 ≤ j < M - 1 - Mbar` are zero, and positions
`M - 1 - Mbar ≤ j < N + M - 1` carry `ofdmSample N M S j`. -/
@[expose] noncomputable def insufficientCpGridSample (N M Mbar : ℕ) (S : Fin N → ℂ)
    (j : ℤ) : ℂ :=
  if ((M - 1 - Mbar : ℕ) : ℤ) ≤ j ∧ j < ((N + M - 1 : ℕ) : ℤ) then
    ofdmSample N M S j
  else
    0

lemma insufficientCpGridSample_def (N M Mbar : ℕ) (S : Fin N → ℂ) (j : ℤ) :
    insufficientCpGridSample N M Mbar S j =
      if ((M - 1 - Mbar : ℕ) : ℤ) ≤ j ∧ j < ((N + M - 1 : ℕ) : ℤ) then
        ofdmSample N M S j
      else
        0 :=
  rfl

@[simp]
lemma insufficientCpGridSample_apply (N M Mbar : ℕ) (S : Fin N → ℂ) (j : ℤ) :
    insufficientCpGridSample N M Mbar S j =
      if ((M - 1 - Mbar : ℕ) : ℤ) ≤ j ∧ j < ((N + M - 1 : ℕ) : ℤ) then
        ofdmSample N M S j
      else
        0 :=
  rfl

/-- Difference between the sufficient-CP sequence and the insufficient-CP sequence on the
`(N + M - 1)`-sample grid: supported strictly on the missing CP prefix `0 ≤ j < M - 1 - Mbar`. -/
lemma ofdmSample_sub_insufficientCpGridSample {N M Mbar : ℕ} (hM : 1 ≤ M) (hMbar : Mbar < M - 1)
    (S : Fin N → ℂ) (j : ℤ) :
    ofdmSample N M S j - insufficientCpGridSample N M Mbar S j =
      if 0 ≤ j ∧ j < ((M - 1 - Mbar : ℕ) : ℤ) then ofdmSample N M S j else 0 := by
  rw [insufficientCpGridSample_def]
  by_cases h0 : 0 ≤ j
  · by_cases hmid : j < ((M - 1 - Mbar : ℕ) : ℤ)
    · have hnot : ¬ (((M - 1 - Mbar : ℕ) : ℤ) ≤ j ∧ j < ((N + M - 1 : ℕ) : ℤ)) := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
        ite_eq_left_iff.mpr (fun h => absurd ⟨h0, hmid⟩ h), sub_zero]
    · by_cases hhi : j < ((N + M - 1 : ℕ) : ℤ)
      · have hin : ((M - 1 - Mbar : ℕ) : ℤ) ≤ j ∧ j < ((N + M - 1 : ℕ) : ℤ) := ⟨by omega, hhi⟩
        have hnot : ¬ (0 ≤ j ∧ j < ((M - 1 - Mbar : ℕ) : ℤ)) := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hin h),
          ite_eq_right_iff.mpr (fun h => absurd h hnot), sub_self]
      · have hnot1 : ¬ (((M - 1 - Mbar : ℕ) : ℤ) ≤ j ∧ j < ((N + M - 1 : ℕ) : ℤ)) := by omega
        have hnot2 : ¬ (0 ≤ j ∧ j < ((M - 1 - Mbar : ℕ) : ℤ)) := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot1),
          ite_eq_right_iff.mpr (fun h => absurd h hnot2), sub_zero, ofdmSample_def,
          ofdmSampleWithCp_def, ite_eq_right_iff.mpr (fun h => by omega)]
  · have hnot1 : ¬ (((M - 1 - Mbar : ℕ) : ℤ) ≤ j ∧ j < ((N + M - 1 : ℕ) : ℤ)) := by omega
    have hnot2 : ¬ (0 ≤ j ∧ j < ((M - 1 - Mbar : ℕ) : ℤ)) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot1),
      ite_eq_right_iff.mpr (fun h => absurd h hnot2), sub_zero, ofdmSample_def,
      ofdmSampleWithCp_def, ite_eq_right_iff.mpr (fun h => by omega)]

/-- Within the active `(N + M - 1)`-sample window, `ofdmSample N M S` is `N`-periodic. -/
lemma ofdmSample_periodic_in_window {N M : ℕ} [NeZero N] (S : Fin N → ℂ) {j : ℤ}
    (hj0 : 0 ≤ j) (hjN : j + (N : ℤ) < ((N + M - 1 : ℕ) : ℤ)) :
    ofdmSample N M S (j + (N : ℤ)) = ofdmSample N M S j := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  conv_lhs => rw [ofdmSample_def, ofdmSampleWithCp_def]
  conv_rhs => rw [ofdmSample_def, ofdmSampleWithCp_def]
  rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, by omega⟩ h),
    ite_eq_left_iff.mpr (fun h => absurd ⟨hj0, by omega⟩ h)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hphase :
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((j + (N : ℤ) : ℤ) : ℂ) / (N : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ) +
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hN0]
  rw [hphase, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-! ### Interference Residual Vector and Interference Channel Matrix -/

/-- Missing-CP residual vector `ū` indexed by `ZMod N`, corresponding to row index
`n = r.val + M - 1`. -/
@[expose] noncomputable def cpLossVec (N M Mbar : ℕ) (d : Fin M → ℂ) (s : ℤ → ℂ)
    (r : ZMod N) : ℂ :=
  ∑ m : Fin M,
    if Mbar + 1 + r.val ≤ m.1 then
      d m * s ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ))
    else
      0

lemma cpLossVec_def (N M Mbar : ℕ) (d : Fin M → ℂ) (s : ℤ → ℂ) (r : ZMod N) :
    cpLossVec N M Mbar d s r =
      ∑ m : Fin M,
        if Mbar + 1 + r.val ≤ m.1 then
          d m * s ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ))
        else
          0 :=
  rfl

@[simp]
lemma cpLossVec_apply (N M Mbar : ℕ) (d : Fin M → ℂ) (s : ℤ → ℂ) (r : ZMod N) :
    cpLossVec N M Mbar d s r =
      ∑ m : Fin M,
        if Mbar + 1 + r.val ≤ m.1 then
          d m * s ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ))
        else
          0 :=
  rfl

/-- `N × N` interference matrix `H̄` capturing the missing cyclic prefix entries in the
upper-right block `(r, c)` with `r.val < M - 1 - Mbar` and
`N - M + 1 + r.val ≤ c.val ≤ N - Mbar - 1`. -/
@[expose] def cpLossMatrix (N M Mbar : ℕ) (d : Fin M → ℂ) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  fun r c =>
    if r.val < M - 1 - Mbar ∧ N - M + 1 + r.val ≤ c.val ∧ c.val ≤ N - Mbar - 1 then
      zeroPaddedRcs N M d (r - c)
    else
      0

lemma cpLossMatrix_def (N M Mbar : ℕ) (d : Fin M → ℂ) :
    cpLossMatrix N M Mbar d =
      fun r c =>
        if r.val < M - 1 - Mbar ∧ N - M + 1 + r.val ≤ c.val ∧ c.val ≤ N - Mbar - 1 then
          zeroPaddedRcs N M d (r - c)
        else
          0 :=
  rfl

@[simp]
lemma cpLossMatrix_apply (N M Mbar : ℕ) (d : Fin M → ℂ) (r c : ZMod N) :
    cpLossMatrix N M Mbar d r c =
      if r.val < M - 1 - Mbar ∧ N - M + 1 + r.val ≤ c.val ∧ c.val ≤ N - Mbar - 1 then
        zeroPaddedRcs N M d (r - c)
      else
        0 :=
  rfl

/-- Tail vanishing of the interference residual: `ū_{r + M - 1} = 0` whenever
`M - 1 - Mbar ≤ r.val` (equivalently `n = r + M - 1 ≥ 2M - Mbar - 2`). -/
theorem cpLossVec_eq_zero_of_ge {N M Mbar : ℕ} (d : Fin M → ℂ)
    (s : ℤ → ℂ) {r : ZMod N} (hr : M - 1 - Mbar ≤ r.val) :
    cpLossVec N M Mbar d s r = 0 := by
  rw [cpLossVec_def]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hnot : ¬ (Mbar + 1 + r.val ≤ m.1) := by
    have hm : m.1 < M := m.2
    omega
  simp [hnot]

private lemma zmod_sub_val_of_lt {N : ℕ} [NeZero N] {r c : ZMod N} (hrc : r.val < c.val) :
    (r - c).val = N + r.val - c.val := by
  have hcN : c.val < N := ZMod.val_lt c
  have hlt : N + r.val - c.val < N := by omega
  have hcast : ((N + r.val - c.val : ℕ) : ZMod N) = r - c := by
    have hsub : N + r.val - c.val + c.val = N + r.val := by omega
    have h1 : ((N + r.val - c.val + c.val : ℕ) : ZMod N) = ((N + r.val : ℕ) : ZMod N) := by
      rw [hsub]
    push_cast at h1
    simp only [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val] at h1
    exact eq_sub_of_add_eq h1
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

private lemma zmod_sub_val_of_ge {N : ℕ} [NeZero N] {r c : ZMod N} (hrc : c.val ≤ r.val) :
    (r - c).val = r.val - c.val := by
  have hrN : r.val < N := ZMod.val_lt r
  have hlt : r.val - c.val < N := by omega
  have hcast : ((r.val - c.val : ℕ) : ZMod N) = r - c := by
    have hsub : r.val - c.val + c.val = r.val := by omega
    have h1 : ((r.val - c.val + c.val : ℕ) : ZMod N) = (r.val : ZMod N) := by
      rw [hsub]
    push_cast at h1
    simp only [ZMod.natCast_zmod_val] at h1
    exact eq_sub_of_add_eq h1
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

/-- Matrix representation `ū = H̄ s'` of the missing-CP interference residual vector. -/
theorem cpLossVec_eq_cpLossMatrix_mulVec {N M Mbar : ℕ} [NeZero N] (hM : 1 ≤ M) (hMN : M ≤ N)
    (S : Fin N → ℂ) (d : Fin M → ℂ) :
    cpLossVec N M Mbar d (ofdmSample N M S) =
      cpLossMatrix N M Mbar d *ᵥ shiftedOfdmBlock N M (ofdmSample N M S) := by
  ext r
  by_cases hr : r.val < M - 1 - Mbar
  · simp only [cpLossVec_apply, Matrix.mulVec, dotProduct, cpLossMatrix_apply, hr, true_and,
      ite_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_nbij'
      (fun m : Fin M => ((N + r.val - m.1 : ℕ) : ZMod N))
      (fun c : ZMod N => ⟨(N + r.val - c.val) % M, Nat.mod_lt _ (by omega)⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      have hmM : m.1 < M := m.2
      have hlt : N + r.val - m.1 < N := by omega
      rw [ZMod.val_natCast_of_lt hlt]
      omega
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hcN : c.val < N := ZMod.val_lt c
      have hltM : N + r.val - c.val < M := by omega
      rw [Nat.mod_eq_of_lt hltM]
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hmM : m.1 < M := m.2
      have hlt : N + r.val - m.1 < N := by omega
      ext
      dsimp only
      rw [ZMod.val_natCast_of_lt hlt,
        Nat.mod_eq_of_lt (by omega : N + r.val - (N + r.val - m.1) < M)]
      omega
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hcN : c.val < N := ZMod.val_lt c
      have hltM : N + r.val - c.val < M := by omega
      have hltN : N + r.val - (N + r.val - c.val) % M < N := by
        rw [Nat.mod_eq_of_lt hltM]
        omega
      apply ZMod.val_injective
      rw [ZMod.val_natCast_of_lt hltN, Nat.mod_eq_of_lt hltM]
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hmM : m.1 < M := m.2
      have hc_lt : N + r.val - m.1 < N := by omega
      set c : ZMod N := ((N + r.val - m.1 : ℕ) : ZMod N)
      have hc_val : c.val = N + r.val - m.1 := ZMod.val_natCast_of_lt hc_lt
      have hrc : r.val < c.val := by omega
      have hsub_val : (r - c).val = m.1 := by
        rw [zmod_sub_val_of_lt hrc, hc_val]
        omega
      have hsub_lt : (r - c).val < M := by omega
      rw [zeroPaddedRcs_apply]
      split_ifs
      have hfin : (⟨(r - c).val, hsub_lt⟩ : Fin M) = m := Fin.ext hsub_val
      rw [hfin, shiftedOfdmBlock_apply]
      congr 1
      set idx : ℤ := (r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ)
      have hshift : (c.val : ℤ) + ((M - 1 : ℕ) : ℤ) = idx + (N : ℤ) := by
        dsimp only [idx]
        omega
      rw [hshift]
      exact (ofdmSample_periodic_in_window S (by dsimp only [idx]; omega)
        (by dsimp only [idx]; omega)).symm
  · have hr_ge : M - 1 - Mbar ≤ r.val := by omega
    rw [cpLossVec_eq_zero_of_ge d (ofdmSample N M S) hr_ge]
    simp [Matrix.mulVec, dotProduct, cpLossMatrix_apply, hr]

/-- Truncated received difference between sufficient CP and insufficient CP equals `cpLossVec`. -/
theorem truncateReceive_sub_insufficientCp_eq_cpLossVec {N M Mbar : ℕ} (hM : 1 ≤ M)
    (hMbar : Mbar < M - 1) (S : Fin N → ℂ) (d : Fin M → ℂ) (w : ℤ → ℂ) :
    truncateReceive N M (receivedSample M d (ofdmSample N M S) w) -
      truncateReceive N M (receivedSample M d (insufficientCpGridSample N M Mbar S) w) =
      cpLossVec N M Mbar d (ofdmSample N M S) := by
  ext r
  simp only [Pi.sub_apply, truncateReceive_apply, receivedSample_def, cpLossVec_apply]
  have hsub :
      (∑ m : Fin M, d m * ofdmSample N M S ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ))) +
        w ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ)) -
      ((∑ m : Fin M,
          d m * insufficientCpGridSample N M Mbar S ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ))) +
        w ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ))) =
      ∑ m : Fin M,
        d m * (ofdmSample N M S ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ)) -
          insufficientCpGridSample N M Mbar S ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ))) := by
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsub]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ofdmSample_sub_insufficientCpGridSample hM hMbar S]
  have hm : m.1 < M := m.2
  by_cases hcond : Mbar + 1 + r.val ≤ m.1
  · have hrange :
        0 ≤ (r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ) ∧
          (r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ) < ((M - 1 - Mbar : ℕ) : ℤ) := by
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hrange h),
      ite_eq_left_iff.mpr (fun h => absurd hcond h)]
  · have hnot :
        ¬ (0 ≤ (r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ) ∧
          (r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ) < ((M - 1 - Mbar : ℕ) : ℤ)) := by
      omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
      ite_eq_right_iff.mpr (fun h => absurd h hcond), mul_zero]

private theorem truncateReceive_sufficientCp_eq_circulant {N M : ℕ} [NeZero N] (hM : 1 ≤ M)
    (hMN : M ≤ N) (S : Fin N → ℂ) (d : Fin M → ℂ) (w : ℤ → ℂ) :
    truncateReceive N M (receivedSample M d (ofdmSample N M S) w) =
      channelCirculant N M d *ᵥ shiftedOfdmBlock N M (ofdmSample N M S) +
        truncateReceive N M w := by
  ext r
  simp only [truncateReceive_apply, receivedSample_def, Pi.add_apply, Matrix.mulVec, dotProduct,
    channelCirculant_apply]
  congr 1
  rw [← Equiv.sum_comp (Equiv.subLeft r)]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, zeroPaddedRcs_apply]
  have hfilt :
      (∑ x : ZMod N,
          (if h : x.val < M then d ⟨x.val, h⟩ else 0) *
            shiftedOfdmBlock N M (ofdmSample N M S) (r - x)) =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod N => x.val < M),
          if h : x.val < M then d ⟨x.val, h⟩ * shiftedOfdmBlock N M (ofdmSample N M S) (r - x)
          else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  refine Eq.trans ?_ hfilt.symm
  refine Finset.sum_nbij' (M := ℂ)
    (s := Finset.univ)
    (t := Finset.univ.filter (fun x : ZMod N => x.val < M))
    (fun m : Fin M => (m.1 : ZMod N))
    (fun j : ZMod N => ⟨j.val % M, Nat.mod_lt _ (by omega)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro m _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmM : m.1 < M := m.2
    rw [ZMod.val_natCast_of_lt (by omega)]
    exact hmM
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  · intro m _
    have hmM : m.1 < M := m.2
    ext
    dsimp only
    rw [ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt hmM]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    dsimp only
    rw [Nat.mod_eq_of_lt hj, ZMod.natCast_zmod_val]
  · intro m _
    have hmM : m.1 < M := m.2
    have hmN : m.1 < N := by omega
    have hval : ((m.1 : ZMod N)).val = m.1 := ZMod.val_natCast_of_lt hmN
    have hlt : ((m.1 : ZMod N)).val < M := by omega
    split_ifs
    have hfin : (⟨((m.1 : ZMod N)).val, hlt⟩ : Fin M) = m := Fin.ext hval
    rw [hfin, shiftedOfdmBlock_apply]
    congr 1
    by_cases hmr : m.1 ≤ r.val
    · have hsub_val : (r - (m.1 : ZMod N)).val = r.val - m.1 := by
        rw [zmod_sub_val_of_ge (by omega), hval]
      congr 1
      rw [hsub_val, Int.ofNat_sub hmr]
      ring
    · have hsub_val : (r - (m.1 : ZMod N)).val = N + r.val - m.1 := by
        rw [zmod_sub_val_of_lt (by omega), hval]
      have hshift :
          (((r - (m.1 : ZMod N)).val : ℤ) + ((M - 1 : ℕ) : ℤ)) =
            ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (m : ℤ)) + (N : ℤ) := by
        rw [hsub_val]
        omega
      rw [hshift]
      exact (ofdmSample_periodic_in_window S (by omega) (by omega)).symm

/-- Received vector decomposition under insufficient cyclic prefix:
`Δu = H s' - H̄ s' + w'`. -/
theorem insufficientCp_received_decomp {N M Mbar : ℕ} [NeZero N] (hM : 1 ≤ M) (hMN : M ≤ N)
    (hMbar : Mbar < M - 1) (S : Fin N → ℂ) (d : Fin M → ℂ) (w : ℤ → ℂ) :
    truncateReceive N M (receivedSample M d (insufficientCpGridSample N M Mbar S) w) =
      channelCirculant N M d *ᵥ shiftedOfdmBlock N M (ofdmSample N M S) -
        cpLossMatrix N M Mbar d *ᵥ shiftedOfdmBlock N M (ofdmSample N M S) +
        truncateReceive N M w := by
  have h1 := truncateReceive_sub_insufficientCp_eq_cpLossVec hM hMbar S d w
  have h2 := truncateReceive_sufficientCp_eq_circulant hM hMN S d w
  have h3 := cpLossVec_eq_cpLossMatrix_mulVec (Mbar := Mbar) hM hMN S d
  have h4 :
      truncateReceive N M (receivedSample M d (insufficientCpGridSample N M Mbar S) w) =
        truncateReceive N M (receivedSample M d (ofdmSample N M S) w) -
          cpLossVec N M Mbar d (ofdmSample N M S) := by
    rw [← h1]
    abel
  rw [h4, h2, h3]
  abel

/-! ### Frequency-Domain Decomposition and IRCI Formula -/

/-- Inter-range-cell interference (IRCI) term `ξ_m` induced by an insufficient cyclic prefix
`Mbar < M - 1`. -/
@[expose] noncomputable def irciTerm (N M Mbar : ℕ) [NeZero N] (S : Fin N → ℂ) (d : Fin M → ℂ)
    (s : ℤ → ℂ) (m : ZMod N) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ k : ZMod N, (S ⟨k.val, ZMod.val_lt k⟩)⁻¹ *
    (∑ r : ZMod N,
      if r.val < M - 1 - Mbar then
        (∑ mt : Fin M,
          if Mbar + 1 + r.val ≤ mt.1 then
            d mt * s ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (mt : ℤ))
          else
            0) *
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
            ((r.val + M - 1 : ℕ) - (m.val : ℂ)) / (N : ℂ))
      else
        0)

lemma irciTerm_def (N M Mbar : ℕ) [NeZero N] (S : Fin N → ℂ) (d : Fin M → ℂ) (s : ℤ → ℂ)
    (m : ZMod N) :
    irciTerm N M Mbar S d s m =
      ((N : ℂ)⁻¹) * ∑ k : ZMod N, (S ⟨k.val, ZMod.val_lt k⟩)⁻¹ *
        (∑ r : ZMod N,
          if r.val < M - 1 - Mbar then
            (∑ mt : Fin M,
              if Mbar + 1 + r.val ≤ mt.1 then
                d mt * s ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (mt : ℤ))
              else
                0) *
              Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
                ((r.val + M - 1 : ℕ) - (m.val : ℂ)) / (N : ℂ))
          else
            0) :=
  rfl

@[simp]
lemma irciTerm_apply (N M Mbar : ℕ) [NeZero N] (S : Fin N → ℂ) (d : Fin M → ℂ) (s : ℤ → ℂ)
    (m : ZMod N) :
    irciTerm N M Mbar S d s m =
      ((N : ℂ)⁻¹) * ∑ k : ZMod N, (S ⟨k.val, ZMod.val_lt k⟩)⁻¹ *
        (∑ r : ZMod N,
          if r.val < M - 1 - Mbar then
            (∑ mt : Fin M,
              if Mbar + 1 + r.val ≤ mt.1 then
                d mt * s ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (mt : ℤ))
              else
                0) *
              Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
                ((r.val + M - 1 : ℕ) - (m.val : ℂ)) / (N : ℂ))
          else
            0) :=
  rfl

private lemma normDft_add {N : ℕ} [NeZero N] (x y : ZMod N → ℂ) :
    normDft N (x + y) = normDft N x + normDft N y := by
  ext k
  simp [normDft_apply, map_add, mul_add]

private lemma normDft_sub {N : ℕ} [NeZero N] (x y : ZMod N → ℂ) :
    normDft N (x - y) = normDft N x - normDft N y := by
  ext k
  simp [normDft_apply, map_sub, mul_sub]

private lemma normIdft_add {N : ℕ} [NeZero N] (X Y : ZMod N → ℂ) :
    normIdft N (X + Y) = normIdft N X + normIdft N Y := by
  ext m
  simp [normIdft_apply, map_add, mul_add]

private lemma normIdft_sub {N : ℕ} [NeZero N] (X Y : ZMod N → ℂ) :
    normIdft N (X - Y) = normIdft N X - normIdft N Y := by
  ext m
  simp [normIdft_apply, map_sub, mul_sub]

private lemma normDft_circulant_mulVec {N M : ℕ} [NeZero N] (d : Fin M → ℂ) (x : ZMod N → ℂ)
    (k : ZMod N) :
    normDft N (channelCirculant N M d *ᵥ x) k =
      ZMod.dft (zeroPaddedRcs N M d) k * normDft N x k := by
  simp only [normDft_apply, ZMod.dft_apply, Matrix.mulVec, dotProduct, channelCirculant_apply,
    smul_eq_mul]
  have hconv :
      (∑ r : ZMod N,
          ZMod.stdAddChar (-(r * k)) * ∑ c : ZMod N, zeroPaddedRcs N M d (r - c) * x c) =
        (∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * zeroPaddedRcs N M d j) *
          (∑ c : ZMod N, ZMod.stdAddChar (-(c * k)) * x c) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight c)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    have hchar :
        ZMod.stdAddChar (-((j + c) * k)) =
          ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (-(c * k)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hchar]
    ring
  rw [hconv]
  ring

private lemma normDft_shiftedOfdmBlock {N M : ℕ} [NeZero N] (S : Fin N → ℂ) (k : ZMod N) :
    normDft N (shiftedOfdmBlock N M (ofdmSample N M S)) k =
      S ⟨k.val, ZMod.val_lt k⟩ *
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * ((M - 1 : ℕ) : ℂ) / (N : ℂ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr hNpos
  let X : ZMod N → ℂ := fun q =>
    S ⟨q.val, ZMod.val_lt q⟩ * ZMod.stdAddChar (q * ((M - 1 : ℕ) : ZMod N))
  have hblock : shiftedOfdmBlock N M (ofdmSample N M S) = normIdft N X := by
    ext c
    have hcN : c.val < N := ZMod.val_lt c
    simp only [shiftedOfdmBlock_apply, ofdmSample_def, ofdmSampleWithCp_def, normIdft_apply,
      ZMod.invDFT_apply, smul_eq_mul, X]
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, by omega⟩ h)]
    have hmul :
        ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
            (∑ q : Fin N,
              S q * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) *
                (((c.val : ℤ) + ((M - 1 : ℕ) : ℤ) : ℤ) : ℂ) / (N : ℂ))) =
          (Real.sqrt (N : ℝ) : ℂ) * ((N : ℂ)⁻¹ *
            (∑ q : ZMod N,
              ZMod.stdAddChar (q * c) *
                (S ⟨q.val, ZMod.val_lt q⟩ * ZMod.stdAddChar (q * ((M - 1 : ℕ) : ZMod N))))) := by
      have hscale :
          ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (Real.sqrt (N : ℝ) : ℂ) * ((N : ℂ)⁻¹) := by
        have hsq : (Real.sqrt (N : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
          exact_mod_cast Real.sq_sqrt (le_of_lt hNpos)
        field_simp [hsqrt, hN0]
        exact hsq.symm
      rw [hscale, mul_assoc]
      congr 2
      refine Finset.sum_nbij'
        (fun q : Fin N => (q.1 : ZMod N))
        (fun q : ZMod N => ⟨q.val, ZMod.val_lt q⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ => Finset.mem_univ _)
        (fun q _ => Fin.ext (ZMod.val_natCast_of_lt q.2))
        (fun q _ => ZMod.natCast_zmod_val q)
        (fun q _ => ?_)
      have hqval : ((q.1 : ZMod N)).val = q.1 := ZMod.val_natCast_of_lt q.2
      have hfin : (⟨((q.1 : ZMod N)).val, ZMod.val_lt (q.1 : ZMod N)⟩ : Fin N) = q :=
        Fin.ext hqval
      rw [hfin]
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) *
              (((c.val : ℤ) + ((M - 1 : ℕ) : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
            ZMod.stdAddChar ((q.1 : ZMod N) * c) *
              ZMod.stdAddChar ((q.1 : ZMod N) * ((M - 1 : ℕ) : ZMod N)) := by
        rw [← AddChar.map_add_eq_mul]
        have harg :
            (q.1 : ZMod N) * c + (q.1 : ZMod N) * ((M - 1 : ℕ) : ZMod N) =
              (((q.1 : ℤ) * ((c.val : ℤ) + ((M - 1 : ℕ) : ℤ)) : ℤ) : ZMod N) := by
          push_cast
          simp only [ZMod.natCast_zmod_val]
          ring
        rw [harg, ZMod.stdAddChar_coe]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    exact hmul
  rw [hblock]
  simp only [normDft_apply]
  have hinv : ZMod.dft (normIdft N X) k = (Real.sqrt (N : ℝ) : ℂ) * X k := by
    have hsmul : normIdft N X = (Real.sqrt (N : ℝ) : ℂ) • (ZMod.dft.symm X : ZMod N → ℂ) := rfl
    rw [hsmul, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
  rw [hinv, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
  dsimp only [X]
  congr 1
  have harg : k * ((M - 1 : ℕ) : ZMod N) =
      (((k.val : ℤ) * ((M - 1 : ℕ) : ℤ) : ℤ) : ZMod N) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [harg, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Frequency-domain decomposition under insufficient cyclic prefix:
`U_k = D_k S'_k - Ū_k + W_k`. -/
theorem insufficientCp_freq_decomp {N M Mbar : ℕ} [NeZero N] (hM : 1 ≤ M) (hMN : M ≤ N)
    (hMbar : Mbar < M - 1) (S : Fin N → ℂ) (d : Fin M → ℂ) (w : ℤ → ℂ) (k : ZMod N) :
    normDft N (truncateReceive N M (receivedSample M d (insufficientCpGridSample N M Mbar S) w)) k =
      ZMod.dft (zeroPaddedRcs N M d) k *
          normDft N (shiftedOfdmBlock N M (ofdmSample N M S)) k -
        normDft N (cpLossVec N M Mbar d (ofdmSample N M S)) k +
        normDft N (truncateReceive N M w) k := by
  have hrec := insufficientCp_received_decomp hM hMN hMbar S d w
  have hvec := cpLossVec_eq_cpLossMatrix_mulVec (Mbar := Mbar) hM hMN S d
  rw [hrec, ← hvec]
  simp only [normDft_add, normDft_sub, Pi.add_apply, Pi.sub_apply, normDft_circulant_mulVec]

/-- Range-compressed RCS decomposition under insufficient cyclic prefix:
`d̂_m = √N · d_m - ξ_m + w̃_m` for `m < M`, and `-ξ_m + w̃_m` for `M ≤ m < N`. -/
theorem insufficientCp_rangeCompression_decomp {N M Mbar : ℕ} [NeZero N] (hM : 1 ≤ M) (hMN : M ≤ N)
    (hMbar : Mbar < M - 1) (S : Fin N → ℂ) (hS : ∀ k : Fin N, S k ≠ 0) (d : Fin M → ℂ)
    (w : ℤ → ℂ) (m : ZMod N) :
    let s := ofdmSample N M S
    let u_inc := receivedSample M d (insufficientCpGridSample N M Mbar S) w
    let U_inc := normDft N (truncateReceive N M u_inc)
    let S' := normDft N (shiftedOfdmBlock N M s)
    let W := normDft N (truncateReceive N M w)
    rangeCompressedRcs N U_inc S' m =
      (if h : m.val < M then (Real.sqrt (N : ℝ) : ℂ) * d ⟨m.val, h⟩ else 0) -
        irciTerm N M Mbar S d s m + rangeCompressedRcs N W S' m := by
  dsimp only
  set s := ofdmSample N M S
  set U_inc := normDft N
    (truncateReceive N M (receivedSample M d (insufficientCpGridSample N M Mbar S) w))
  set S' := normDft N (shiftedOfdmBlock N M s)
  set W := normDft N (truncateReceive N M w)
  set Ubar := normDft N (cpLossVec N M Mbar d s)
  have hS'_ne : ∀ k : ZMod N, S' k ≠ 0 := by
    intro k
    dsimp only [S', s]
    rw [normDft_shiftedOfdmBlock S k]
    exact mul_ne_zero (hS ⟨k.val, ZMod.val_lt k⟩) (Complex.exp_ne_zero _)
  have hfreq :
      freqChannelEstimate N U_inc S' =
        ZMod.dft (zeroPaddedRcs N M d) - (fun k => Ubar k / S' k) +
          freqChannelEstimate N W S' := by
    ext k
    simp only [freqChannelEstimate_apply, Pi.add_apply, Pi.sub_apply]
    have hdk := insufficientCp_freq_decomp hM hMN hMbar S d w k
    change U_inc k = ZMod.dft (zeroPaddedRcs N M d) k * S' k - Ubar k + W k at hdk
    rw [hdk]
    field_simp [hS'_ne k]
  rw [rangeCompressedRcs_def, hfreq, normIdft_add, normIdft_sub]
  simp only [Pi.add_apply, Pi.sub_apply, rangeCompressedRcs_def]
  have htarget :
      normIdft N (ZMod.dft (zeroPaddedRcs N M d)) m =
        if h : m.val < M then (Real.sqrt (N : ℝ) : ℂ) * d ⟨m.val, h⟩ else 0 := by
    simp only [normIdft_apply, LinearEquiv.symm_apply_apply, zeroPaddedRcs_apply]
    split_ifs with h <;> ring
  have hirci : normIdft N (fun k => Ubar k / S' k) m = irciTerm N M Mbar S d s m := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hsqrt : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr hNpos
    simp only [normIdft_apply, ZMod.invDFT_apply, smul_eq_mul, irciTerm_apply]
    have hcomm :
        (Real.sqrt (N : ℝ) : ℂ) * (((N : ℂ)⁻¹) *
            ∑ k : ZMod N, ZMod.stdAddChar (k * m) * (Ubar k / S' k)) =
          ((N : ℂ)⁻¹) *
            ∑ k : ZMod N,
              (Real.sqrt (N : ℝ) : ℂ) * (ZMod.stdAddChar (k * m) * (Ubar k / S' k)) := by
      have hsum :
          (Real.sqrt (N : ℝ) : ℂ) * ∑ k : ZMod N, ZMod.stdAddChar (k * m) * (Ubar k / S' k) =
            ∑ k : ZMod N,
              (Real.sqrt (N : ℝ) : ℂ) * (ZMod.stdAddChar (k * m) * (Ubar k / S' k)) :=
        Finset.mul_sum _ _ _
      rw [← mul_assoc, mul_comm (Real.sqrt (N : ℝ) : ℂ) ((N : ℂ)⁻¹), mul_assoc]
      exact congrArg (((N : ℂ)⁻¹) * ·) hsum
    have hsum_k :
        (∑ k : ZMod N, (Real.sqrt (N : ℝ) : ℂ) * (ZMod.stdAddChar (k * m) * (Ubar k / S' k))) =
          ∑ k : ZMod N, (S ⟨k.val, ZMod.val_lt k⟩)⁻¹ *
            ∑ r : ZMod N,
              if r.val < M - 1 - Mbar then
                (∑ mt : Fin M,
                  if Mbar + 1 + r.val ≤ mt.1 then
                    d mt * s ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (mt : ℤ))
                  else
                    0) *
                  Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
                    ((r.val + M - 1 : ℕ) - (m.val : ℂ)) / (N : ℂ))
              else
                0 := by
      refine Finset.sum_congr (M := ℂ) rfl fun k _ => ?_
      dsimp only [Ubar, S']
      rw [normDft_apply, ZMod.dft_apply, normDft_shiftedOfdmBlock S k]
      simp only [smul_eq_mul]
      have hcancel :
          ZMod.stdAddChar (k * m) *
              (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
                  ∑ r : ZMod N, ZMod.stdAddChar (-(r * k)) * cpLossVec N M Mbar d s r) /
                (S ⟨k.val, ZMod.val_lt k⟩ *
                  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
                    ((M - 1 : ℕ) : ℂ) / (N : ℂ))) =
            ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (S ⟨k.val, ZMod.val_lt k⟩)⁻¹ *
              ∑ r : ZMod N,
                cpLossVec N M Mbar d s r *
                  Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
                    ((r.val + M - 1 : ℕ) - (m.val : ℂ)) / (N : ℂ)) := by
        rw [div_eq_mul_inv, mul_inv, ← Complex.exp_neg]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hchar_comb :
            ZMod.stdAddChar (k * m) * ZMod.stdAddChar (-(r * k)) *
                Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) *
                  ((M - 1 : ℕ) : ℂ) / (N : ℂ))) =
              Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
                ((r.val + M - 1 : ℕ) - (m.val : ℂ)) / (N : ℂ)) := by
          have hshift_char :
              Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) *
                  ((M - 1 : ℕ) : ℂ) / (N : ℂ))) =
                ZMod.stdAddChar ((-((k.val : ℤ) * ((M - 1 : ℕ) : ℤ)) : ℤ) : ZMod N) := by
            rw [ZMod.stdAddChar_coe]
            congr 1
            push_cast
            ring
          rw [hshift_char, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
          have hrm : (r.val + M - 1 : ℕ) = r.val + (M - 1) := by omega
          have harg :
              k * m + -(r * k) + ((-((k.val : ℤ) * ((M - 1 : ℕ) : ℤ)) : ℤ) : ZMod N) =
                ((-((k.val : ℤ) * (((r.val + M - 1 : ℕ) : ℤ) - (m.val : ℤ))) : ℤ) : ZMod N) := by
            rw [hrm]
            push_cast
            simp only [ZMod.natCast_zmod_val]
            ring
          rw [harg, ZMod.stdAddChar_coe]
          congr 1
          push_cast
          ring
        calc
          ZMod.stdAddChar (k * m) *
              (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
                (ZMod.stdAddChar (-(r * k)) * cpLossVec N M Mbar d s r)) *
              ((S ⟨k.val, ZMod.val_lt k⟩)⁻¹ *
                Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) *
                  ((M - 1 : ℕ) : ℂ) / (N : ℂ)))) =
            ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (S ⟨k.val, ZMod.val_lt k⟩)⁻¹ * cpLossVec N M Mbar d s r *
              (ZMod.stdAddChar (k * m) * ZMod.stdAddChar (-(r * k)) *
                Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) *
                  ((M - 1 : ℕ) : ℂ) / (N : ℂ)))) := by ring
          _ = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (S ⟨k.val, ZMod.val_lt k⟩)⁻¹ *
                (cpLossVec N M Mbar d s r *
                  Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
                    ((r.val + M - 1 : ℕ) - (m.val : ℂ)) / (N : ℂ))) := by
              rw [hchar_comb]
              ring
      have h1 :
          (Real.sqrt (N : ℝ) : ℂ) *
              (ZMod.stdAddChar (k * m) *
                (((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
                    ∑ r : ZMod N, ZMod.stdAddChar (-(r * k)) * cpLossVec N M Mbar d s r) /
                  (S ⟨k.val, ZMod.val_lt k⟩ *
                    Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
                      ((M - 1 : ℕ) : ℂ) / (N : ℂ)))) =
            (Real.sqrt (N : ℝ) : ℂ) *
              (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (S ⟨k.val, ZMod.val_lt k⟩)⁻¹ *
                ∑ r : ZMod N,
                  cpLossVec N M Mbar d s r *
                    Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
                      ((r.val + M - 1 : ℕ) - (m.val : ℂ)) / (N : ℂ))) :=
        congrArg ((Real.sqrt (N : ℝ) : ℂ) * ·) hcancel
      rw [← mul_div_assoc, h1, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r.val < M - 1 - Mbar
      · rw [ite_eq_left_iff.mpr (fun h => absurd hr h), cpLossVec_apply]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hr),
          cpLossVec_eq_zero_of_ge d s (by omega), zero_mul]
    exact hcomm.trans (congrArg (((N : ℂ)⁻¹) * ·) hsum_k)
  rw [htarget, hirci]

/-! ### Concrete Counterexample to the Unshifted Printed Exponent -/

/-- Unshifted IRCI expression printed in `arXiv:1306.3604v2`, omitting the `M - 1` shift in the
complex exponential and writing `Mbar - M + 2 + r` in the inner lower bound. -/
@[expose] noncomputable def printedIrciTerm (N M Mbar : ℕ) [NeZero N] (S : Fin N → ℂ)
    (d : Fin M → ℂ) (s : ℤ → ℂ) (m : ZMod N) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ k : ZMod N, (S ⟨k.val, ZMod.val_lt k⟩)⁻¹ *
    (∑ r : ZMod N,
      if r.val < M - 1 - Mbar then
        (∑ mt : Fin M,
          if (Mbar : ℤ) - (M : ℤ) + 2 + (r.val : ℤ) ≤ (mt.1 : ℤ) then
            d mt * s ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (mt : ℤ))
          else
            0) *
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
            ((r.val : ℂ) - (m.val : ℂ)) / (N : ℂ))
      else
        0)

lemma printedIrciTerm_def (N M Mbar : ℕ) [NeZero N] (S : Fin N → ℂ) (d : Fin M → ℂ)
    (s : ℤ → ℂ) (m : ZMod N) :
    printedIrciTerm N M Mbar S d s m =
      ((N : ℂ)⁻¹) * ∑ k : ZMod N, (S ⟨k.val, ZMod.val_lt k⟩)⁻¹ *
        (∑ r : ZMod N,
          if r.val < M - 1 - Mbar then
            (∑ mt : Fin M,
              if (Mbar : ℤ) - (M : ℤ) + 2 + (r.val : ℤ) ≤ (mt.1 : ℤ) then
                d mt * s ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (mt : ℤ))
              else
                0) *
              Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
                ((r.val : ℂ) - (m.val : ℂ)) / (N : ℂ))
          else
            0) :=
  rfl

@[simp]
lemma printedIrciTerm_apply (N M Mbar : ℕ) [NeZero N] (S : Fin N → ℂ) (d : Fin M → ℂ)
    (s : ℤ → ℂ) (m : ZMod N) :
    printedIrciTerm N M Mbar S d s m =
      ((N : ℂ)⁻¹) * ∑ k : ZMod N, (S ⟨k.val, ZMod.val_lt k⟩)⁻¹ *
        (∑ r : ZMod N,
          if r.val < M - 1 - Mbar then
            (∑ mt : Fin M,
              if (Mbar : ℤ) - (M : ℤ) + 2 + (r.val : ℤ) ≤ (mt.1 : ℤ) then
                d mt * s ((r.val : ℤ) + ((M - 1 : ℕ) : ℤ) - (mt : ℤ))
              else
                0) *
              Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
                ((r.val : ℂ) - (m.val : ℂ)) / (N : ℂ))
          else
            0) :=
  rfl

private lemma sum_zmod_two (f : ZMod 2 → ℂ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  exact Fin.sum_univ_two (fun x : Fin 2 => f x)

/-- Concrete discrepancy at `N = 2, M = 2, Mbar = 0`, `S = ![1, 1]`, `d = ![0, 1]`, `m = 0`:
the true IRCI term `irciTerm 2 2 0 S d s 0` equals `0`, whereas the unshifted printed formula
`printedIrciTerm 2 2 0 S d s 0` evaluates to `√2 ≠ 0`. -/
theorem printed_eq27_counterexample_N2_M2 :
    let S : Fin 2 → ℂ := ![1, 1]
    let d : Fin 2 → ℂ := ![0, 1]
    let s := ofdmSample 2 2 S
    irciTerm 2 2 0 S d s 0 = 0 ∧
      printedIrciTerm 2 2 0 S d s 0 = (Real.sqrt 2 : ℂ) ∧
      printedIrciTerm 2 2 0 S d s 0 ≠ 0 := by
  dsimp only
  set S : Fin 2 → ℂ := ![1, 1]
  set d : Fin 2 → ℂ := ![0, 1]
  set s := ofdmSample 2 2 S
  have hs0 : s 0 = (Real.sqrt 2 : ℂ) := by
    simp only [s, ofdmSample_def, ofdmSampleWithCp_def, Fin.sum_univ_two, S, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
    field_simp [hne]
    exact hsq.symm
  have htrue : irciTerm 2 2 0 S d s 0 = 0 := by
    simp only [irciTerm_apply, Fin.sum_univ_two, sum_zmod_two, S, d, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ZMod.val_zero,
      show ((1 : ZMod 2)).val = 1 from rfl]
    norm_num [hs0]
    have harg : -(2 * (Real.pi : ℂ) * Complex.I) / 2 = -((Real.pi : ℂ) * Complex.I) := by ring
    have hexp : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [harg, hexp]
    ring
  have hprinted : printedIrciTerm 2 2 0 S d s 0 = (Real.sqrt 2 : ℂ) := by
    simp only [printedIrciTerm_apply, Fin.sum_univ_two, sum_zmod_two, S, d,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ZMod.val_zero,
      show ((1 : ZMod 2)).val = 1 from rfl]
    norm_num [hs0]
    ring
  have hne : printedIrciTerm 2 2 0 S d s 0 ≠ 0 := by
    rw [hprinted]
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  exact ⟨htrue, hprinted, hne⟩

/-- Concrete discrepancy for printed Eq. (28) (`paper_final.tex:758`) at `N = 2, M = 2, Mbar = 0`,
`S = ![1, 1]`, `d = ![0, 1]`, `w = 0`, `k = 1`: replacing the cyclically shifted spectrum
`S'_1 = -1` with unprimed `S_1 = 1` violates the frequency-domain identity by `2 ≠ 0`. -/
theorem printed_eq28_counterexample_N2_M2 :
    let S : Fin 2 → ℂ := ![1, 1]
    let d : Fin 2 → ℂ := ![0, 1]
    let s := ofdmSample 2 2 S
    let u_inc := receivedSample 2 d (insufficientCpGridSample 2 2 0 S) 0
    let U := normDft 2 (truncateReceive 2 2 u_inc)
    let Ubar := normDft 2 (cpLossVec 2 2 0 d s)
    let S' := normDft 2 (shiftedOfdmBlock 2 2 s)
    let D := ZMod.dft (zeroPaddedRcs 2 2 d)
    U 1 = D 1 * S' 1 - Ubar 1 ∧
      U 1 ≠ D 1 * S 1 - Ubar 1 := by
  dsimp only
  set S : Fin 2 → ℂ := ![1, 1]
  set d : Fin 2 → ℂ := ![0, 1]
  set s := ofdmSample 2 2 S
  set u_inc := receivedSample 2 d (insufficientCpGridSample 2 2 0 S) 0
  set U := normDft 2 (truncateReceive 2 2 u_inc)
  set Ubar := normDft 2 (cpLossVec 2 2 0 d s)
  set S' := normDft 2 (shiftedOfdmBlock 2 2 s)
  set D := ZMod.dft (zeroPaddedRcs 2 2 d)
  have hfreq := insufficientCp_freq_decomp (N := 2) (M := 2) (Mbar := 0)
    (by decide) (by decide) (by decide) S d 0 1
  have hW0 : normDft 2 (truncateReceive 2 2 (0 : ℤ → ℂ)) 1 = 0 := by
    simp [normDft_apply, ZMod.dft_apply, truncateReceive_apply]
  have hU : U 1 = D 1 * S' 1 - Ubar 1 := by
    change normDft 2 (truncateReceive 2 2 u_inc) 1 = _
    rw [hfreq, hW0, add_zero]
  have hD1 : D 1 = -1 := by
    have hchar : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
      rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.stdAddChar_coe]
      have hexp : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ)) =
          Real.pi * Complex.I := by push_cast; ring
      rw [hexp, Complex.exp_pi_mul_I]
    simp [D, ZMod.dft_apply, sum_zmod_two, zeroPaddedRcs_apply, d,
      show ((1 : ZMod 2)).val = 1 from rfl, hchar]
  have hS'1 : S' 1 = -1 := by
    dsimp only [S', s]
    rw [normDft_shiftedOfdmBlock S 1]
    have hexp : (2 * Real.pi * Complex.I * (((1 : ZMod 2).val : ℂ)) *
        ((2 - 1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = Real.pi * Complex.I := by
      rw [show ((1 : ZMod 2)).val = 1 from rfl]; push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]
    simp [S, show ((1 : ZMod 2)).val = 1 from rfl]
  refine ⟨hU, ?_⟩
  intro hbad
  rw [hU, hD1, hS'1] at hbad
  have hS1 : S 1 = 1 := by simp [S]
  rw [hS1] at hbad
  norm_num at hbad

end Papers.arxiv_1306_3604
