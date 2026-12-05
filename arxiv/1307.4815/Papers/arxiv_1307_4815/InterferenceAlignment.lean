module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongpeng Wu, Chengshan Xiao, Xiqi Gao, John
   D. Matyjas, Zhi Ding, "Linear Precoder Design for MIMO Interference Channels with
   Finite-Alphabet Signaling", arXiv:1307.4815 (v1), https://arxiv.org/abs/1307.4815, DOI:
   https://doi.org/10.1109/TCOMM.2013.072213.130132. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.InterferenceAlignment
public import Papers.arxiv_1307_4815.HighSNR

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# High-SNR Interference Alignment Rate Loss and Zero-Forcing Equalization

This module formalizes Corollary 2 and Appendix E of Yongpeng Wu, Chengshan Xiao, Xiqi Gao,
John D. Matyjas, and Zhi Ding, *Linear Precoder Design for MIMO Interference Channels with
Finite-Alphabet Signaling*, `arXiv:1307.4815v1`, reusing
`PaperLib.InformationTheory.ChannelCapacity.InterferenceAlignment`.

All rate-loss bounds (`iaAvgSumRate_le`, `tendsto_iaAvgSumRate`, `iSup_iaAvgSumRate_eq`,
`iaLoss_eq`, `iaLoss_eq_half_of_eq`), ZF-IA saturation (`tendsto_finiteSumRate_zfAligned`), the
$K = 3$ SISO witness (`exists_zfAligned_threeUserSISO`), and the $K = 3, N_T = 2, N_R = 1$
impossibility theorem (`not_exists_zfAligned_threeUserTwoByOne`) are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), while `corollary_high_snr_ia_ae` connects
them to `InformationTheory.gouJafar_simo_interference_alignment`.

## Main declarations

- `iaStreamCard`, `iaSumRate`, `iaAvgSumRate`, `iaAvgSumRateLimit`, `iaAvgSumRate_le`,
  `tendsto_iaAvgSumRate`, `iSup_iaAvgSumRate_eq`, `iaLoss_eq`, `iaLoss_eq_half_of_eq`:
  **Corollary 2** rate-loss formulas.
- `timeVaryingExtendedChannel`, `zfAlignedEffectiveChannel`, `zfAlignedStreamConstellation`,
  `tendsto_finiteSumRate_zfAligned`, `sum_zfAligned_eq_iaSumRate`: high-SNR saturation of any
  `InformationTheory.IsZeroForcingAligned` scheme over block-diagonal time-varying channels.
- `corollary_high_snr_ia_ae`: **Corollary 2** almost-everywhere Gou–Jafar bridge.
- `exists_zfAligned_threeUserSISO`: unconditional $K = 3, N_T = N_R = 1$ ZF-IA witness and
  50% loss.
- `not_exists_zfAligned_threeUserTwoByOne`: necessity of $N_T \le N_R$ for
  $K = 3, N_T = 2, N_R = 1$.

## Source correspondence

In `LPIC_double_column_final_arxiv.tex` (`arXiv:1307.4815v1`):
- Section III-A and Appendix E
  (`\label{sec:proof_high_snr}`, `\label{eq:len_sym}`–`\label{eq:high_snr_avg_rate}`).
-/

public section

namespace Papers.arxiv_1307_4815

open Filter MeasureTheory ProbabilityTheory Real Matrix InformationTheory
open scoped ENNReal NNReal BigOperators Matrix ComplexOrder Topology

/-! ### 1. Corollary 2 Rate-Loss Formulas and Asymptotics -/

section Corollary2Rates

/-- Scalar constellation cardinality $q_s = Q_i$ for virtual SIMO user $s \in \mathrm{Fin}(K N_T)$
belonging to transmitter $i$. -/
def iaStreamCard {K NT : ℕ} (fc : FiniteConstellation K (fun _ ↦ NT)) (s : Fin (K * NT)) : ℕ :=
  if _ : 0 < NT then fc.Q ⟨s.1 / NT, Nat.div_lt_of_lt_mul (mul_comm K NT ▸ s.2)⟩ else 1

/-- Definitional unfolding of `iaStreamCard`. -/
theorem iaStreamCard_def {K NT : ℕ} (fc : FiniteConstellation K (fun _ ↦ NT))
    (s : Fin (K * NT)) :
    iaStreamCard fc s =
      if _ : 0 < NT then fc.Q ⟨s.1 / NT, Nat.div_lt_of_lt_mul (mul_comm K NT ▸ s.2)⟩ else 1 := by
  rfl

/-- Every virtual SIMO sub-stream constellation cardinality `iaStreamCard fc s` is positive. -/
theorem iaStreamCard_pos {K NT : ℕ} (fc : FiniteConstellation K (fun _ ↦ NT))
    (s : Fin (K * NT)) : 0 < iaStreamCard fc s := by
  rw [iaStreamCard_def]; split_ifs <;> [exact fc.hQ_pos _; exact one_pos]

private theorem iaStreamCard_finProdFinEquiv {K NT : ℕ} (hNT : 0 < NT)
    (fc : FiniteConstellation K (fun _ ↦ NT)) (j : Fin K) (a : Fin NT) :
    iaStreamCard fc (finProdFinEquiv (j, a)) = fc.Q j := by
  rw [iaStreamCard_def, dite_eq_left_iff.mpr fun h ↦ absurd hNT h]
  have hind : (⟨(finProdFinEquiv (j, a)).1 / NT,
      Nat.div_lt_of_lt_mul (mul_comm K NT ▸ (finProdFinEquiv (j, a)).2)⟩ : Fin K) = j :=
    Fin.ext (by simp [finProdFinEquiv, Nat.add_mul_div_left _ _ hNT, Nat.div_eq_of_lt a.2])
  rw [hind]

/-- High-SNR interference-alignment sum-rate $\widetilde{R}_{\mathrm{sum,IA}}^\infty(n)$ over
`iaExtensionLen K NT NR n` channel uses. -/
noncomputable def iaSumRate {K NT : ℕ} (fc : FiniteConstellation K (fun _ ↦ NT))
    (NR n : ℕ) : ℝ :=
  ∑ s : Fin (K * NT), (iaSIMOStreamLen K NT NR n s : ℝ) * Real.logb 2 (iaStreamCard fc s)

/-- Definitional unfolding of `iaSumRate`. -/
theorem iaSumRate_def {K NT : ℕ} (fc : FiniteConstellation K (fun _ ↦ NT)) (NR n : ℕ) :
    iaSumRate fc NR n =
      ∑ s : Fin (K * NT),
        (iaSIMOStreamLen K NT NR n s : ℝ) * Real.logb 2 (iaStreamCard fc s) := by rfl

/-- Normalized IA average sum-rate per channel use
$\frac{1}{\nu_n} \widetilde{R}_{\mathrm{sum,IA}}^\infty(n)$. -/
noncomputable def iaAvgSumRate {K NT : ℕ} (fc : FiniteConstellation K (fun _ ↦ NT))
    (NR n : ℕ) : ℝ :=
  iaSumRate fc NR n / (iaExtensionLen K NT NR n : ℝ)

/-- Definitional unfolding of `iaAvgSumRate`. -/
theorem iaAvgSumRate_def {K NT : ℕ} (fc : FiniteConstellation K (fun _ ↦ NT)) (NR n : ℕ) :
    iaAvgSumRate fc NR n = iaSumRate fc NR n / (iaExtensionLen K NT NR n : ℝ) := by rfl

/-- Asymptotic IA average sum-rate $\overline{R}_{\mathrm{sum,IA}}^\infty =
\frac{\eta}{\eta+1} \sum_{j=1}^K \log_2 M_j$. -/
noncomputable def iaAvgSumRateLimit {K NT : ℕ} (fc : FiniteConstellation K (fun _ ↦ NT))
    (NR : ℕ) : ℝ :=
  ((iaEta NT NR : ℝ) / ((iaEta NT NR : ℝ) + 1)) * ∑ j : Fin K, Real.logb 2 (fc.M j)

/-- Definitional unfolding of `iaAvgSumRateLimit`. -/
theorem iaAvgSumRateLimit_def {K NT : ℕ} (fc : FiniteConstellation K (fun _ ↦ NT)) (NR : ℕ) :
    iaAvgSumRateLimit fc NR =
      ((iaEta NT NR : ℝ) / ((iaEta NT NR : ℝ) + 1)) * ∑ j : Fin K, Real.logb 2 (fc.M j) := by
  rfl

private theorem sum_logb_iaStreamCard_eq_sum_logb_M {K NT : ℕ} (hNT : 0 < NT)
    (fc : FiniteConstellation K (fun _ ↦ NT)) :
    (∑ s : Fin (K * NT), Real.logb 2 (iaStreamCard fc s)) =
      ∑ j : Fin K, Real.logb 2 (fc.M j) := by
  have heq : (∑ s : Fin (K * NT), Real.logb 2 (iaStreamCard fc s)) =
      ∑ p : Fin K × Fin NT, Real.logb 2 (iaStreamCard fc (finProdFinEquiv p)) :=
    (Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl).symm
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [iaStreamCard_finProdFinEquiv hNT fc j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [fc.M_def j, Nat.cast_pow, Real.logb_pow]

/-- Uniform upper bound $\frac{1}{\nu_n}\widetilde{R}_{\mathrm{sum,IA}}^\infty(n) \le
\frac{\eta}{\eta+1} \sum_{j=1}^K \log_2 M_j$ for all $n \in \mathbb{N}$. -/
theorem iaAvgSumRate_le {K NT : ℕ} (hNT : 0 < NT)
    (fc : FiniteConstellation K (fun _ ↦ NT)) (NR n : ℕ) :
    iaAvgSumRate fc NR n ≤ iaAvgSumRateLimit fc NR := by
  have hlen_pos : (0 : ℝ) < iaExtensionLen K NT NR n :=
    Nat.cast_pos.mpr (iaExtensionLen_pos K NT NR n)
  have hlog_nonneg : ∀ s : Fin (K * NT), 0 ≤ Real.logb 2 (iaStreamCard fc s) := fun s ↦
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt (iaStreamCard_pos fc s))
  have hstream_le : ∀ s : Fin (K * NT), (iaSIMOStreamLen K NT NR n s : ℝ) ≤
      (iaEta NT NR : ℝ) * ((n : ℝ) + 1) ^ iaRho K NT NR := fun s ↦ by
    rw [iaSIMOStreamLen_def]
    split_ifs <;> push_cast
    · rfl
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _) (Nat.cast_nonneg _)
  rw [iaAvgSumRate_def, iaAvgSumRateLimit_def, iaSumRate_def,
    ← sum_logb_iaStreamCard_eq_sum_logb_M hNT fc, div_le_iff₀ hlen_pos]
  calc ∑ s : Fin (K * NT), (iaSIMOStreamLen K NT NR n s : ℝ) * Real.logb 2 (iaStreamCard fc s)
      ≤ ∑ s : Fin (K * NT),
          ((iaEta NT NR : ℝ) * ((n : ℝ) + 1) ^ iaRho K NT NR) *
            Real.logb 2 (iaStreamCard fc s) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hstream_le s) (hlog_nonneg s)
    _ = ((iaEta NT NR : ℝ) / ((iaEta NT NR : ℝ) + 1) *
          ∑ s : Fin (K * NT), Real.logb 2 (iaStreamCard fc s)) *
          (iaExtensionLen K NT NR n : ℝ) := by
        rw [← Finset.mul_sum, iaExtensionLen_def]
        push_cast
        have hden_ne : (iaEta NT NR : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hden_ne]

/-- Convergence $\lim_{n \to \infty} \frac{1}{\nu_n}\widetilde{R}_{\mathrm{sum,IA}}^\infty(n) =
\frac{\eta}{\eta+1} \sum_{j=1}^K \log_2 M_j$. -/
theorem tendsto_iaAvgSumRate {K NT : ℕ} (hNT : 0 < NT)
    (fc : FiniteConstellation K (fun _ ↦ NT)) (NR : ℕ) :
    Tendsto (fun n : ℕ ↦ iaAvgSumRate fc NR n) atTop (𝓝 (iaAvgSumRateLimit fc NR)) := by
  let S₁ : ℝ := ∑ s ∈ Finset.univ.filter (fun s : Fin (K * NT) ↦ s.1 < iaEta NT NR + 1),
    Real.logb 2 (iaStreamCard fc s)
  let S₂ : ℝ := ∑ s ∈ Finset.univ.filter (fun s : Fin (K * NT) ↦ ¬ s.1 < iaEta NT NR + 1),
    Real.logb 2 (iaStreamCard fc s)
  have hS : S₁ + S₂ = ∑ j : Fin K, Real.logb 2 (fc.M j) := by
    rw [← sum_logb_iaStreamCard_eq_sum_logb_M hNT fc]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Fin (K * NT) ↦ s.1 < iaEta NT NR + 1) _
  have hsplit : ∀ n : ℕ, iaAvgSumRate fc NR n =
      ((iaEta NT NR : ℝ) / ((iaEta NT NR : ℝ) + 1)) * S₁ +
        ((iaEta NT NR : ℝ) / ((iaEta NT NR : ℝ) + 1)) *
          (((n : ℝ) / ((n : ℝ) + 1)) ^ iaRho K NT NR * S₂) := fun n ↦ by
    rw [iaAvgSumRate_def, iaSumRate_def, iaExtensionLen_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun s : Fin (K * NT) ↦ s.1 < iaEta NT NR + 1)]
    have hsum1 : (∑ s ∈ Finset.univ.filter (fun s : Fin (K * NT) ↦ s.1 < iaEta NT NR + 1),
        (iaSIMOStreamLen K NT NR n s : ℝ) * Real.logb 2 (iaStreamCard fc s)) =
        (iaEta NT NR : ℝ) * ((n : ℝ) + 1) ^ iaRho K NT NR * S₁ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [iaSIMOStreamLen_def, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hs).2 h]
      push_cast; ring
    have hsum2 : (∑ s ∈ Finset.univ.filter (fun s : Fin (K * NT) ↦ ¬ s.1 < iaEta NT NR + 1),
        (iaSIMOStreamLen K NT NR n s : ℝ) * Real.logb 2 (iaStreamCard fc s)) =
        (iaEta NT NR : ℝ) * (n : ℝ) ^ iaRho K NT NR * S₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [iaSIMOStreamLen_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hs).2]
      push_cast; ring
    rw [hsum1, hsum2, div_pow]
    push_cast
    have hden1 : (iaEta NT NR : ℝ) + 1 ≠ 0 := by positivity
    have hden2 : ((n : ℝ) + 1) ^ iaRho K NT NR ≠ 0 := by positivity
    field_simp [hden1, hden2]
  have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ iaRho K NT NR) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).pow (iaRho K NT NR)
  let c : ℝ := (iaEta NT NR : ℝ) / ((iaEta NT NR : ℝ) + 1)
  have hlim : Tendsto (fun n : ℕ ↦ c * S₁ + c * (((n : ℝ) / ((n : ℝ) + 1)) ^ iaRho K NT NR * S₂))
      atTop (𝓝 (c * (S₁ + S₂))) := by
    have ht : Tendsto (fun n : ℕ ↦ c * S₁ + c * (((n : ℝ) / ((n : ℝ) + 1)) ^ iaRho K NT NR * S₂))
        atTop (𝓝 (c * S₁ + c * (1 * S₂))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (hpow.mul_const S₂))
    simpa [mul_add, mul_one] using ht
  rw [hS, ← iaAvgSumRateLimit_def] at hlim
  exact hlim.congr fun n ↦ (hsplit n).symm

/-- **Corollary 2**:
$\sup_n \frac{1}{\nu_n}\widetilde{R}_{\mathrm{sum,IA}}^\infty(n) =
\frac{\eta}{\eta+1} \sum_{j=1}^K \log_2 M_j$. -/
theorem iSup_iaAvgSumRate_eq {K NT : ℕ} (hNT : 0 < NT)
    (fc : FiniteConstellation K (fun _ ↦ NT)) (NR : ℕ) :
    (⨆ n : ℕ, iaAvgSumRate fc NR n) = iaAvgSumRateLimit fc NR := by
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ iaAvgSumRate fc NR n) :=
    ⟨iaAvgSumRateLimit fc NR, by rintro _ ⟨n, rfl⟩; exact iaAvgSumRate_le hNT fc NR n⟩
  refine le_antisymm (ciSup_le fun n ↦ iaAvgSumRate_le hNT fc NR n) ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (tendsto_iaAvgSumRate hNT fc NR).eventually
    (lt_mem_nhds (sub_lt_self (iaAvgSumRateLimit fc NR) hε)) |>.exists
  linarith [le_ciSup hbdd N]

/-- Sum-rate loss $\sum_{j=1}^K \log_2 M_j - \overline{R}_{\mathrm{sum,IA}}^\infty =
\frac{1}{\eta+1} \sum_{j=1}^K \log_2 M_j$. -/
theorem iaLoss_eq {K NT : ℕ} (hNT : 0 < NT)
    (fc : FiniteConstellation K (fun _ ↦ NT)) (NR : ℕ) :
    (∑ j : Fin K, Real.logb 2 (fc.M j)) - (⨆ n : ℕ, iaAvgSumRate fc NR n) =
      ((iaEta NT NR : ℝ) + 1)⁻¹ * ∑ j : Fin K, Real.logb 2 (fc.M j) := by
  rw [iSup_iaAvgSumRate_eq hNT, iaAvgSumRateLimit_def]
  have hden : (iaEta NT NR : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- 50% sum-rate loss specialization of `iaLoss_eq` when $N_T = N_R > 0$. -/
theorem iaLoss_eq_half_of_eq {K NT : ℕ} (hNT : 0 < NT)
    (fc : FiniteConstellation K (fun _ ↦ NT)) :
    (∑ j : Fin K, Real.logb 2 (fc.M j)) - (⨆ n : ℕ, iaAvgSumRate fc NT n) =
      (1 / 2 : ℝ) * ∑ j : Fin K, Real.logb 2 (fc.M j) := by
  rw [iaLoss_eq hNT fc NT, iaEta_self hNT]; norm_num

end Corollary2Rates

/-! ### 2. Symbol-Extended Channels and ZF-IA High-SNR Saturation -/

section ZFAlignedChannel

/-- Time/frequency-varying block-diagonal $\nu$-symbol channel extension constructed from a
sequence `hSeq : Fin ν → MIMOICChannel K Nt Nr` via `InformationTheory.timeVaryingBlockMatrix`. -/
def timeVaryingExtendedChannel {K ν : ℕ} {Nt Nr : Fin K → ℕ}
    (hSeq : Fin ν → MIMOICChannel K Nt Nr) :
    MIMOICChannel K (fun j ↦ ν * Nt j) (fun j ↦ ν * Nr j) where
  H j i := timeVaryingBlockMatrix fun t ↦ (hSeq t).H j i

/-- Entry block evaluation of `timeVaryingExtendedChannel`. -/
@[simp]
theorem timeVaryingExtendedChannel_H {K ν : ℕ} {Nt Nr : Fin K → ℕ}
    (hSeq : Fin ν → MIMOICChannel K Nt Nr) (j i : Fin K) :
    (timeVaryingExtendedChannel hSeq).H j i =
      timeVaryingBlockMatrix fun t ↦ (hSeq t).H j i := by
  rfl

/-- Effective equalized $K$-user MIMO interference channel on the aligned stream spaces
`Fin (l j)` formed by $\mathbf{U}_j^H \widetilde{\mathbf{H}}_{ji} \mathbf{V}_i$. -/
def zfAlignedEffectiveChannel {K ν : ℕ} {Nt Nr : Fin K → ℕ}
    (Hext : MIMOICChannel K (fun j ↦ ν * Nt j) (fun j ↦ ν * Nr j))
    (l : Fin K → ℕ)
    (V : ∀ j : Fin K, Matrix (Fin (ν * Nt j)) (Fin (l j)) ℂ)
    (U : ∀ j : Fin K, Matrix (Fin (ν * Nr j)) (Fin (l j)) ℂ) :
    MIMOICChannel K l l where
  H j i := (U j)ᴴ * Hext.H j i * V i

/-- Channel matrix formula for `zfAlignedEffectiveChannel`. -/
@[simp]
theorem zfAlignedEffectiveChannel_H {K ν : ℕ} {Nt Nr : Fin K → ℕ}
    (Hext : MIMOICChannel K (fun j ↦ ν * Nt j) (fun j ↦ ν * Nr j))
    (l : Fin K → ℕ)
    (V : ∀ j : Fin K, Matrix (Fin (ν * Nt j)) (Fin (l j)) ℂ)
    (U : ∀ j : Fin K, Matrix (Fin (ν * Nr j)) (Fin (l j)) ℂ) (j i : Fin K) :
    (zfAlignedEffectiveChannel Hext l V U).H j i = (U j)ᴴ * Hext.H j i * V i := by
  rfl

/-- Product constellation over the `l j` aligned streams using scalar alphabets `fc.sym j`. -/
def zfAlignedStreamConstellation {K : ℕ} {Nt : Fin K → ℕ}
    (fc : FiniteConstellation K Nt) (l : Fin K → ℕ) : FiniteConstellation K l where
  Q := fc.Q
  hQ_pos := fc.hQ_pos
  sym := fc.sym

/-- Scalar alphabet sizes of `zfAlignedStreamConstellation fc l` match `fc.Q`. -/
@[simp]
theorem zfAlignedStreamConstellation_Q {K : ℕ} {Nt : Fin K → ℕ}
    (fc : FiniteConstellation K Nt) (l : Fin K → ℕ) (j : Fin K) :
    (zfAlignedStreamConstellation fc l).Q j = fc.Q j := by
  rfl

private theorem finiteUserRate_zfAligned_eq {K ν : ℕ} {Nt Nr : Fin K → ℕ}
    (Hext : MIMOICChannel K (fun j ↦ ν * Nt j) (fun j ↦ ν * Nr j))
    (l : Fin K → ℕ)
    (V : ∀ j : Fin K, Matrix (Fin (ν * Nt j)) (Fin (l j)) ℂ)
    (U : ∀ j : Fin K, Matrix (Fin (ν * Nr j)) (Fin (l j)) ℂ)
    (halign : IsZeroForcingAligned Hext.H V U) (fc : FiniteConstellation K Nt)
    (σSq : ℝ) (j : Fin K) :
    finiteUserRate (zfAlignedEffectiveChannel Hext l V U)
        (zfAlignedStreamConstellation fc l) (fun _ ↦ 1) σSq j =
      Real.logb 2 ((zfAlignedStreamConstellation fc l).M j) -
        (1 / ((zfAlignedStreamConstellation fc l).M j : ℝ)) *
          ∑ mj : (zfAlignedStreamConstellation fc l).CodebookIdx j,
            ∫ nVec, Real.logb 2 (∑ nj : (zfAlignedStreamConstellation fc l).CodebookIdx j,
              Real.exp (-complexNormSq ((zfAlignedStreamConstellation fc l).diffVec j mj nj +
                nVec) / σSq) / Real.exp (-complexNormSq nVec / σSq))
              ∂noiseMeasure (l j) σSq := by
  let effCh := zfAlignedEffectiveChannel Hext l V U
  let sfc := zfAlignedStreamConstellation fc l
  let G1 : PrecoderProfile K l := fun _ ↦ 1
  have heff_self : effCh.H j j = 1 := halign.unit_signal j
  have heff_ne : ∀ i : Fin K, i ≠ j → effCh.H j i = 0 := fun i hi ↦ halign.zero_interf j i hi
  have hH2 : ∀ (mRest : sfc.InterfIdx j) (nVec : Fin (l j) → ℂ),
      finiteH2 effCh sfc G1 σSq j mRest nVec =
        (∏ i ∈ Finset.univ.erase j, (sfc.M i : ℝ)) * Real.exp (-complexNormSq nVec / σSq) := by
    intro mRest nVec
    rw [finiteH2_def]
    have hzero : ∀ nRest : sfc.InterfIdx j,
        (∑ i : {i : Fin K // i ≠ j},
          (effCh.H j i.1 * G1 i.1) *ᵥ sfc.diffVec i.1 (mRest i) (nRest i)) = 0 := fun nRest ↦ by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [heff_ne i.1 i.2, Matrix.zero_mul, Matrix.zero_mulVec]
    simp_rw [hzero, zero_add, Finset.sum_const, Finset.card_univ, sfc.card_interfIdx j,
      nsmul_eq_mul, Nat.cast_prod]
  have hH1 : ∀ (m : sfc.JointIdx) (nVec : Fin (l j) → ℂ),
      finiteH1 effCh sfc G1 σSq j m nVec =
        (∏ i ∈ Finset.univ.erase j, (sfc.M i : ℝ)) * ∑ nj : sfc.CodebookIdx j,
          Real.exp (-complexNormSq (sfc.diffVec j (m j) nj + nVec) / σSq) := by
    intro m nVec
    rw [finiteH1_def]
    have heq := Fintype.sum_equiv (sfc.splitJointEquiv j)
      (fun n : sfc.JointIdx ↦ Real.exp (-complexNormSq
        ((∑ i : Fin K, (effCh.H j i * G1 i) *ᵥ sfc.diffVec i (m i) (n i)) + nVec) / σSq))
      (fun p : sfc.CodebookIdx j × sfc.InterfIdx j ↦
        Real.exp (-complexNormSq (sfc.diffVec j (m j) p.1 + nVec) / σSq))
      fun n ↦ by
        have hsum : (∑ i : Fin K, (effCh.H j i * G1 i) *ᵥ sfc.diffVec i (m i) (n i)) =
            sfc.diffVec j (m j) (n j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), heff_self,
            show G1 j = 1 from rfl, Matrix.mul_one, Matrix.one_mulVec]
          have hz : (∑ i ∈ Finset.univ.erase j,
              (effCh.H j i * G1 i) *ᵥ sfc.diffVec i (m i) (n i)) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [heff_ne i (Finset.mem_erase.mp hi).1, Matrix.zero_mul, Matrix.zero_mulVec]
          rw [hz, add_zero]
        rw [hsum, sfc.splitJointEquiv_apply]
    rw [heq, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, sfc.card_interfIdx j, nsmul_eq_mul,
      Nat.cast_prod, ← Finset.mul_sum]
  have hpe_ne : (∏ i ∈ Finset.univ.erase j, (sfc.M i : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (sfc.M_pos i)).ne'
  change finiteUserRate effCh sfc G1 σSq j = _
  rw [finiteUserRate_def]
  have hratio : ∀ (m : sfc.JointIdx) (nVec : Fin (l j) → ℂ),
      finiteH1 effCh sfc G1 σSq j m nVec /
        finiteH2 effCh sfc G1 σSq j (sfc.projInterf j m) nVec =
      (∑ nj : sfc.CodebookIdx j,
        Real.exp (-complexNormSq (sfc.diffVec j (m j) nj + nVec) / σSq)) /
          Real.exp (-complexNormSq nVec / σSq) := fun m nVec ↦ by
    rw [hH1, hH2, mul_div_mul_left _ _ hpe_ne, Finset.sum_div]
  simp_rw [hratio]
  have hsplit := Fintype.sum_equiv (sfc.splitJointEquiv j)
    (fun m : sfc.JointIdx ↦ ∫ nVec, Real.logb 2 ((∑ nj : sfc.CodebookIdx j,
      Real.exp (-complexNormSq (sfc.diffVec j (m j) nj + nVec) / σSq)) /
        Real.exp (-complexNormSq nVec / σSq)) ∂noiseMeasure (l j) σSq)
    (fun p : sfc.CodebookIdx j × sfc.InterfIdx j ↦ ∫ nVec, Real.logb 2 ((∑ nj : sfc.CodebookIdx j,
      Real.exp (-complexNormSq (sfc.diffVec j p.1 nj + nVec) / σSq)) /
        Real.exp (-complexNormSq nVec / σSq)) ∂noiseMeasure (l j) σSq)
    fun _ ↦ rfl
  rw [hsplit, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, sfc.card_interfIdx j, nsmul_eq_mul,
    Nat.cast_prod, ← Finset.mul_sum]
  have hprod : (∏ i : Fin K, (sfc.M i : ℝ)) =
      (sfc.M j : ℝ) * ∏ i ∈ Finset.univ.erase j, (sfc.M i : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (sfc.M i : ℝ)) (Finset.mem_univ j)).symm
  have hMj_ne : (sfc.M j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (sfc.M_pos j)).ne'
  have hscalar : (1 / ((sfc.M j : ℝ) * ∏ i ∈ Finset.univ.erase j, (sfc.M i : ℝ))) *
      (∏ i ∈ Finset.univ.erase j, (sfc.M i : ℝ)) = 1 / (sfc.M j : ℝ) := by
    field_simp [hMj_ne, hpe_ne]
  rw [hprod, ← mul_assoc, hscalar]
  simp_rw [← Finset.sum_div]
  rfl

/-- High-SNR saturation rate of any linear ZF-IA scheme (`InformationTheory.IsZeroForcingAligned`)
on `Hext`: the equalized sum-rate converges as $\sigma^2 \to 0^+$ to
$\sum_{j=1}^K l_j \log_2 Q_j$. -/
theorem tendsto_finiteSumRate_zfAligned {K ν : ℕ} {Nt Nr : Fin K → ℕ}
    (Hext : MIMOICChannel K (fun j ↦ ν * Nt j) (fun j ↦ ν * Nr j))
    (l : Fin K → ℕ)
    (V : ∀ j : Fin K, Matrix (Fin (ν * Nt j)) (Fin (l j)) ℂ)
    (U : ∀ j : Fin K, Matrix (Fin (ν * Nr j)) (Fin (l j)) ℂ)
    (halign : IsZeroForcingAligned Hext.H V U) (fc : FiniteConstellation K Nt) :
    Tendsto (fun σSq ↦ finiteSumRate (zfAlignedEffectiveChannel Hext l V U)
        (zfAlignedStreamConstellation fc l) (fun _ ↦ 1) σSq)
      (𝓝[>] 0) (𝓝 (∑ j : Fin K, (l j : ℝ) * Real.logb 2 (fc.Q j))) := by
  let effCh := zfAlignedEffectiveChannel Hext l V U
  let sfc := zfAlignedStreamConstellation fc l
  have huser : ∀ j : Fin K, Tendsto
      (fun σSq ↦ finiteUserRate effCh sfc (fun _ ↦ 1) σSq j)
      (𝓝[>] 0) (𝓝 ((l j : ℝ) * Real.logb 2 (fc.Q j))) := fun j ↦ by
    have hlogM : Real.logb 2 (sfc.M j) = (l j : ℝ) * Real.logb 2 (fc.Q j) := by
      simp [sfc, sfc.M_def, Real.logb_pow]
    rw [← hlogM]
    have hint_zero : ∀ mj : sfc.CodebookIdx j,
        Tendsto (fun σSq ↦ ∫ nVec, Real.logb 2 (∑ nj : sfc.CodebookIdx j,
          Real.exp (-complexNormSq (sfc.diffVec j mj nj + nVec) / σSq) /
            Real.exp (-complexNormSq nVec / σSq)) ∂noiseMeasure (l j) σSq)
          (𝓝[>] 0) (𝓝 0) := fun mj ↦ by
      let F : ℝ → (Fin (l j) → ℂ) → ℝ := fun σSq z ↦
        Real.logb 2 ((∑ nj : sfc.CodebookIdx j,
          Real.exp (-complexNormSq (sfc.diffVec j mj nj +
            ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq)) /
          Real.exp (-complexNormSq (((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq))
      let bound : (Fin (l j) → ℂ) → ℝ := fun z ↦
        Real.logb 2 (sfc.M j) + complexNormSq z / Real.log 2
      have heq_int : ∀ᶠ σSq in 𝓝[>] (0 : ℝ),
          (∫ nVec, Real.logb 2 (∑ nj : sfc.CodebookIdx j,
            Real.exp (-complexNormSq (sfc.diffVec j mj nj + nVec) / σSq) /
              Real.exp (-complexNormSq nVec / σSq)) ∂noiseMeasure (l j) σSq) =
            ∫ z, F σSq z ∂noiseMeasure (l j) 1 := by
        filter_upwards [self_mem_nhdsWithin] with σSq hσ
        rw [noiseMeasure_eq_map_sqrt hσ.le, integral_map (by fun_prop)]
        · exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [F, Finset.sum_div])
        · refine Continuous.aestronglyMeasurable ?_
          have hc : Continuous (fun nVec : Fin (l j) → ℂ ↦ ∑ nj : sfc.CodebookIdx j,
              Real.exp (-complexNormSq (sfc.diffVec j mj nj + nVec) / σSq) /
                Real.exp (-complexNormSq nVec / σSq)) := by
            refine continuous_finsetSum _ fun nj _ ↦ Continuous.div ?_ ?_
              fun _ ↦ (Real.exp_pos _).ne'
            · simp only [complexNormSq_def]; fun_prop
            · simp only [complexNormSq_def]; fun_prop
          refine hc.logb fun nVec ↦ (Finset.sum_pos (fun nj _ ↦ div_pos (Real.exp_pos _)
            (Real.exp_pos _)) Finset.univ_nonempty).ne'
      have hF_meas : ∀ᶠ σSq in 𝓝[>] (0 : ℝ),
          AEStronglyMeasurable (F σSq) (noiseMeasure (l j) 1) := by
        filter_upwards [self_mem_nhdsWithin] with σSq _
        refine Continuous.aestronglyMeasurable ?_
        refine Continuous.logb (Continuous.div ?_ (by simp only [complexNormSq_def]; fun_prop)
          fun _ ↦ (Real.exp_pos _).ne') fun z ↦ div_ne_zero (Finset.sum_pos
            (fun nj _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne' (Real.exp_pos _).ne'
        refine continuous_finsetSum _ fun nj _ ↦ ?_
        simp only [complexNormSq_def]; fun_prop
      have hbound_int : Integrable bound (noiseMeasure (l j) 1) :=
        (integrable_const _).add ((integrable_complexNormSq_noiseMeasure_one (l j)).div_const _)
      have hbound_le : ∀ᶠ σSq in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂noiseMeasure (l j) 1,
          ‖F σSq z‖ ≤ bound z := by
        filter_upwards [self_mem_nhdsWithin] with σSq hσ
        refine ae_of_all _ fun z ↦ ?_
        have hden_pos : 0 < Real.exp (-complexNormSq (((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq) :=
          Real.exp_pos _
        have h1_le : 1 ≤ (∑ nj : sfc.CodebookIdx j, Real.exp (-complexNormSq
            (sfc.diffVec j mj nj + ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq)) /
            Real.exp (-complexNormSq (((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq) := by
          rw [one_le_div hden_pos]
          simpa using Finset.single_le_sum (f := fun nj : sfc.CodebookIdx j ↦
              Real.exp (-complexNormSq (sfc.diffVec j mj nj +
                ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq))
            (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ mj)
        rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num) h1_le)]
        have hnum_le : (∑ nj : sfc.CodebookIdx j, Real.exp (-complexNormSq
            (sfc.diffVec j mj nj + ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq)) ≤ (sfc.M j : ℝ) :=
          calc _ ≤ ∑ _nj : sfc.CodebookIdx j, (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ ↦ Real.exp_le_one_iff.mpr
                  (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (complexNormSq_nonneg _)) hσ.le)
            _ = (sfc.M j : ℝ) := by simp [sfc.card_codebookIdx j]
        have hden_eq : Real.exp (-complexNormSq (((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq) =
            Real.exp (-complexNormSq z) := by
          rw [complexNormSq_smul_real, Real.sq_sqrt hσ.le, neg_div, mul_div_cancel_left₀ _ hσ.ne']
        have hratio_le : (∑ nj : sfc.CodebookIdx j, Real.exp (-complexNormSq
            (sfc.diffVec j mj nj + ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq)) /
            Real.exp (-complexNormSq (((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq) ≤
            (sfc.M j : ℝ) * Real.exp (complexNormSq z) := by
          rw [hden_eq, div_eq_mul_inv, Real.exp_neg, inv_inv]
          exact mul_le_mul_of_nonneg_right hnum_le (Real.exp_pos _).le
        have hlog := (Real.logb_le_logb (b := 2) (by norm_num)
          (lt_of_lt_of_le zero_lt_one h1_le)
          (mul_pos (Nat.cast_pos.mpr (sfc.M_pos j)) (Real.exp_pos _))).mpr hratio_le
        have hMj_ne : (sfc.M j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (sfc.M_pos j)).ne'
        rw [Real.logb_mul hMj_ne (Real.exp_pos _).ne'] at hlog
        rwa [show Real.logb 2 (Real.exp (complexNormSq z)) = complexNormSq z / Real.log 2 from by
          rw [Real.logb, Real.log_exp]] at hlog
      have hF_tend : ∀ᵐ z ∂noiseMeasure (l j) 1,
          Tendsto (fun σSq ↦ F σSq z) (𝓝[>] 0) (𝓝 0) := by
        refine ae_of_all _ fun z ↦ ?_
        have hnum_tend : Tendsto (fun σSq ↦ ∑ nj : sfc.CodebookIdx j, Real.exp (-complexNormSq
            (sfc.diffVec j mj nj + ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq))
            (𝓝[>] 0) (𝓝 (Real.exp (-complexNormSq z))) := by
          have hs : Tendsto (fun σSq ↦ ∑ nj : sfc.CodebookIdx j, Real.exp (-complexNormSq
              (sfc.diffVec j mj nj + ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq))
              (𝓝[>] 0) (𝓝 (∑ nj : sfc.CodebookIdx j,
                if nj = mj then Real.exp (-complexNormSq z) else 0)) := by
            refine tendsto_finsetSum _ fun nj _ ↦ ?_
            by_cases hnm : nj = mj
            · subst hnm
              have hev : ∀ᶠ σSq in 𝓝[>] (0 : ℝ), Real.exp (-complexNormSq
                  (sfc.diffVec j nj nj + ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq) =
                  Real.exp (-complexNormSq z) := by
                filter_upwards [self_mem_nhdsWithin] with σSq hσ
                rw [sfc.diffVec_self, zero_add, complexNormSq_smul_real, Real.sq_sqrt hσ.le,
                  neg_div, mul_div_cancel_left₀ _ hσ.ne']
              rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
              exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm]
              exact tendsto_exp_neg_div_nhdsWithin_zero
                (mt (sfc.diffVec_eq_zero_iff j).mp (Ne.symm hnm)) z
          simpa using hs
        have hden_tend : Tendsto (fun σSq ↦
            Real.exp (-complexNormSq (((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq))
            (𝓝[>] 0) (𝓝 (Real.exp (-complexNormSq z))) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with σSq hσ
          rw [complexNormSq_smul_real, Real.sq_sqrt hσ.le, neg_div, mul_div_cancel_left₀ _ hσ.ne']
        have hdiv := hnum_tend.div hden_tend (Real.exp_pos _).ne'
        rw [div_self (Real.exp_pos _).ne'] at hdiv
        have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
        simpa [F, Real.logb, Real.log_one, zero_div] using hlog.div_const (Real.log 2)
      have hdct := tendsto_integral_filter_of_dominated_convergence (μ := noiseMeasure (l j) 1)
        bound hF_meas hbound_le hbound_int hF_tend
      simpa using hdct.congr' (heq_int.mono fun _ h ↦ h.symm)
    have ht : Tendsto (fun σSq ↦ Real.logb 2 (sfc.M j) - (1 / (sfc.M j : ℝ)) *
        ∑ mj : sfc.CodebookIdx j, ∫ nVec, Real.logb 2 (∑ nj : sfc.CodebookIdx j,
          Real.exp (-complexNormSq (sfc.diffVec j mj nj + nVec) / σSq) /
            Real.exp (-complexNormSq nVec / σSq)) ∂noiseMeasure (l j) σSq)
        (𝓝[>] 0) (𝓝 (Real.logb 2 (sfc.M j) - (1 / (sfc.M j : ℝ)) * 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.mul (by simpa using tendsto_finsetSum _ fun mj _ ↦ hint_zero mj))
    have ht' : Tendsto (fun σSq ↦ finiteUserRate effCh sfc (fun _ ↦ 1) σSq j)
        (𝓝[>] 0) (𝓝 (Real.logb 2 (sfc.M j) - (1 / (sfc.M j : ℝ)) * 0)) :=
      ht.congr' (by
        filter_upwards [self_mem_nhdsWithin] with σSq _
        exact (finiteUserRate_zfAligned_eq Hext l V U halign fc σSq j).symm)
    simpa using ht'
  simp_rw [finiteSumRate_def]
  exact tendsto_finsetSum Finset.univ fun j _ ↦ huser j

/-- Equivalence of `∑ j : Fin K, l j * logb 2 (Q j)` with `iaSumRate` when user `j`'s
stream count `l j` sums `iaSIMOStreamLen` over user `j`'s `NT` virtual single-antenna users. -/
theorem sum_zfAligned_eq_iaSumRate {K NT : ℕ} (hNT : 0 < NT)
    (fc : FiniteConstellation K (fun _ ↦ NT)) (NR n : ℕ)
    (l : Fin K → ℕ)
    (hl : ∀ j : Fin K,
      l j = ∑ a : Fin NT, iaSIMOStreamLen K NT NR n (finProdFinEquiv (j, a))) :
    (∑ j : Fin K, (l j : ℝ) * Real.logb 2 (fc.Q j)) = iaSumRate fc NR n := by
  rw [iaSumRate_def]
  have heq : (∑ s : Fin (K * NT),
      (iaSIMOStreamLen K NT NR n s : ℝ) * Real.logb 2 (iaStreamCard fc s)) =
      ∑ p : Fin K × Fin NT,
        (iaSIMOStreamLen K NT NR n (finProdFinEquiv p) : ℝ) *
          Real.logb 2 (iaStreamCard fc (finProdFinEquiv p)) :=
    (Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl).symm
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hl j, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [iaStreamCard_finProdFinEquiv hNT fc j a]

end ZFAlignedChannel

/-! ### 3. Gou–Jafar SIMO Alignment Bridge for Corollary 2 -/

section GouJafarCorollary2

/-- **Corollary 2 (almost-everywhere Gou–Jafar bridge)**: whenever `0 < NT`, `NT ≤ NR`, and
`iaEta NT NR < K`,
for every `n : ℕ`, almost every `NR × NT` channel sequence over `iaExtensionLen K NT NR n` uses
admits zero-forcing interference alignment achieving per-user stream counts
`iaUserStreamLen K NT NR n j` and high-SNR finite-alphabet sum-rate `iaSumRate fc NR n`, while
taking the supremum over `n` yields $\frac{\eta}{\eta + 1}\sum_{j=1}^K \log_2 M_j$ and
sum-rate loss $\frac{1}{\eta + 1}\sum_{j=1}^K \log_2 M_j$. -/
theorem corollary_high_snr_ia_ae {K NT NR : ℕ} (hNT : 0 < NT) (hNR : NT ≤ NR)
    (hK : iaEta NT NR < K) (fc : FiniteConstellation K (fun _ ↦ NT)) :
    (∀ n : ℕ,
      ∀ᵐ hSeq : (Fin (iaExtensionLen K NT NR n) → Fin K → Fin K → Fin NR → Fin NT → ℂ)
        ∂iaChannelMeasure (iaExtensionLen K NT NR n) K NR NT,
        ∃ (V : ∀ j : Fin K,
            Matrix (Fin (iaExtensionLen K NT NR n * NT))
              (Fin (iaUserStreamLen K NT NR n j)) ℂ)
          (U : ∀ j : Fin K,
            Matrix (Fin (iaExtensionLen K NT NR n * NR))
              (Fin (iaUserStreamLen K NT NR n j)) ℂ),
          IsZeroForcingAligned
            (timeVaryingExtendedChannel
              (fun t ↦ (⟨fun j i ↦ Matrix.of (hSeq t j i)⟩ :
                MIMOICChannel K (fun _ ↦ NT) (fun _ ↦ NR)))).H V U ∧
          Tendsto (fun σSq ↦ finiteSumRate
              (zfAlignedEffectiveChannel
                (timeVaryingExtendedChannel
                  (fun t ↦ (⟨fun j i ↦ Matrix.of (hSeq t j i)⟩ :
                    MIMOICChannel K (fun _ ↦ NT) (fun _ ↦ NR))))
                (iaUserStreamLen K NT NR n) V U)
              (zfAlignedStreamConstellation fc (iaUserStreamLen K NT NR n)) (fun _ ↦ 1) σSq)
            (𝓝[>] 0) (𝓝 (iaSumRate fc NR n))) ∧
    ((⨆ n : ℕ, iaAvgSumRate fc NR n) =
      ((iaEta NT NR : ℝ) / ((iaEta NT NR : ℝ) + 1)) * ∑ j : Fin K, Real.logb 2 (fc.M j)) ∧
    (((∑ j : Fin K, Real.logb 2 (fc.M j)) - (⨆ n : ℕ, iaAvgSumRate fc NR n)) =
      ((iaEta NT NR : ℝ) + 1)⁻¹ * ∑ j : Fin K, Real.logb 2 (fc.M j)) := by
  refine ⟨fun n ↦ ?_, by rw [iSup_iaAvgSumRate_eq hNT fc NR, iaAvgSumRateLimit_def],
    iaLoss_eq hNT fc NR⟩
  refine (gouJafar_simo_interference_alignment hNT hNR hK n).mono fun hSeq ⟨V, U, halign⟩ ↦ ?_
  let Hext := timeVaryingExtendedChannel
    (fun t ↦ (⟨fun j i ↦ Matrix.of (hSeq t j i)⟩ : MIMOICChannel K (fun _ ↦ NT) (fun _ ↦ NR)))
  have hH : Hext.H = fun j i ↦ timeVaryingBlockMatrix fun t ↦ Matrix.of (hSeq t j i) := by
    funext j i; exact timeVaryingExtendedChannel_H _ j i
  have halign' : IsZeroForcingAligned Hext.H V U := by rw [hH]; exact halign
  refine ⟨V, U, halign', ?_⟩
  have ht := tendsto_finiteSumRate_zfAligned Hext (iaUserStreamLen K NT NR n) V U halign' fc
  rwa [sum_zfAligned_eq_iaSumRate hNT fc NR n _ (iaUserStreamLen_def K NT NR n)] at ht

end GouJafarCorollary2

/-! ### 4. Unconditional K = 3 SISO Witness and N_T ≤ N_R Necessity -/

section SISO3WitnessAndNecessity

/-- Explicit time-varying normalized $K = 3, N_T = N_R = 1$ channel sequence over
$\nu_n = 2(n+1)^3$ extensions: direct channels equal $+1$, while cross-channels alternate $+1, -1$
across even and odd time slots. -/
def threeUserSISOSeq (n : ℕ) :
    Fin (iaExtensionLen 3 1 1 n) → MIMOICChannel 3 (fun _ ↦ 1) (fun _ ↦ 1) := fun t ↦
  { H := fun j i ↦
      Matrix.of fun _ _ ↦ if Even t.1 ∨ j = i then (1 : ℂ) else (-1 : ℂ) }

/-- Explicit interference-alignment precoding matrices $\mathbf{V}_j \in \mathbb{C}^{\nu_n \times
l_j}$ for the $K = 3$ SISO channel extension `threeUserSISOSeq n`. -/
def threeUserSISOPrecoder (n : ℕ) :
    ∀ j : Fin 3, Matrix (Fin (iaExtensionLen 3 1 1 n * 1))
      (Fin (iaUserStreamLen 3 1 1 n j)) ℂ := fun _ ↦
  Matrix.of fun r c ↦ if r.1 / 2 = c.1 then 1 else 0

/-- Explicit zero-forcing receive combiners $\mathbf{U}_j \in \mathbb{C}^{\nu_n \times l_j}$ for
the $K = 3$ SISO channel extension `threeUserSISOSeq n`. -/
noncomputable def threeUserSISOCombiner (n : ℕ) :
    ∀ j : Fin 3, Matrix (Fin (iaExtensionLen 3 1 1 n * 1))
      (Fin (iaUserStreamLen 3 1 1 n j)) ℂ := fun _ ↦
  Matrix.of fun r c ↦ if r.1 / 2 = c.1 then (2⁻¹ : ℂ) else 0

/-- Every time-slot channel of `threeUserSISOSeq n` satisfies channel normalization. -/
theorem isChannelNormalized_threeUserSISOSeq (n : ℕ) (t : Fin (iaExtensionLen 3 1 1 n)) :
    IsChannelNormalized (threeUserSISOSeq n t) := by
  rw [isChannelNormalized_iff]
  intro j i
  rw [frobeniusNormSq_def]
  simp only [threeUserSISOSeq, Fin.sum_univ_one, Matrix.of_apply]
  split_ifs <;> norm_num

private lemma iaUserStreamLen_three_one_one_le (n : ℕ) (j : Fin 3) :
    iaUserStreamLen 3 1 1 n j ≤ (n + 1) ^ 3 := by
  rw [iaUserStreamLen_def, Fin.sum_univ_one, iaSIMOStreamLen_def, iaEta_self one_pos,
    show iaRho 3 1 1 = 3 by rw [iaRho_def, iaEta_self one_pos]]
  split_ifs <;> simp [Nat.pow_le_pow_left (Nat.le_succ n) 3]

private lemma threeUserSISO_entry (n : ℕ) (j i : Fin 3)
    (r : Fin (iaUserStreamLen 3 1 1 n j)) (c : Fin (iaUserStreamLen 3 1 1 n i)) :
    ((threeUserSISOCombiner n j)ᴴ *
      (timeVaryingExtendedChannel (threeUserSISOSeq n)).H j i *
      threeUserSISOPrecoder n i) r c =
      if r.1 = c.1 then if j = i then (1 : ℂ) else 0 else 0 := by
  have hnu : iaExtensionLen 3 1 1 n = 2 * (n + 1) ^ 3 := by simp [iaExtensionLen_def, iaRho_def]
  have hstream_le := iaUserStreamLen_three_one_one_le n
  have hH_diag : ∀ r' c' : Fin (iaExtensionLen 3 1 1 n * 1),
      (timeVaryingExtendedChannel (threeUserSISOSeq n)).H j i r' c' =
        if r' = c' then if Even r'.1 ∨ j = i then (1 : ℂ) else (-1 : ℂ) else 0 := fun r' c' ↦ by
    rw [timeVaryingExtendedChannel_H, timeVaryingBlockMatrix_apply]
    have hsymm : ∀ x : Fin (iaExtensionLen 3 1 1 n * 1),
        finProdFinEquiv.symm x = (⟨x.1, by simpa using x.2⟩, 0) := fun x ↦
      finProdFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp))
    rw [hsymm r', hsymm c']
    by_cases hrc : r' = c'
    · subst hrc; simp [threeUserSISOSeq]
    · have hne : (⟨r'.1, by simpa using r'.2⟩ : Fin (iaExtensionLen 3 1 1 n)) ≠
          ⟨c'.1, by simpa using c'.2⟩ := fun h ↦ hrc (Fin.ext (Fin.mk.inj h))
      simp [hrc, hne]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hterm : ∀ k : Fin (iaExtensionLen 3 1 1 n * 1),
      (threeUserSISOCombiner n j)ᴴ r k *
        ((timeVaryingExtendedChannel (threeUserSISOSeq n)).H j i *
          threeUserSISOPrecoder n i) k c =
      if k.1 / 2 = r.1 ∧ k.1 / 2 = c.1 then
        if Even k.1 ∨ j = i then (2⁻¹ : ℂ) else -(2⁻¹ : ℂ)
      else 0 := fun k ↦ by
    rw [Matrix.mul_apply]
    have hsum_k : (∑ x : Fin (iaExtensionLen 3 1 1 n * 1),
        (timeVaryingExtendedChannel (threeUserSISOSeq n)).H j i k x *
          threeUserSISOPrecoder n i x c) =
        (timeVaryingExtendedChannel (threeUserSISOSeq n)).H j i k k *
          threeUserSISOPrecoder n i k c := by
      refine Finset.sum_eq_single k (fun x _ hxk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)
      rw [hH_diag k x, ite_eq_right_iff.mpr fun h ↦ absurd h hxk.symm, zero_mul]
    rw [hsum_k, Matrix.conjTranspose_apply, threeUserSISOCombiner, threeUserSISOPrecoder,
      hH_diag k k]
    simp only [Matrix.of_apply, ↓reduceIte]
    by_cases h1 : k.1 / 2 = r.1
    · by_cases h2 : k.1 / 2 = c.1
      · by_cases h3 : Even k.1 ∨ j = i
        · simp [eq_true h1, eq_true h2, eq_true h3]
        · simp [eq_true h1, eq_true h2, eq_false h3]
      · simp [eq_true h1, eq_false h2]
    · simp [eq_false h1]
  simp_rw [hterm]
  by_cases hrc : r.1 = c.1
  · let k0 : Fin (iaExtensionLen 3 1 1 n * 1) := ⟨2 * c.1, by
      have hc2 : c.1 < (n + 1) ^ 3 := lt_of_lt_of_le c.2 (hstream_le i); omega⟩
    let k1 : Fin (iaExtensionLen 3 1 1 n * 1) := ⟨2 * c.1 + 1, by
      have hc2 : c.1 < (n + 1) ^ 3 := lt_of_lt_of_le c.2 (hstream_le i); omega⟩
    have hk01 : k0 ≠ k1 := fun h ↦ by have := congr_arg Fin.val h; simp [k0, k1] at this
    rw [Finset.sum_eq_add k0 k1 hk01 (fun k _ ⟨hk0, hk1⟩ ↦ ?_) (by simp) (by simp)]
    · have hk0_div : k0.1 / 2 = c.1 := by simp [k0]
      have hk1_div : k1.1 / 2 = c.1 := by simp [k1]; omega
      have hk0_even : Even k0.1 := ⟨c.1, by simp [k0]; ring⟩
      have hk1_odd : ¬ Even k1.1 := fun ⟨m, hm⟩ ↦ by simp [k1] at hm; omega
      by_cases hji : j = i
      · simp [hrc, hji, hk0_div, hk1_div]; norm_num
      · simp [hrc, hji, hk0_div, hk1_div, hk0_even, hk1_odd]
    · refine ite_eq_right_iff.mpr fun hpair ↦ False.elim ?_
      have hkdiv : k.1 / 2 = c.1 := hpair.2
      rcases (by omega : k.1 = 2 * c.1 ∨ k.1 = 2 * c.1 + 1) with h | h
      · exact hk0 (Fin.ext h)
      · exact hk1 (Fin.ext h)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrc]
    exact Finset.sum_eq_zero fun k _ ↦
      ite_eq_right_iff.mpr fun hpair ↦ absurd (hpair.1.symm.trans hpair.2) hrc

/-- **Non-vacuous ZF-IA witness (`K = 3, NT = NR = 1, η = 1`)**: under standard Lean axioms,
explicit time-varying normalized channels (`threeUserSISOSeq`), precoders `V`, and ZF combiners
`U` satisfy `IsZeroForcingAligned` for every extension index `n : ℕ`, achieve exact rate
`iaSumRate fc 1 n`, and converge in normalized sum-rate to `(1 / 2) * ∑ j, logb 2 (fc.M j)`. -/
theorem exists_zfAligned_threeUserSISO (fc : FiniteConstellation 3 (fun _ ↦ 1)) :
    (∀ n : ℕ,
      IsZeroForcingAligned (timeVaryingExtendedChannel (threeUserSISOSeq n)).H
        (threeUserSISOPrecoder n) (threeUserSISOCombiner n) ∧
      Tendsto (fun σSq ↦ finiteSumRate
          (zfAlignedEffectiveChannel (timeVaryingExtendedChannel (threeUserSISOSeq n))
            (iaUserStreamLen 3 1 1 n)
            (threeUserSISOPrecoder n) (threeUserSISOCombiner n))
          (zfAlignedStreamConstellation fc (iaUserStreamLen 3 1 1 n)) (fun _ ↦ 1) σSq)
        (𝓝[>] 0) (𝓝 (iaSumRate fc 1 n))) ∧
    Tendsto (fun n : ℕ ↦ iaAvgSumRate fc 1 n)
      atTop (𝓝 ((1 / 2 : ℝ) * ∑ j : Fin 3, Real.logb 2 (fc.M j))) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · have halign : IsZeroForcingAligned (timeVaryingExtendedChannel (threeUserSISOSeq n)).H
        (threeUserSISOPrecoder n) (threeUserSISOCombiner n) := by
      refine ⟨fun j i hij ↦ ?_, fun j ↦ ?_⟩
      · ext r c; rw [threeUserSISO_entry n j i r c]; simp [hij.symm]
      · ext r c; rw [threeUserSISO_entry n j j r c]; simp [Matrix.one_apply, Fin.ext_iff]
    refine ⟨halign, ?_⟩
    have ht := tendsto_finiteSumRate_zfAligned (timeVaryingExtendedChannel (threeUserSISOSeq n))
      (iaUserStreamLen 3 1 1 n) (threeUserSISOPrecoder n) (threeUserSISOCombiner n) halign fc
    have heq_rate := sum_zfAligned_eq_iaSumRate zero_lt_one fc 1 n (iaUserStreamLen 3 1 1 n)
      (iaUserStreamLen_def 3 1 1 n)
    rwa [heq_rate] at ht
  · have hlim : iaAvgSumRateLimit fc 1 = (1 / 2 : ℝ) * ∑ j : Fin 3, Real.logb 2 (fc.M j) := by
      rw [iaAvgSumRateLimit_def, iaEta_self zero_lt_one]
      norm_num
    simpa [hlim] using tendsto_iaAvgSumRate zero_lt_one fc 1

/-- Necessity of $N_T \le N_R$ for the Appendix E SIMO-reduction stream profile: when $K = 3$,
$N_T = 2$, and $N_R = 1$ (so $\eta(2, 1) = 2 < 3 = K$), no precoders `V` and combiners `U`
satisfy `IsZeroForcingAligned` with stream allocation `iaUserStreamLen 3 2 1 n` on
`timeVaryingExtendedChannel hSeq` for any channel sequence `hSeq`. -/
theorem not_exists_zfAligned_threeUserTwoByOne (n : ℕ)
    (hSeq : Fin (iaExtensionLen 3 2 1 n) → MIMOICChannel 3 (fun _ ↦ 2) (fun _ ↦ 1)) :
    ¬ ∃ (V : ∀ j : Fin 3,
          Matrix (Fin (iaExtensionLen 3 2 1 n * 2)) (Fin (iaUserStreamLen 3 2 1 n j)) ℂ)
        (U : ∀ j : Fin 3,
          Matrix (Fin (iaExtensionLen 3 2 1 n * 1)) (Fin (iaUserStreamLen 3 2 1 n j)) ℂ),
      IsZeroForcingAligned (timeVaryingExtendedChannel hSeq).H V U := by
  have hH : (timeVaryingExtendedChannel hSeq).H =
      fun j i ↦ timeVaryingBlockMatrix fun t ↦ Matrix.of (fun r c ↦ (hSeq t).H j i r c) := by
    funext j i; rw [timeVaryingExtendedChannel_H]; rfl
  rw [hH]
  exact not_exists_isZeroForcingAligned_threeUserTwoByOne n (fun t j i r c ↦ (hSeq t).H j i r c)

end SISO3WitnessAndNecessity

end Papers.arxiv_1307_4815

end
