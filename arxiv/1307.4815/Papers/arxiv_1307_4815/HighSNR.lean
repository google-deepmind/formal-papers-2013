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

public import Papers.arxiv_1307_4815.AchievableRate

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# High-SNR Asymptotic Regime: Constellation Separation and Sum-Rate Saturation

This module formalizes Proposition 3 (with Appendix D) from Yongpeng Wu, Chengshan Xiao, Xiqi
Gao, John D. Matyjas, and Zhi Ding, *Linear Precoder Design for MIMO Interference Channels with
Finite-Alphabet Signaling*, `arXiv:1307.4815v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1307_4815.omegaMin`, `Papers.arxiv_1307_4815.omegaMax`,
  `Papers.arxiv_1307_4815.IsNonCollision`, `Papers.arxiv_1307_4815.IsHighSnrEps`,
  `Papers.arxiv_1307_4815.highSnrPrecoder`, `Papers.arxiv_1307_4815.exists_highSnrEps`:
  non-collision separation parameters and power-feasible high-SNR identity precoders.
- `Papers.arxiv_1307_4815.noiseMeasure_eq_map_sqrt`,
  `Papers.arxiv_1307_4815.complexNormSq_smul_real`,
  `Papers.arxiv_1307_4815.integrable_complexNormSq_noiseMeasure_one`,
  `Papers.arxiv_1307_4815.tendsto_exp_neg_div_nhdsWithin_zero`: Gaussian noise-rescaling
  and dominated-convergence support lemmas.
- `Papers.arxiv_1307_4815.tendsto_finiteUserRate_of_separates`,
  `Papers.arxiv_1307_4815.tendsto_finiteUserRate_highSnrPrecoder`,
  `Papers.arxiv_1307_4815.tendsto_finiteSumRate_highSnrPrecoder`: **Proposition 3**
  (`\label{prop:ach_rate_high}`, `\label{Precoding_high}`–`\label{Precoding_high_sum}`),
  constructing feasible high-SNR power-scaled identity precoders and proving saturation to
  $\sum_{j=1}^K \log_2 M_j$ via noise rescaling and dominated convergence.

## Source correspondence

In `LPIC_double_column_final_arxiv.tex` (`arXiv:1307.4815v1`):
- Section III-A and Appendix D:
  Proposition 3 definitions, noise-rescaling lemmas, and high-SNR saturation theorems.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Matrix TauCeti TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexOrder Topology

namespace Papers.arxiv_1307_4815

/-! ### 1. Proposition 3: High-SNR Constellation Separation and Asymptotic Sum-Rate -/

section Proposition3

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

/-- Channel difference vector $\mathbf{a}_{i,j,m_i,n_i} = \mathbf{H}_{ji}(\mathbf{x}_{i,m_i} -
\mathbf{x}_{i,n_i}) \in \mathbb{C}^{N_{r_j}}$. -/
def channelDiffVec (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (i j : Fin K) (mi ni : fc.CodebookIdx i) : Fin (Nr j) → ℂ :=
  ch.H j i *ᵥ fc.diffVec i mi ni

theorem channelDiffVec_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (i j : Fin K) (mi ni : fc.CodebookIdx i) :
    channelDiffVec ch fc i j mi ni = ch.H j i *ᵥ fc.diffVec i mi ni := by
  rfl

/-- Finite set of all strictly positive entry magnitudes $|a_{i,j,m_i,n_i,t}| > 0$ for user `i`. -/
noncomputable def nonzeroChannelDiffMags (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (i : Fin K) : Finset ℝ := by
  classical
  exact ((Finset.univ :
      Finset (Σ j : Fin K, fc.CodebookIdx i × fc.CodebookIdx i × Fin (Nr j))).filter
    fun x ↦ 0 < ‖channelDiffVec ch fc i x.1 x.2.1 x.2.2.1 x.2.2.2‖).image
      fun x ↦ ‖channelDiffVec ch fc i x.1 x.2.1 x.2.2.1 x.2.2.2‖

/-- Minimum positive received difference magnitude $\omega_{i,\min}$ for transmitter `i`. -/
noncomputable def omegaMin (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (i : Fin K) : ℝ :=
  if h : (nonzeroChannelDiffMags ch fc i).Nonempty then
    (nonzeroChannelDiffMags ch fc i).min' h
  else 0

theorem omegaMin_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) (i : Fin K) :
    omegaMin ch fc i = if h : (nonzeroChannelDiffMags ch fc i).Nonempty then
      (nonzeroChannelDiffMags ch fc i).min' h
    else 0 := by
  rfl

/-- Maximum positive received difference magnitude $\omega_{i,\max}$ for transmitter `i`. -/
noncomputable def omegaMax (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (i : Fin K) : ℝ :=
  if h : (nonzeroChannelDiffMags ch fc i).Nonempty then
    (nonzeroChannelDiffMags ch fc i).max' h
  else 0

theorem omegaMax_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) (i : Fin K) :
    omegaMax ch fc i = if h : (nonzeroChannelDiffMags ch fc i).Nonempty then
      (nonzeroChannelDiffMags ch fc i).max' h
    else 0 := by
  rfl

/-- Non-collision hypothesis: every distinct symbol pair $(m_i, n_i)$ of user $i$ remains distinct
through every link $\mathbf{H}_{ji}$ (`ch.H j i *ᵥ fc.diffVec i m n ≠ 0`). -/
def IsNonCollision (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) : Prop :=
  ∀ j i : Fin K, ∀ m n : fc.CodebookIdx i, m ≠ n → ch.H j i *ᵥ fc.diffVec i m n ≠ 0

theorem isNonCollision_iff (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) :
    IsNonCollision ch fc ↔
      ∀ j i : Fin K, ∀ m n : fc.CodebookIdx i, m ≠ n → ch.H j i *ᵥ fc.diffVec i m n ≠ 0 := by
  rfl

/-- High-SNR power-scaled identity precoding profile:
$\mathbf{G}_i = \sqrt{\varepsilon_i P_i / N_{t_i}} \mathbf{I}_{N_{t_i}}$. -/
noncomputable def highSnrPrecoder (P ε : Fin K → ℝ) : PrecoderProfile K Nt :=
  fun i ↦ ((Real.sqrt (ε i * P i / (Nt i : ℝ)) : ℝ) : ℂ) •
    (1 : Matrix (Fin (Nt i)) (Fin (Nt i)) ℂ)

theorem highSnrPrecoder_def (P ε : Fin K → ℝ) :
    highSnrPrecoder (Nt := Nt) P ε = fun i ↦
      ((Real.sqrt (ε i * P i / (Nt i : ℝ)) : ℝ) : ℂ) •
        (1 : Matrix (Fin (Nt i)) (Fin (Nt i)) ℂ) := by
  rfl

@[simp]
theorem highSnrPrecoder_apply (P ε : Fin K → ℝ) (i : Fin K) :
    highSnrPrecoder (Nt := Nt) P ε i =
      ((Real.sqrt (ε i * P i / (Nt i : ℝ)) : ℝ) : ℂ) •
        (1 : Matrix (Fin (Nt i)) (Fin (Nt i)) ℂ) := by
  rfl

/-- Sequential separation condition:
$\sqrt{\varepsilon_i P_i / N_{t_i}}\,\omega_{i,\min} > \sum_{q=i+1}^K \sqrt{\varepsilon_q P_q /
N_{t_q}}\,\omega_{q,\max}$. -/
def IsHighSnrEps (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (P ε : Fin K → ℝ) : Prop :=
  ∀ i : Fin K,
    Real.sqrt (ε i * P i / (Nt i : ℝ)) * omegaMin ch fc i >
      ∑ q ∈ Finset.univ.filter (fun q : Fin K ↦ i < q),
        Real.sqrt (ε q * P q / (Nt q : ℝ)) * omegaMax ch fc q

theorem isHighSnrEps_iff (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (P ε : Fin K → ℝ) :
    IsHighSnrEps ch fc P ε ↔
      ∀ i : Fin K,
        Real.sqrt (ε i * P i / (Nt i : ℝ)) * omegaMin ch fc i >
          ∑ q ∈ Finset.univ.filter (fun q : Fin K ↦ i < q),
            Real.sqrt (ε q * P q / (Nt q : ℝ)) * omegaMax ch fc q := by
  rfl

private theorem mem_nonzeroChannelDiffMags_iff {ch : MIMOICChannel K Nt Nr}
    {fc : FiniteConstellation K Nt} {i j : Fin K} {mi ni : fc.CodebookIdx i} {t : Fin (Nr j)}
    (ht : 0 < ‖channelDiffVec ch fc i j mi ni t‖) :
    ‖channelDiffVec ch fc i j mi ni t‖ ∈ nonzeroChannelDiffMags ch fc i := by
  classical
  refine Finset.mem_image.mpr ⟨⟨j, mi, ni, t⟩, ?_, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩

private theorem omegaMin_pos_of_nonCollision {ch : MIMOICChannel K Nt Nr}
    {fc : FiniteConstellation K Nt} (hnc : IsNonCollision ch fc)
    (hM : ∀ i, 1 < fc.M i) (i : Fin K) :
    0 < omegaMin ch fc i := by
  have hcard : 1 < Fintype.card (fc.CodebookIdx i) := by rw [fc.card_codebookIdx]; exact hM i
  obtain ⟨m, n, hne⟩ := Fintype.one_lt_card_iff.mp hcard
  have hv := hnc i i m n hne
  have hex : ∃ t : Fin (Nr i), channelDiffVec ch fc i i m n t ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨t, ht⟩ := hex
  have hmem := mem_nonzeroChannelDiffMags_iff (norm_pos_iff.mpr ht)
  have hne_set : (nonzeroChannelDiffMags ch fc i).Nonempty := ⟨_, hmem⟩
  rw [omegaMin_def]
  split_ifs
  have hmin := (nonzeroChannelDiffMags ch fc i).min'_mem hne_set
  classical
  rcases Finset.mem_image.mp hmin with ⟨x, hx, hx_eq⟩
  rw [← hx_eq]
  exact (Finset.mem_filter.mp hx).2

private theorem omegaMin_le_norm_of_pos {ch : MIMOICChannel K Nt Nr}
    {fc : FiniteConstellation K Nt} {i j : Fin K} {mi ni : fc.CodebookIdx i} {t : Fin (Nr j)}
    (ht : 0 < ‖channelDiffVec ch fc i j mi ni t‖) :
    omegaMin ch fc i ≤ ‖channelDiffVec ch fc i j mi ni t‖ := by
  have hmem := mem_nonzeroChannelDiffMags_iff ht
  have hne : (nonzeroChannelDiffMags ch fc i).Nonempty := ⟨_, hmem⟩
  rw [omegaMin_def]
  split_ifs
  exact Finset.min'_le _ _ hmem

private theorem norm_le_omegaMax (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (i j : Fin K) (mi ni : fc.CodebookIdx i) (t : Fin (Nr j)) :
    ‖channelDiffVec ch fc i j mi ni t‖ ≤ omegaMax ch fc i := by
  by_cases ht : 0 < ‖channelDiffVec ch fc i j mi ni t‖
  · have hmem := mem_nonzeroChannelDiffMags_iff ht
    have hne : (nonzeroChannelDiffMags ch fc i).Nonempty := ⟨_, hmem⟩
    rw [omegaMax_def]
    split_ifs
    exact Finset.le_max' _ _ hmem
  · have h0 : ‖channelDiffVec ch fc i j mi ni t‖ = 0 :=
      le_antisymm (not_lt.mp ht) (norm_nonneg _)
    rw [h0, omegaMax_def]
    split_ifs with h
    · obtain ⟨_, hx⟩ := h
      classical
      rcases Finset.mem_image.mp hx with ⟨y, hy, hy_eq⟩
      exact le_trans (Finset.mem_filter.mp hy).2.le (by rw [hy_eq]; exact Finset.le_max' _ _ hx)
    · exact le_rfl

private theorem omegaMin_le_omegaMax (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (i : Fin K) :
    omegaMin ch fc i ≤ omegaMax ch fc i := by
  rw [omegaMin_def, omegaMax_def]
  split_ifs with h
  · exact Finset.min'_le _ _ (Finset.max'_mem _ h)
  · exact le_rfl

/-- Existence of positive separation parameters `ε` satisfying `\label{Precoding_high_2}` with
`ε ⟨0, hK⟩ = 1` and `0 < ε i ≤ 1` for all users `i`. -/
theorem exists_highSnrEps (hK : 0 < K) (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (hnc : IsNonCollision ch fc)
    {P : Fin K → ℝ} (hP : ∀ i, 0 < P i) (hNt : ∀ i, 0 < Nt i) (hM : ∀ i, 1 < fc.M i) :
    ∃ ε : Fin K → ℝ, ε ⟨0, hK⟩ = 1 ∧ (∀ i, 0 < ε i ∧ ε i ≤ 1) ∧ IsHighSnrEps ch fc P ε := by
  let a : Fin K → ℝ := fun i ↦ Real.sqrt (P i / (Nt i : ℝ)) * omegaMin ch fc i
  let b : Fin K → ℝ := fun i ↦ Real.sqrt (P i / (Nt i : ℝ)) * omegaMax ch fc i
  have ha_pos : ∀ i, 0 < a i := fun i ↦
    mul_pos (Real.sqrt_pos.mpr (div_pos (hP i) (Nat.cast_pos.mpr (hNt i))))
      (omegaMin_pos_of_nonCollision hnc hM i)
  have hb_pos : ∀ i, 0 < b i := fun i ↦
    lt_of_lt_of_le (ha_pos i) (mul_le_mul_of_nonneg_left (omegaMin_le_omegaMax ch fc i)
      (Real.sqrt_nonneg _))
  let i0 : Fin K := ⟨0, hK⟩
  let A_min : ℝ := (Finset.univ.image a).min' (Finset.image_nonempty.mpr ⟨i0, Finset.mem_univ _⟩)
  let B_sum : ℝ := ∑ q : Fin K, b q
  have hAmin_pos : 0 < A_min := by
    have hmem := Finset.min'_mem (Finset.univ.image a)
      (Finset.image_nonempty.mpr ⟨i0, Finset.mem_univ _⟩)
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    rw [show A_min = a i from hi.symm]
    exact ha_pos i
  have hAmin_le : ∀ i, A_min ≤ a i := fun i ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hBsum_pos : 0 < B_sum :=
    Finset.sum_pos (fun q _ ↦ hb_pos q) ⟨i0, Finset.mem_univ _⟩
  let r : ℝ := A_min / (2 * (A_min + B_sum))
  have hr_pos : 0 < r := div_pos hAmin_pos (mul_pos two_pos (add_pos hAmin_pos hBsum_pos))
  have hr_lt_one : r < 1 := by
    rw [div_lt_one (mul_pos two_pos (add_pos hAmin_pos hBsum_pos))]
    linarith [hAmin_pos, hBsum_pos]
  have hrB_lt : r * B_sum < A_min := by
    have hrB_eq : r * B_sum = A_min * (B_sum / (2 * (A_min + B_sum))) := by ring
    have hfrac : B_sum / (2 * (A_min + B_sum)) < 1 := by
      rw [div_lt_one (mul_pos two_pos (add_pos hAmin_pos hBsum_pos))]
      linarith [hAmin_pos, hBsum_pos]
    rw [hrB_eq]
    exact mul_lt_of_lt_one_right hAmin_pos hfrac
  let ε : Fin K → ℝ := fun i ↦ (r ^ i.1) ^ 2
  refine ⟨ε, by simp [ε], fun i ↦ ?_, ?_⟩
  · have hri_pos : 0 < r ^ i.1 := pow_pos hr_pos i.1
    have hri_le : r ^ i.1 ≤ 1 := pow_le_one₀ hr_pos.le hr_lt_one.le
    exact ⟨sq_pos_of_pos hri_pos, pow_le_one₀ hri_pos.le hri_le⟩
  · intro i
    have hsqrt_eps : ∀ q : Fin K,
        Real.sqrt (ε q * P q / (Nt q : ℝ)) = r ^ q.1 * Real.sqrt (P q / (Nt q : ℝ)) := fun q ↦ by
      rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_pos hr_pos q.1).le]
    simp_rw [hsqrt_eps, mul_assoc]
    change ∑ q ∈ Finset.univ.filter (fun q : Fin K ↦ i < q), r ^ q.1 * b q < r ^ i.1 * a i
    have hle_sum : (∑ q ∈ Finset.univ.filter (fun q : Fin K ↦ i < q), r ^ q.1 * b q) ≤
        r ^ (i.1 + 1) * B_sum := by
      calc _ ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin K ↦ i < q), r ^ (i.1 + 1) * b q := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hlt : i.1 + 1 ≤ q.1 := (Finset.mem_filter.mp hq).2
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hr_pos.le hr_lt_one.le hlt) (hb_pos q).le
        _ = r ^ (i.1 + 1) * ∑ q ∈ Finset.univ.filter (fun q : Fin K ↦ i < q), b q :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ r ^ (i.1 + 1) * B_sum := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_pos hr_pos _).le
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun q _ _ ↦ (hb_pos q).le
    refine lt_of_le_of_lt hle_sum ?_
    rw [pow_succ, mul_assoc]
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hrB_lt (hAmin_le i)) (pow_pos hr_pos i.1)

/-- Power feasibility of `highSnrPrecoder P ε` when `0 ≤ ε i ≤ 1`, `0 ≤ P i`, `0 < Nt i`. -/
theorem isPowerFeasible_highSnrPrecoder {P ε : Fin K → ℝ}
    (hP : ∀ i, 0 ≤ P i) (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1) (hNt : ∀ i, 0 < Nt i) :
    IsPowerFeasible P (highSnrPrecoder (Nt := Nt) P ε) := by
  rw [isPowerFeasible_iff]
  intro i
  rw [highSnrPrecoder_apply, frobeniusNormSq_smul]
  have hf1 : frobeniusNormSq (1 : Matrix (Fin (Nt i)) (Fin (Nt i)) ℂ) = (Nt i : ℝ) := by
    rw [frobeniusNormSq_eq_re_trace_mul_conjTranspose]
    simp
  rw [hf1, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (div_nonneg (mul_nonneg (hε i).1 (hP i)) (Nat.cast_nonneg _)),
    div_mul_cancel₀ _ (Nat.cast_pos.mpr (hNt i)).ne']
  exact mul_le_of_le_one_left (hP i) (hε i).2

/-- Constellation separation for `highSnrPrecoder` on all distinct joint index pairs `m ≠ n`. -/
theorem highSnrPrecoder_separates_joint (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (hnc : IsNonCollision ch fc)
    {P ε : Fin K → ℝ} (hε_pos : ∀ i, 0 < ε i) (hP : ∀ i, 0 < P i) (hNt : ∀ i, 0 < Nt i)
    (hEps : IsHighSnrEps ch fc P ε) (j : Fin K) {m n : fc.JointIdx} (hmn : m ≠ n) :
    (∑ i : Fin K, (ch.H j i * highSnrPrecoder P ε i) *ᵥ fc.diffVec i (m i) (n i)) ≠ 0 := by
  have hex : ∃ i : Fin K, m i ≠ n i := by
    by_contra h
    push Not at h
    exact hmn (funext h)
  let s : Finset (Fin K) := Finset.univ.filter fun i ↦ m i ≠ n i
  have hs_ne : s.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i0 : Fin K := s.min' hs_ne
  have hi0_mem : i0 ∈ s := Finset.min'_mem s hs_ne
  have hi0_ne : m i0 ≠ n i0 := (Finset.mem_filter.mp hi0_mem).2
  have hlt_eq : ∀ q : Fin K, q < i0 → m q = n q := fun q hq ↦ by
    by_contra hq_ne
    exact absurd (Finset.min'_le s q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_ne⟩))
      (not_le.mpr hq)
  have hv0 : ch.H j i0 *ᵥ fc.diffVec i0 (m i0) (n i0) ≠ 0 := hnc j i0 (m i0) (n i0) hi0_ne
  have hex_t : ∃ t : Fin (Nr j), channelDiffVec ch fc i0 j (m i0) (n i0) t ≠ 0 := by
    by_contra ht
    push Not at ht
    exact hv0 (funext ht)
  obtain ⟨tStar, htStar⟩ := hex_t
  have hscale : ∀ i : Fin K,
      ((ch.H j i * highSnrPrecoder P ε i) *ᵥ fc.diffVec i (m i) (n i)) tStar =
        (Real.sqrt (ε i * P i / (Nt i : ℝ)) : ℂ) *
          channelDiffVec ch fc i j (m i) (n i) tStar := fun i ↦ by
    rw [highSnrPrecoder_apply, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, channelDiffVec_def]
  have hzero_lt : ∀ q : Fin K, q < i0 →
      ((ch.H j q * highSnrPrecoder P ε q) *ᵥ fc.diffVec q (m q) (n q)) tStar = 0 := fun q hq ↦ by
    rw [hlt_eq q hq, fc.diffVec_self, Matrix.mulVec_zero, Pi.zero_apply]
  let rest : ℂ := ∑ q ∈ Finset.univ.filter (fun q : Fin K ↦ i0 < q),
    ((ch.H j q * highSnrPrecoder P ε q) *ᵥ fc.diffVec q (m q) (n q)) tStar
  have hsplit_sum : (∑ i : Fin K,
      ((ch.H j i * highSnrPrecoder P ε i) *ᵥ fc.diffVec i (m i) (n i)) tStar) =
      ((ch.H j i0 * highSnrPrecoder P ε i0) *ᵥ fc.diffVec i0 (m i0) (n i0)) tStar + rest := by
    have huniv : Finset.univ =
        insert i0 (Finset.univ.filter (fun q : Fin K ↦ q < i0) ∪
          Finset.univ.filter (fun q : Fin K ↦ i0 < q)) := by
      ext q
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy q i0 with h | rfl | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    have hdisj1 : i0 ∉ Finset.univ.filter (fun q : Fin K ↦ q < i0) ∪
        Finset.univ.filter (fun q : Fin K ↦ i0 < q) := by
      simp
    have hdisj2 : Disjoint (Finset.univ.filter (fun q : Fin K ↦ q < i0))
        (Finset.univ.filter (fun q : Fin K ↦ i0 < q)) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [huniv, Finset.sum_insert hdisj1, Finset.sum_union hdisj2,
      Finset.sum_eq_zero (fun q hq ↦ hzero_lt q (Finset.mem_filter.mp hq).2), zero_add]
  have hscale_pos : ∀ i : Fin K, 0 < Real.sqrt (ε i * P i / (Nt i : ℝ)) := fun i ↦
    Real.sqrt_pos.mpr (div_pos (mul_pos (hε_pos i) (hP i)) (Nat.cast_pos.mpr (hNt i)))
  have hmain_ge : Real.sqrt (ε i0 * P i0 / (Nt i0 : ℝ)) * omegaMin ch fc i0 ≤
      ‖((ch.H j i0 * highSnrPrecoder P ε i0) *ᵥ fc.diffVec i0 (m i0) (n i0)) tStar‖ := by
    rw [hscale i0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hscale_pos i0).le]
    exact mul_le_mul_of_nonneg_left (omegaMin_le_norm_of_pos (norm_pos_iff.mpr htStar))
      (hscale_pos i0).le
  have hrest_le : ‖rest‖ ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin K ↦ i0 < q),
      Real.sqrt (ε q * P q / (Nt q : ℝ)) * omegaMax ch fc q := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [hscale q, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hscale_pos q).le]
    exact mul_le_mul_of_nonneg_left (norm_le_omegaMax ch fc q j (m q) (n q) tStar)
      (hscale_pos q).le
  have hpos_coord : 0 < ‖(∑ i : Fin K,
      (ch.H j i * highSnrPrecoder P ε i) *ᵥ fc.diffVec i (m i) (n i)) tStar‖ := by
    rw [Finset.sum_apply, hsplit_sum]
    have hrev := norm_sub_le
      (((ch.H j i0 * highSnrPrecoder P ε i0) *ᵥ fc.diffVec i0 (m i0) (n i0)) tStar + rest) rest
    rw [add_sub_cancel_right] at hrev
    have hlt := hEps i0
    linarith
  intro hzero
  have h0 : ‖(∑ i : Fin K,
      (ch.H j i * highSnrPrecoder P ε i) *ᵥ fc.diffVec i (m i) (n i)) tStar‖ = 0 := by
    rw [hzero, Pi.zero_apply, norm_zero]
  linarith

/-- Constellation separation for `highSnrPrecoder` on interference index pairs `mRest ≠ nRest`. -/
theorem highSnrPrecoder_separates_interf (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (hnc : IsNonCollision ch fc)
    {P ε : Fin K → ℝ} (hε_pos : ∀ i, 0 < ε i) (hP : ∀ i, 0 < P i) (hNt : ∀ i, 0 < Nt i)
    (hEps : IsHighSnrEps ch fc P ε) (j : Fin K) {mRest nRest : fc.InterfIdx j}
    (hmn : mRest ≠ nRest) :
    (∑ i : {i : Fin K // i ≠ j},
      (ch.H j i.1 * highSnrPrecoder P ε i.1) *ᵥ fc.diffVec i.1 (mRest i) (nRest i)) ≠ 0 := by
  obtain ⟨mj⟩ := fc.instNonemptyCodebookIdx j
  let m := fc.joinInterf j mj mRest
  let n := fc.joinInterf j mj nRest
  have hmn_joint : m ≠ n := by
    intro h
    apply hmn
    have := congr_arg (fc.projInterf j) h
    simpa [m, n] using this
  have hsep := highSnrPrecoder_separates_joint ch fc hnc hε_pos hP hNt hEps j hmn_joint
  refine fun hzero ↦ hsep ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hj0 : (ch.H j j * highSnrPrecoder P ε j) *ᵥ fc.diffVec j (m j) (n j) = 0 := by
    simp [m, n]
  have hsum_eq : (∑ i ∈ Finset.univ.erase j,
      (ch.H j i * highSnrPrecoder P ε i) *ᵥ fc.diffVec i (m i) (n i)) =
      ∑ i : {i : Fin K // i ≠ j},
        (ch.H j i.1 * highSnrPrecoder P ε i.1) *ᵥ fc.diffVec i.1 (mRest i) (nRest i) :=
    (Finset.sum_bij (fun (i : {i : Fin K // i ≠ j}) _ ↦ i.1)
      (fun (i : {i : Fin K // i ≠ j}) _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by simp [m, n, fc.joinInterf_ne j mj _ i.2])).symm
  rw [hj0, zero_add, hsum_eq, hzero]

/-- Rescaling identity expressing `noiseMeasure d σSq` as the pushforward of `noiseMeasure d 1`
under scalar multiplication by $\sqrt{\sigma^2}$. -/
theorem noiseMeasure_eq_map_sqrt {d : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq) :
    noiseMeasure d σSq =
      (noiseMeasure d 1).map (fun z : Fin d → ℂ ↦ ((Real.sqrt σSq : ℝ) : ℂ) • z) := by
  let L : Matrix (Fin d) (Fin d) ℂ :=
    ((Real.sqrt σSq : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hC1 : (noiseCovMatrix d 1).PosSemidef := (posDef_noiseCovMatrix zero_lt_one).posSemidef
  have hmap := map_affine_properComplexGaussianMeasure (0 : Fin d → ℂ) hC1 L 0
  have hcov : L * noiseCovMatrix d 1 * Lᴴ = noiseCovMatrix d σSq := by
    rw [noiseCovMatrix_def, noiseCovMatrix_def]
    simp only [L, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.mul_smul, Matrix.mul_one, Complex.ofReal_one,
      one_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hσ]
  have hfun : (fun z : Fin d → ℂ ↦ L *ᵥ z + 0) =
      fun z : Fin d → ℂ ↦ ((Real.sqrt σSq : ℝ) : ℂ) • z := by
    ext z; simp [L, Matrix.smul_mulVec]
  rw [hfun, hcov, Matrix.mulVec_zero, zero_add] at hmap
  rw [noiseMeasure_def, noiseMeasure_def]
  exact hmap.symm

/-- Quadratic scaling of `complexNormSq` under multiplication by a real scalar. -/
theorem complexNormSq_smul_real {d : ℕ} (c : ℝ) (z : Fin d → ℂ) :
    complexNormSq ((c : ℂ) • z) = c ^ 2 * complexNormSq z := by
  simp only [complexNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

/-- Integrability of `complexNormSq` under the unit-variance complex Gaussian measure
`noiseMeasure d 1`. -/
theorem integrable_complexNormSq_noiseMeasure_one (d : ℕ) :
    Integrable (fun z : Fin d → ℂ ↦ complexNormSq z) (noiseMeasure d 1) := by
  simp only [complexNormSq_def]
  rw [noiseMeasure_def]
  refine integrable_finsetSum Finset.univ fun r _ ↦ ?_
  simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin d → ℂ)
    (noiseCovMatrix d 1) r

/-- Pointwise vanishing of $\exp(-\|\mathbf{v} + \sqrt{\sigma^2}\mathbf{z}\|^2 / \sigma^2)$ as
$\sigma^2 \to 0^+$ whenever $\mathbf{v} \ne \mathbf{0}$. -/
theorem tendsto_exp_neg_div_nhdsWithin_zero {d : ℕ} {v : Fin d → ℂ} (hv : v ≠ 0)
    (z : Fin d → ℂ) :
    Tendsto (fun σSq : ℝ ↦
        Real.exp (-complexNormSq (v + ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq))
      (𝓝[>] 0) (𝓝 0) := by
  have hex : ∃ r : Fin d, v r ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨r, hr⟩ := hex
  have hpos : 0 < ‖v r‖ := norm_pos_iff.mpr hr
  have hsqrt_tend : Tendsto (fun σSq : ℝ ↦ Real.sqrt σSq * ‖z r‖) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.sqrt_zero] at h0
    simpa using h0.mul_const ‖z r‖
  have hge_half : ∀ᶠ σSq in 𝓝[>] (0 : ℝ),
      ‖v r‖ / 2 ≤ ‖(v + ((Real.sqrt σSq : ℝ) : ℂ) • z) r‖ := by
    filter_upwards [hsqrt_tend.eventually (gt_mem_nhds (half_pos hpos))] with σSq hσlt
    have htri := norm_sub_le (v r + ((Real.sqrt σSq : ℝ) : ℂ) * z r)
      (((Real.sqrt σSq : ℝ) : ℂ) * z r)
    rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.sqrt_nonneg _)] at htri
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hinv_atTop : Tendsto (fun σSq : ℝ ↦ (‖v r‖ / 2) ^ 2 / σSq) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (sq_pos_of_pos (half_pos hpos)) tendsto_inv_nhdsGT_zero
  have hratio_atTop : Tendsto
      (fun σSq : ℝ ↦ complexNormSq (v + ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq)
      (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ hinv_atTop
    filter_upwards [self_mem_nhdsWithin, hge_half] with σSq hσ hr_ge
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hσ)
    have hsq : (‖v r‖ / 2) ^ 2 ≤ ‖(v + ((Real.sqrt σSq : ℝ) : ℂ) • z) r‖ ^ 2 := by
      nlinarith [half_pos hpos]
    rw [complexNormSq_def]
    exact le_trans hsq
      (Finset.single_le_sum (f := fun t : Fin d ↦ ‖(v + ((Real.sqrt σSq : ℝ) : ℂ) • z) t‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r))
  exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hratio_atTop)).congr
    fun σSq ↦ by simp [neg_div]

/-- General high-SNR convergence theorem: any precoder profile `G` that separates every distinct
joint symbol pair `m ≠ n` at receiver `j` achieves the full constellation rate
$\log_2 M_j$ as $\sigma^2 \to 0^+$. -/
theorem tendsto_finiteUserRate_of_separates (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (j : Fin K)
    (hsep : ∀ m n : fc.JointIdx, m ≠ n →
      (∑ i : Fin K, (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (n i)) ≠ 0) :
    Tendsto (fun σSq ↦ finiteUserRate ch fc G σSq j) (𝓝[>] 0) (𝓝 (Real.logb 2 (fc.M j))) := by
  have hsep_interf : ∀ mRest nRest : fc.InterfIdx j, mRest ≠ nRest →
      (∑ i : {i : Fin K // i ≠ j},
        (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (mRest i) (nRest i)) ≠ 0 := by
    intro mRest nRest hmn hzero
    obtain ⟨mj⟩ := fc.instNonemptyCodebookIdx j
    apply hsep (fc.joinInterf j mj mRest) (fc.joinInterf j mj nRest)
    · intro heq
      exact hmn (by simpa using congr_arg (fc.projInterf j) heq)
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [fc.joinInterf_self, fc.diffVec_self, Matrix.mulVec_zero, zero_add]
      have hsub : (∑ i ∈ Finset.univ.erase j, (ch.H j i * G i) *ᵥ
            fc.diffVec i (fc.joinInterf j mj mRest i) (fc.joinInterf j mj nRest i)) =
          ∑ i : {i : Fin K // i ≠ j},
            (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (mRest i) (nRest i) :=
        (Finset.sum_bij (fun (i : {i : Fin K // i ≠ j}) _ ↦ i.1)
          (fun (i : {i : Fin K // i ≠ j}) _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ ↦ by simp [fc.joinInterf_ne j mj _ i.2])).symm
      rw [hsub, hzero]
  have hint_zero : ∀ m : fc.JointIdx,
      Tendsto (fun σSq ↦ ∫ nVec, Real.logb 2 (finiteH1 ch fc G σSq j m nVec /
          finiteH2 ch fc G σSq j (fc.projInterf j m) nVec) ∂noiseMeasure (Nr j) σSq)
        (𝓝[>] 0) (𝓝 0) := fun m ↦ by
    let F : ℝ → (Fin (Nr j) → ℂ) → ℝ := fun σSq z ↦
      Real.logb 2 (finiteH1 ch fc G σSq j m (((Real.sqrt σSq : ℝ) : ℂ) • z) /
        finiteH2 ch fc G σSq j (fc.projInterf j m) (((Real.sqrt σSq : ℝ) : ℂ) • z))
    let bound : (Fin (Nr j) → ℂ) → ℝ := fun z ↦
      Real.logb 2 (∏ i : Fin K, (fc.M i : ℝ)) + complexNormSq z / Real.log 2
    have hH1_cont : ∀ σSq : ℝ, Continuous (finiteH1 ch fc G σSq j m) := fun σSq ↦ by
      rw [funext (finiteH1_def ch fc G σSq j m)]
      simp only [complexNormSq_def]
      fun_prop
    have hH2_cont : ∀ σSq : ℝ, Continuous (finiteH2 ch fc G σSq j (fc.projInterf j m)) :=
      fun σSq ↦ by
        rw [funext (finiteH2_def ch fc G σSq j (fc.projInterf j m))]
        simp only [complexNormSq_def]
        fun_prop
    have heq_int : ∀ᶠ σSq in 𝓝[>] (0 : ℝ),
        (∫ nVec, Real.logb 2 (finiteH1 ch fc G σSq j m nVec /
            finiteH2 ch fc G σSq j (fc.projInterf j m) nVec) ∂noiseMeasure (Nr j) σSq) =
          ∫ z, F σSq z ∂noiseMeasure (Nr j) 1 := by
      filter_upwards [self_mem_nhdsWithin] with σSq hσ
      rw [noiseMeasure_eq_map_sqrt hσ.le, integral_map (by fun_prop)]
      refine Continuous.aestronglyMeasurable ?_
      refine ((hH1_cont σSq).div (hH2_cont σSq) fun y ↦
        (finiteH2_pos ch fc G σSq j (fc.projInterf j m) y).ne').logb fun y ↦
          div_ne_zero (finiteH1_pos ch fc G σSq j m y).ne'
            (finiteH2_pos ch fc G σSq j (fc.projInterf j m) y).ne'
    have hF_meas : ∀ᶠ σSq in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (F σSq) (noiseMeasure (Nr j) 1) := by
      filter_upwards [self_mem_nhdsWithin] with σSq _
      refine Continuous.aestronglyMeasurable ?_
      have h1 : Continuous (fun z ↦
          finiteH1 ch fc G σSq j m (((Real.sqrt σSq : ℝ) : ℂ) • z)) :=
        (hH1_cont σSq).comp ((continuous_const (y := ((Real.sqrt σSq : ℝ) : ℂ))).smul continuous_id)
      have h2 : Continuous (fun z ↦
          finiteH2 ch fc G σSq j (fc.projInterf j m) (((Real.sqrt σSq : ℝ) : ℂ) • z)) :=
        (hH2_cont σSq).comp ((continuous_const (y := ((Real.sqrt σSq : ℝ) : ℂ))).smul continuous_id)
      refine (h1.div h2 fun z ↦ (finiteH2_pos _ _ _ _ _ _ _).ne').logb fun z ↦
        div_ne_zero (finiteH1_pos _ _ _ _ _ _ _).ne' (finiteH2_pos _ _ _ _ _ _ _).ne'
    have hbound_int : Integrable bound (noiseMeasure (Nr j) 1) :=
      (integrable_const _).add ((integrable_complexNormSq_noiseMeasure_one (Nr j)).div_const _)
    have hbound_le : ∀ᶠ σSq in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂noiseMeasure (Nr j) 1,
        ‖F σSq z‖ ≤ bound z := by
      filter_upwards [self_mem_nhdsWithin] with σSq hσ
      refine ae_of_all _ fun z ↦ ?_
      have hH2_pos := finiteH2_pos ch fc G σSq j (fc.projInterf j m)
        (((Real.sqrt σSq : ℝ) : ℂ) • z)
      have h1_le_ratio : 1 ≤ finiteH1 ch fc G σSq j m (((Real.sqrt σSq : ℝ) : ℂ) • z) /
          finiteH2 ch fc G σSq j (fc.projInterf j m) (((Real.sqrt σSq : ℝ) : ℂ) • z) :=
        (one_le_div hH2_pos).mpr (finiteH2_le_finiteH1 _ _ _ _ _ _ _)
      have hF_nonneg : 0 ≤ F σSq z := Real.logb_nonneg (by norm_num) h1_le_ratio
      rw [Real.norm_of_nonneg hF_nonneg]
      have hH1_le : finiteH1 ch fc G σSq j m (((Real.sqrt σSq : ℝ) : ℂ) • z) ≤
          ∏ i : Fin K, (fc.M i : ℝ) := by
        rw [finiteH1_def]
        calc _ ≤ ∑ _n : fc.JointIdx, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (complexNormSq_nonneg _)) hσ.le)
          _ = ∏ i : Fin K, (fc.M i : ℝ) := by simp [fc.card_jointIdx]
      have hexp_le_H2 : Real.exp (-complexNormSq z) ≤
          finiteH2 ch fc G σSq j (fc.projInterf j m) (((Real.sqrt σSq : ℝ) : ℂ) • z) := by
        rw [finiteH2_def]
        have hs := Finset.single_le_sum (f := fun nRest : fc.InterfIdx j ↦ Real.exp (-complexNormSq
            ((∑ i : {i : Fin K // i ≠ j}, (ch.H j i.1 * G i.1) *ᵥ
              fc.diffVec i.1 (fc.projInterf j m i) (nRest i)) +
              ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (fc.projInterf j m))
        have hself : complexNormSq (((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq = complexNormSq z := by
          rw [complexNormSq_smul_real, Real.sq_sqrt hσ.le, mul_div_cancel_left₀ _ hσ.ne']
        simp only [fc.diffVec_self, Matrix.mulVec_zero, Finset.sum_const_zero, zero_add] at hs
        rwa [neg_div, hself] at hs
      have hratio_le : finiteH1 ch fc G σSq j m (((Real.sqrt σSq : ℝ) : ℂ) • z) /
          finiteH2 ch fc G σSq j (fc.projInterf j m) (((Real.sqrt σSq : ℝ) : ℂ) • z) ≤
          (∏ i : Fin K, (fc.M i : ℝ)) * Real.exp (complexNormSq z) := by
        calc _ ≤ (∏ i : Fin K, (fc.M i : ℝ)) / Real.exp (-complexNormSq z) :=
              div_le_div₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hH1_le
                (Real.exp_pos _) hexp_le_H2
          _ = _ := by rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
      have hratio_pos : 0 < (∏ i : Fin K, (fc.M i : ℝ)) * Real.exp (complexNormSq z) :=
        mul_pos (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i)) (Real.exp_pos _)
      have hlog_le := (Real.logb_le_logb (b := 2) (by norm_num)
        (lt_of_lt_of_le zero_lt_one h1_le_ratio) hratio_pos).mpr hratio_le
      have hprod_ne : (∏ i : Fin K, (fc.M i : ℝ)) ≠ 0 :=
        (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i)).ne'
      rw [Real.logb_mul hprod_ne (Real.exp_pos _).ne'] at hlog_le
      have hexp_logb : Real.logb 2 (Real.exp (complexNormSq z)) = complexNormSq z / Real.log 2 := by
        rw [Real.logb, Real.log_exp]
      rw [hexp_logb] at hlog_le
      exact hlog_le
    have hF_tend : ∀ᵐ z ∂noiseMeasure (Nr j) 1,
        Tendsto (fun σSq ↦ F σSq z) (𝓝[>] 0) (𝓝 0) := by
      refine ae_of_all _ fun z ↦ ?_
      have h1_tend : Tendsto (fun σSq ↦
          finiteH1 ch fc G σSq j m (((Real.sqrt σSq : ℝ) : ℂ) • z))
          (𝓝[>] 0) (𝓝 (Real.exp (-complexNormSq z))) := by
        have hsum : Tendsto (fun σSq ↦ ∑ n : fc.JointIdx,
            Real.exp (-complexNormSq ((∑ i : Fin K, (ch.H j i * G i) *ᵥ
              fc.diffVec i (m i) (n i)) + ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq))
            (𝓝[>] 0) (𝓝 (∑ n : fc.JointIdx,
              if n = m then Real.exp (-complexNormSq z) else 0)) := by
          refine tendsto_finsetSum _ fun n _ ↦ ?_
          by_cases hnm : n = m
          · have hev : ∀ᶠ σSq in 𝓝[>] (0 : ℝ),
                Real.exp (-complexNormSq ((∑ i : Fin K, (ch.H j i * G i) *ᵥ
                  fc.diffVec i (m i) (n i)) + ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq) =
                  Real.exp (-complexNormSq z) := by
              filter_upwards [self_mem_nhdsWithin] with σSq hσ
              rw [hnm]
              simp only [fc.diffVec_self, Matrix.mulVec_zero, Finset.sum_const_zero, zero_add]
              rw [complexNormSq_smul_real, neg_div, Real.sq_sqrt hσ.le,
                mul_div_cancel_left₀ _ hσ.ne']
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hnm h]
            exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm]
            exact tendsto_exp_neg_div_nhdsWithin_zero (hsep m n (Ne.symm hnm)) z
        simpa [finiteH1_def] using hsum
      have h2_tend : Tendsto (fun σSq ↦
          finiteH2 ch fc G σSq j (fc.projInterf j m) (((Real.sqrt σSq : ℝ) : ℂ) • z))
          (𝓝[>] 0) (𝓝 (Real.exp (-complexNormSq z))) := by
        have hsum : Tendsto (fun σSq ↦ ∑ nRest : fc.InterfIdx j,
            Real.exp (-complexNormSq ((∑ i : {i : Fin K // i ≠ j}, (ch.H j i.1 * G i.1) *ᵥ
              fc.diffVec i.1 (fc.projInterf j m i) (nRest i)) +
              ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq))
            (𝓝[>] 0) (𝓝 (∑ nRest : fc.InterfIdx j,
              if nRest = fc.projInterf j m then Real.exp (-complexNormSq z) else 0)) := by
          refine tendsto_finsetSum _ fun nRest _ ↦ ?_
          by_cases hnm : nRest = fc.projInterf j m
          · have hev : ∀ᶠ σSq in 𝓝[>] (0 : ℝ),
                Real.exp (-complexNormSq ((∑ i : {i : Fin K // i ≠ j},
                  (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (fc.projInterf j m i) (nRest i)) +
                  ((Real.sqrt σSq : ℝ) : ℂ) • z) / σSq) = Real.exp (-complexNormSq z) := by
              filter_upwards [self_mem_nhdsWithin] with σSq hσ
              rw [hnm]
              simp only [fc.diffVec_self, Matrix.mulVec_zero, Finset.sum_const_zero, zero_add]
              rw [complexNormSq_smul_real, neg_div, Real.sq_sqrt hσ.le,
                mul_div_cancel_left₀ _ hσ.ne']
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hnm h]
            exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm]
            exact tendsto_exp_neg_div_nhdsWithin_zero (hsep_interf _ nRest (Ne.symm hnm)) z
        simpa [finiteH2_def] using hsum
      have hdiv := h1_tend.div h2_tend (Real.exp_pos _).ne'
      rw [div_self (Real.exp_pos _).ne'] at hdiv
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      have hlogb : Tendsto (fun σSq ↦ F σSq z) (𝓝[>] 0) (𝓝 (Real.log 1 / Real.log 2)) :=
        hlog.div_const (Real.log 2)
      simpa [Real.log_one, zero_div] using hlogb
    have hdct := tendsto_integral_filter_of_dominated_convergence (μ := noiseMeasure (Nr j) 1)
      bound hF_meas hbound_le hbound_int hF_tend
    simpa using hdct.congr' (heq_int.mono fun _ h ↦ h.symm)
  have hsum_zero : Tendsto (fun σSq ↦
      Real.logb 2 (fc.M j) - (1 / ∏ i : Fin K, (fc.M i : ℝ)) *
        ∑ m : fc.JointIdx, ∫ nVec, Real.logb 2 (finiteH1 ch fc G σSq j m nVec /
          finiteH2 ch fc G σSq j (fc.projInterf j m) nVec) ∂noiseMeasure (Nr j) σSq)
      (𝓝[>] 0) (𝓝 (Real.logb 2 (fc.M j) - (1 / ∏ i : Fin K, (fc.M i : ℝ)) * 0)) :=
    tendsto_const_nhds.sub
      ((tendsto_const_nhds).mul (by simpa using tendsto_finsetSum _ fun m _ ↦ hint_zero m))
  simpa [finiteUserRate_def] using hsum_zero

/-- **Proposition 3 (per-user saturation)**: under `IsNonCollision ch fc` and parameters `ε`
satisfying `\label{Precoding_high_2}`, `highSnrPrecoder P ε` achieves full constellation rate
$\lim_{\sigma^2 \to 0^+} R_{j,\mathrm{finite}} = \log_2 M_j$. -/
theorem tendsto_finiteUserRate_highSnrPrecoder (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (hnc : IsNonCollision ch fc)
    {P ε : Fin K → ℝ} (hε_pos : ∀ i, 0 < ε i) (hP : ∀ i, 0 < P i) (hNt : ∀ i, 0 < Nt i)
    (hEps : IsHighSnrEps ch fc P ε) (j : Fin K) :
    Tendsto (fun σSq ↦ finiteUserRate ch fc (highSnrPrecoder P ε) σSq j)
      (𝓝[>] 0) (𝓝 (Real.logb 2 (fc.M j))) :=
  tendsto_finiteUserRate_of_separates ch fc (highSnrPrecoder P ε) j fun _ _ hmn ↦
    highSnrPrecoder_separates_joint ch fc hnc hε_pos hP hNt hEps j hmn

/-- **Proposition 3 (high-SNR sum-rate)**: $\lim_{\sigma^2 \to 0^+} R_{\mathrm{sum,finite}} =
\sum_{j=1}^K \log_2 M_j$. -/
theorem tendsto_finiteSumRate_highSnrPrecoder (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (hnc : IsNonCollision ch fc)
    {P ε : Fin K → ℝ} (hε_pos : ∀ i, 0 < ε i) (hP : ∀ i, 0 < P i) (hNt : ∀ i, 0 < Nt i)
    (hEps : IsHighSnrEps ch fc P ε) :
    Tendsto (fun σSq ↦ finiteSumRate ch fc (highSnrPrecoder P ε) σSq)
      (𝓝[>] 0) (𝓝 (∑ j : Fin K, Real.logb 2 (fc.M j))) := by
  simp_rw [finiteSumRate_def]
  exact tendsto_finsetSum Finset.univ fun j _ ↦
    tendsto_finiteUserRate_highSnrPrecoder ch fc hnc hε_pos hP hNt hEps j

end Proposition3

end Papers.arxiv_1307_4815
