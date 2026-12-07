module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Pourbarat, "Stable intersection of
   middle-$\alpha$ Cantor sets", arXiv:1306.5879 (v2), https://arxiv.org/abs/1306.5879. Original
   paper copyright (c) 2013 M. Pourbarat, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1306_5879.RecurrentSlices
public import Papers.arxiv_1306_5879.RecurrentWings
import Mathlib.Tactic

/-!
# Planar Recurrence of $\mathcal{L}$ (Cases 1–3)

Formalizes Section 4, Part 2 (`H.tex`, lines 712–727) of M. Pourbarat, *Stable intersection of
middle-$\alpha$ Cantor sets* (`arXiv:1306.5879v2`), in Lean with standard axioms: every point
$(s, t) \in \mathcal{L}$ is mapped into `interior recurrentSetL` by a nonempty binary word of the
transferred renormalization operators $(*)$ (Cases 1–3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open scoped BigOperators

private theorem renorm_word_openBox_transition {s t s' : ℝ} {u₀ v₀ : ℕ}
    (hs : s' = pParam ^ u₀ / qParam ^ v₀ * s)
    (a : Fin u₀ → ℝ) (b : Fin v₀ → ℝ)
    (hmem : t - ((1 - 1 / pParam) * ∑ k : Fin u₀, a k / pParam ^ (k : ℕ) -
        s * ((1 - 1 / qParam) * ∑ k : Fin v₀, b k / qParam ^ (k : ℕ))) ∈ openBoxProj u₀ v₀ s) :
    (renormRightWord b (renormLeftWord a (s, t))).1 = s' ∧
      (renormRightWord b (renormLeftWord a (s, t))).2 ∈ Set.Ioo (-s') 1 := by
  rw [renormLeftWord_eq_seq, renormLeftSeq_apply, renormRightWord_eq_seq, renormRightSeq_apply]
  have hp := pParam_ne_zero; have hq := qParam_ne_zero
  have hp_pos : 0 < pParam ^ u₀ := pow_pos pParam_pos u₀
  have hq_pos : 0 < qParam ^ v₀ := pow_pos qParam_pos v₀
  have hsumA : (∑ k ∈ Finset.range u₀, (if h : k < u₀ then a ⟨k, h⟩ else 0) *
      pParam ^ (u₀ - 1 - k)) = pParam ^ (u₀ - 1) * ∑ k : Fin u₀, a k / pParam ^ (k : ℕ) := by
    rcases Nat.eq_zero_or_pos u₀ with rfl | hu0
    · simp
    · rw [← Fin.sum_univ_eq_sum_range
        (fun k ↦ (if h : k < u₀ then a ⟨k, h⟩ else 0) * pParam ^ (u₀ - 1 - k)) u₀,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [k.isLt, dite_true]
      have hk : u₀ - 1 = (u₀ - 1 - (k : ℕ)) + (k : ℕ) := by omega
      conv_rhs => rw [hk, pow_add]
      field_simp [pow_ne_zero _ hp]
  have hsumB : (∑ k ∈ Finset.range v₀, (if h : k < v₀ then b ⟨k, h⟩ else 0) *
      qParam ^ (v₀ - 1 - k)) = qParam ^ (v₀ - 1) * ∑ k : Fin v₀, b k / qParam ^ (k : ℕ) := by
    rcases Nat.eq_zero_or_pos v₀ with rfl | hv0
    · simp
    · rw [← Fin.sum_univ_eq_sum_range
        (fun k ↦ (if h : k < v₀ then b ⟨k, h⟩ else 0) * qParam ^ (v₀ - 1 - k)) v₀,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [k.isLt, dite_true]
      have hk : v₀ - 1 = (v₀ - 1 - (k : ℕ)) + (k : ℕ) := by omega
      conv_rhs => rw [hk, pow_add]
      field_simp [pow_ne_zero _ hq]
  have hf : pParam ^ u₀ * s / qParam ^ v₀ = s' := by rw [hs]; ring
  have hsnd_eq : pParam ^ u₀ * t - (pParam - 1) *
        (pParam ^ (u₀ - 1) * ∑ k : Fin u₀, a k / pParam ^ (k : ℕ)) +
      pParam ^ u₀ * s / qParam ^ v₀ * (qParam - 1) *
        (qParam ^ (v₀ - 1) * ∑ k : Fin v₀, b k / qParam ^ (k : ℕ)) =
      pParam ^ u₀ * (t - ((1 - 1 / pParam) * ∑ k : Fin u₀, a k / pParam ^ (k : ℕ) -
        s * ((1 - 1 / qParam) * ∑ k : Fin v₀, b k / qParam ^ (k : ℕ)))) := by
    rcases Nat.eq_zero_or_pos u₀ with rfl | hu0 <;> rcases Nat.eq_zero_or_pos v₀ with rfl | hv0
    · simp
    · rw [show qParam ^ v₀ = qParam ^ (v₀ - 1) * qParam by rw [← pow_succ, Nat.sub_add_cancel hv0]]
      simp; field_simp [hq]
    · rw [show pParam ^ u₀ = pParam ^ (u₀ - 1) * pParam by rw [← pow_succ, Nat.sub_add_cancel hu0]]
      simp; field_simp [hp]
    · rw [show pParam ^ u₀ = pParam ^ (u₀ - 1) * pParam by rw [← pow_succ, Nat.sub_add_cancel hu0],
        show qParam ^ v₀ = qParam ^ (v₀ - 1) * qParam by rw [← pow_succ, Nat.sub_add_cancel hv0]]
      field_simp [hp, hq]; ring
  refine ⟨hf, ?_⟩
  dsimp only; rw [hsumA, hsumB, hsnd_eq]
  rw [openBoxProj_def, Set.mem_Ioo] at hmem
  have h1 := mul_lt_mul_of_pos_left hmem.1 hp_pos
  have h2 := mul_lt_mul_of_pos_left hmem.2 hp_pos
  rw [show pParam ^ u₀ * (-s / qParam ^ v₀) = -s' by rw [hs]; ring] at h1
  rw [show pParam ^ u₀ * (1 / pParam ^ u₀) = 1 by field_simp [pow_ne_zero u₀ hp]] at h2
  exact ⟨h1, h2⟩

/-- **Main 2D Recurrence of $\mathcal{L}$** (`H.tex` lines 712–727, Cases 1–3): every point
$(s, t) \in \mathcal{L}$ is transported into `interior recurrentSetL` by a nonempty composition of
the transferred binary renormalization operators $(*)$. -/
theorem recurrentSetL_planar_recurrent :
    ∀ st ∈ recurrentSetL,
      ∃ (m n : ℕ) (a : Fin m → ℝ) (b : Fin n → ℝ),
        0 < m + n ∧
        (∀ i, a i = 0 ∨ a i = 1) ∧
        (∀ j, b j = 0 ∨ b j = 1) ∧
        renormRightWord b (renormLeftWord a st) ∈ interior recurrentSetL := by
  rintro ⟨s, t⟩ hst
  have hmem := hst
  rw [mem_recurrentSetL_iff, deltaBox_def] at hmem
  obtain ⟨⟨hs_lo, hs_hi, _, _⟩, _, _⟩ := hmem
  have hs_box : s ∈ Set.Icc (gammaParam⁻¹ * s2Param) (gammaParam * s1Param) := ⟨hs_lo, hs_hi⟩
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := sParam_chain_bounds
  by_cases hs_mid : s ∈ Set.Icc s1Param s2Param
  · have hslice : t ∈ if s ≤ sCritParam then sliceIMinus s else sliceIPlus s := by
      by_cases hsc : s ≤ sCritParam
      · simp only [hsc, ite_true]
        rw [← recurrentSetL_slice_eq_sliceIMinus ⟨hs_mid.1, hsc⟩]; exact hst
      · simp only [hsc, ite_false]
        rw [← recurrentSetL_slice_eq_sliceIPlus ⟨not_le.mp hsc, hs_mid.2⟩]; exact hst
    obtain ⟨a, b, ha, hb, htarget⟩ := exists_single_returnMap_mem_openSliceTarget hs_mid hslice
    refine ⟨31, 40, a, b, by omega, ha, hb, ?_⟩
    rw [renormRightWord_renormLeftWord_eq]
    exact (mem_interior_recurrentSetL_and_slice_of_mem_openSliceTarget hs_mid htarget).1
  · by_cases hs_open_wing :
        s ∈ Set.Ioo (gammaParam⁻¹ * s2Param) s1Param ∪ Set.Ioo s2Param (gammaParam * s1Param)
    · have hs_wing :
          s ∈ Set.Icc (gammaParam⁻¹ * s2Param) s1Param ∪ Set.Icc s2Param (gammaParam * s1Param) :=
        hs_open_wing.elim (fun h ↦ .inl ⟨h.1.le, h.2.le⟩) (fun h ↦ .inr ⟨h.1.le, h.2.le⟩)
      have ht_slice : t ∈ Set.Icc (sliceA1 s) (sliceB3 s) := by
        rw [← recurrentSetL_slice_eq_Icc_wings hs_wing]; exact hst
      have hsb := s_wings_bounds hs_box
      have hs_pos : 0 < s := by linarith [hsb.1]
      have h1q : 0 < 1 - 1 / qParam := by
        rw [sub_pos, div_lt_one qParam_pos]; exact one_lt_two.trans two_lt_qParam
      have hq39 : 0 < qParam ^ 39 := pow_pos qParam_pos 39
      have hrem_pos : 0 < (1 - 1 / qParam) * s / qParam ^ 39 :=
        div_pos (mul_pos h1q hs_pos) hq39
      have ht_oo : t ∈ Set.Ioo (-s) 1 := by
        rw [sliceA1_eq] at ht_slice; rw [sliceB3_eq] at ht_slice
        exact ⟨by linarith [ht_slice.1], by linarith [ht_slice.2]⟩
      obtain ⟨f, hf, hf_mem⟩ := lemma2_wings_recurrent hs_wing t ht_oo
      have h_single : ∃ (a₁ : Fin 31 → ℝ) (b₁ : Fin 40 → ℝ),
          (∀ i, a₁ i = 0 ∨ a₁ i = 1) ∧ (∀ j, b₁ j = 0 ∨ b₁ j = 1) ∧
          returnMap s a₁ b₁ t ∈ Set.Ioo (-s) 1 := by
        have hcov := openBoxCovered_zero_zero hs_wing (u₀ := 31) (v₀ := 40) le_rfl le_rfl
        obtain ⟨a₁, b₁, ha₁, hb₁, _, _, hm₁⟩ := hcov t (by simpa [openBoxProj_def] using ht_oo)
        obtain ⟨_, ht_eq⟩ := renorm_word_openBox_transition
          (show s = pParam ^ 31 / qParam ^ 40 * s by
            rw [pParam_pow_31_eq_qParam_pow_40, div_self (pow_ne_zero 40 qParam_ne_zero), one_mul])
          a₁ b₁ hm₁
        rw [renormRightWord_renormLeftWord_eq] at ht_eq
        exact ⟨a₁, b₁, ha₁, hb₁, ht_eq⟩
      obtain ⟨a₁, b₁, ha₁, hb₁, ht₁⟩ := h_single
      obtain ⟨k, a₂, b₂, ha₂, hb₂, hst₂⟩ := escape_to_inner_interval hs_box ht₁
      refine ⟨31 + 31 * k, 40 + 40 * k, appendWords a₁ a₂, appendWords b₁ b₂, by omega,
        appendWords_binary ha₁ ha₂, appendWords_binary hb₁ hb₂, ?_⟩
      rw [← renorm_compose_words, renormRightWord_renormLeftWord_eq]
      rcases hst₂ with ⟨hs_eq, ht_eq⟩
      have hpair : renormRightWord b₂ (renormLeftWord a₂ (s, returnMap s a₁ b₁ t)) =
          (s, (renormRightWord b₂ (renormLeftWord a₂ (s, returnMap s a₁ b₁ t))).2) :=
        Prod.ext (Set.mem_singleton_iff.mp hs_eq) rfl
      rw [hpair]
      exact mem_interior_recurrentSetL_of_mem_wings hs_open_wing ht_eq
    · have hs_end : s = gammaParam⁻¹ * s2Param ∨ s = gammaParam * s1Param := by
        by_contra hne; push Not at hne
        have h1 : ¬ s < s1Param := fun h ↦ hs_open_wing (.inl ⟨lt_of_le_of_ne hs_lo hne.1.symm, h⟩)
        have h2 : ¬ s2Param < s := fun h ↦ hs_open_wing (.inr ⟨h, lt_of_le_of_ne hs_hi hne.2⟩)
        exact hs_mid ⟨not_lt.mp h1, not_lt.mp h2⟩
      have hsb := s_wings_bounds hs_box
      have hs_pos : 0 < s := by linarith [hsb.1]
      have h1q : 0 < 1 - 1 / qParam := by
        rw [sub_pos, div_lt_one qParam_pos]; exact one_lt_two.trans two_lt_qParam
      have hq39 : 0 < qParam ^ 39 := pow_pos qParam_pos 39
      have hrem_pos : 0 < (1 - 1 / qParam) * s / qParam ^ 39 :=
        div_pos (mul_pos h1q hs_pos) hq39
      rcases hs_end with rfl | rfl
      · have hs_wing : gammaParam⁻¹ * s2Param ∈
            Set.Icc (gammaParam⁻¹ * s2Param) s1Param ∪ Set.Icc s2Param (gammaParam * s1Param) :=
          .inl ⟨le_rfl, (hc1.trans hc2).le⟩
        have ht_slice : t ∈ Set.Icc (sliceA1 (gammaParam⁻¹ * s2Param))
            (sliceB3 (gammaParam⁻¹ * s2Param)) := by
          rw [← recurrentSetL_slice_eq_Icc_wings hs_wing]; exact hst
        have ht_oo : t ∈ Set.Ioo (-(gammaParam⁻¹ * s2Param)) 1 := by
          rw [sliceA1_eq] at ht_slice; rw [sliceB3_eq] at ht_slice
          exact ⟨by linarith [ht_slice.1], by linarith [ht_slice.2]⟩
        have hcov := openBoxCovered_zero_zero hs_wing (u₀ := 7) (v₀ := 9) (by omega) (by omega)
        obtain ⟨a₁, b₁, ha₁, hb₁, _, _, hm₁⟩ := hcov t (by simpa [openBoxProj_def] using ht_oo)
        have hs_eq : s2Param = pParam ^ 7 / qParam ^ 9 * (gammaParam⁻¹ * s2Param) := by
          rw [pParam_pow_7_div_qParam_pow_9, ← mul_assoc,
            mul_inv_cancel₀ gammaParam_ne_zero, one_mul]
        obtain ⟨hs₁, ht₁⟩ := renorm_word_openBox_transition hs_eq a₁ b₁ hm₁
        have hs₂_box : s2Param ∈ Set.Icc (gammaParam⁻¹ * s2Param) (gammaParam * s1Param) :=
          ⟨(hc1.trans hc2).le.trans (hc3.le.trans hc4.le), hc5.le⟩
        obtain ⟨k, a₂, b₂, ha₂, hb₂, hst₂⟩ :=
          escape_to_inner_interval hs₂_box ht₁
        have hs2_mid : s2Param ∈ Set.Icc s1Param s2Param :=
          ⟨hc3.le.trans hc4.le, le_rfl⟩
        have hnot : ¬ s2Param ≤ sCritParam := not_le.mpr hc4
        have hpair : renormRightWord b₂ (renormLeftWord a₂ (renormRightWord b₁
            (renormLeftWord a₁ (gammaParam⁻¹ * s2Param, t)))) =
            renormRightWord b₂ (renormLeftWord a₂ (s2Param, (renormRightWord b₁
              (renormLeftWord a₁ (gammaParam⁻¹ * s2Param, t))).2)) := by
          congr 2; exact Prod.ext hs₁ rfl
        have hslice2 : (renormRightWord b₂ (renormLeftWord a₂ (renormRightWord b₁
            (renormLeftWord a₁ (gammaParam⁻¹ * s2Param, t))))).2 ∈
            if s2Param ≤ sCritParam then sliceIMinus s2Param else sliceIPlus s2Param := by
          simp only [hnot, ite_false]
          rw [hpair]
          have h_eq_wing : sliceIPlus s2Param = Set.Icc (sliceA1 s2Param) (sliceB3 s2Param) := by
            rw [← recurrentSetL_slice_eq_sliceIPlus ⟨hc4, le_rfl⟩,
              recurrentSetL_slice_eq_Icc_wings (.inr ⟨le_rfl, hc5.le⟩)]
          rw [h_eq_wing]
          exact Set.Ioo_subset_Icc_self hst₂.2
        have hst₂_fst : (renormRightWord b₂ (renormLeftWord a₂ (renormRightWord b₁
            (renormLeftWord a₁ (gammaParam⁻¹ * s2Param, t))))).1 = s2Param := by
          rw [hpair]; exact Set.mem_singleton_iff.mp hst₂.1
        obtain ⟨a₃, b₃, ha₃, hb₃, htarget⟩ :=
          exists_single_returnMap_mem_openSliceTarget hs2_mid hslice2
        refine ⟨7 + 31 * k + 31, 9 + 40 * k + 40,
          appendWords (appendWords a₁ a₂) a₃, appendWords (appendWords b₁ b₂) b₃, by omega,
          appendWords_binary (appendWords_binary ha₁ ha₂) ha₃,
          appendWords_binary (appendWords_binary hb₁ hb₂) hb₃, ?_⟩
        rw [← renorm_compose_words, ← renorm_compose_words]
        have hret : renormRightWord b₃ (renormLeftWord a₃ (renormRightWord b₂ (renormLeftWord a₂
            (renormRightWord b₁ (renormLeftWord a₁ (gammaParam⁻¹ * s2Param, t)))))) =
            (s2Param, returnMap s2Param a₃ b₃ (renormRightWord b₂ (renormLeftWord a₂
              (renormRightWord b₁ (renormLeftWord a₁ (gammaParam⁻¹ * s2Param, t))))).2) := by
          conv_lhs => rw [show renormRightWord b₂ (renormLeftWord a₂ (renormRightWord b₁
            (renormLeftWord a₁ (gammaParam⁻¹ * s2Param, t)))) = (s2Param, (renormRightWord b₂
              (renormLeftWord a₂ (renormRightWord b₁ (renormLeftWord a₁
                (gammaParam⁻¹ * s2Param, t))))).2) from Prod.ext hst₂_fst rfl]
          exact renormRightWord_renormLeftWord_eq _ _ a₃ b₃
        rw [hret]
        exact (mem_interior_recurrentSetL_and_slice_of_mem_openSliceTarget hs2_mid htarget).1
      · have hs_wing : gammaParam * s1Param ∈
            Set.Icc (gammaParam⁻¹ * s2Param) s1Param ∪ Set.Icc s2Param (gammaParam * s1Param) :=
          .inr ⟨hc5.le, le_rfl⟩
        have ht_slice : t ∈ Set.Icc (sliceA1 (gammaParam * s1Param))
            (sliceB3 (gammaParam * s1Param)) := by
          rw [← recurrentSetL_slice_eq_Icc_wings hs_wing]; exact hst
        have ht_oo : t ∈ Set.Ioo (-(gammaParam * s1Param)) 1 := by
          rw [sliceA1_eq] at ht_slice; rw [sliceB3_eq] at ht_slice
          exact ⟨by linarith [ht_slice.1], by linarith [ht_slice.2]⟩
        have hcov := openBoxCovered_zero_zero hs_wing (u₀ := 24) (v₀ := 31) (by omega) (by omega)
        obtain ⟨a₁, b₁, ha₁, hb₁, _, _, hm₁⟩ := hcov t (by simpa [openBoxProj_def] using ht_oo)
        have hs_eq : s1Param = pParam ^ 24 / qParam ^ 31 * (gammaParam * s1Param) := by
          rw [pParam_pow_24_div_qParam_pow_31, ← mul_assoc,
            inv_mul_cancel₀ gammaParam_ne_zero, one_mul]
        obtain ⟨hs₁, ht₁⟩ := renorm_word_openBox_transition hs_eq a₁ b₁ hm₁
        have hs₁_box : s1Param ∈ Set.Icc (gammaParam⁻¹ * s2Param) (gammaParam * s1Param) :=
          ⟨(hc1.trans hc2).le, hc3.le.trans (hc4.le.trans hc5.le)⟩
        obtain ⟨k, a₂, b₂, ha₂, hb₂, hst₂⟩ :=
          escape_to_inner_interval hs₁_box ht₁
        have hs1_mid : s1Param ∈ Set.Icc s1Param s2Param :=
          ⟨le_rfl, hc3.le.trans hc4.le⟩
        have hsc : s1Param ≤ sCritParam := hc3.le
        have hpair : renormRightWord b₂ (renormLeftWord a₂ (renormRightWord b₁
            (renormLeftWord a₁ (gammaParam * s1Param, t)))) =
            renormRightWord b₂ (renormLeftWord a₂ (s1Param, (renormRightWord b₁
              (renormLeftWord a₁ (gammaParam * s1Param, t))).2)) := by
          congr 2; exact Prod.ext hs₁ rfl
        have hslice1 : (renormRightWord b₂ (renormLeftWord a₂ (renormRightWord b₁
            (renormLeftWord a₁ (gammaParam * s1Param, t))))).2 ∈
            if s1Param ≤ sCritParam then sliceIMinus s1Param else sliceIPlus s1Param := by
          simp only [hsc, ite_true]
          rw [hpair]
          have h_eq_wing : sliceIMinus s1Param = Set.Icc (sliceA1 s1Param) (sliceB3 s1Param) := by
            rw [← recurrentSetL_slice_eq_sliceIMinus ⟨le_rfl, hc3.le⟩,
              recurrentSetL_slice_eq_Icc_wings (.inl ⟨(hc1.trans hc2).le, le_rfl⟩)]
          rw [h_eq_wing]
          exact Set.Ioo_subset_Icc_self hst₂.2
        have hst₂_fst : (renormRightWord b₂ (renormLeftWord a₂ (renormRightWord b₁
            (renormLeftWord a₁ (gammaParam * s1Param, t))))).1 = s1Param := by
          rw [hpair]; exact Set.mem_singleton_iff.mp hst₂.1
        obtain ⟨a₃, b₃, ha₃, hb₃, htarget⟩ :=
          exists_single_returnMap_mem_openSliceTarget hs1_mid hslice1
        refine ⟨24 + 31 * k + 31, 31 + 40 * k + 40,
          appendWords (appendWords a₁ a₂) a₃, appendWords (appendWords b₁ b₂) b₃, by omega,
          appendWords_binary (appendWords_binary ha₁ ha₂) ha₃,
          appendWords_binary (appendWords_binary hb₁ hb₂) hb₃, ?_⟩
        rw [← renorm_compose_words, ← renorm_compose_words]
        have hret : renormRightWord b₃ (renormLeftWord a₃ (renormRightWord b₂ (renormLeftWord a₂
            (renormRightWord b₁ (renormLeftWord a₁ (gammaParam * s1Param, t)))))) =
            (s1Param, returnMap s1Param a₃ b₃ (renormRightWord b₂ (renormLeftWord a₂
              (renormRightWord b₁ (renormLeftWord a₁ (gammaParam * s1Param, t))))).2) := by
          conv_lhs => rw [show renormRightWord b₂ (renormLeftWord a₂ (renormRightWord b₁
            (renormLeftWord a₁ (gammaParam * s1Param, t)))) = (s1Param, (renormRightWord b₂
              (renormLeftWord a₂ (renormRightWord b₁ (renormLeftWord a₁
                (gammaParam * s1Param, t))))).2) from Prod.ext hst₂_fst rfl]
          exact renormRightWord_renormLeftWord_eq _ _ a₃ b₃
        rw [hret]
        exact (mem_interior_recurrentSetL_and_slice_of_mem_openSliceTarget hs1_mid htarget).1

end Papers.arxiv_1306_5879
