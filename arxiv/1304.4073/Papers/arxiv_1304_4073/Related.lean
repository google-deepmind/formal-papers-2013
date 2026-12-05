module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Wan, "Simultaneous approximation for
   scheduling problems", arXiv:1304.4073, https://arxiv.org/abs/1304.4073. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1304_4073.Defs
public import Papers.arxiv_1304_4073.RelatedCore

import Papers.arxiv_1304_4073.Schedules
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Related Machines (`Qm`): Variable-Speed Theorem 14, Lemma 15, and Theorem 16

Formalizes the remaining Section 3 results from Long Wan, *"Simultaneous approximation for
scheduling problems"* (`arXiv:1304.4073`, `main.tex:685-810`):

* Theorem 14, Part 2 (`th:14`, `main.tex:733-736`): `theorem_14_warQmFP_eq` —
  `WAR(Qm(FP)) = (√m + 1) / 2`.
* Lemma 15 (`le:15`, `main.tex:739-742`): `lemma_15_warQmNPFixed_ge` and
  `lemma_15_warQmPPFixed_ge`.
* Theorem 16 (`th:16`, `main.tex:801-809`): `theorem_16_warQm_fixed_ge` and
  `theorem_16_warQm_ge`.
-/

public section

namespace Papers.arxiv_1304_4073

open Finset
open scoped ENNReal

/-! ### Theorem 14, Part 2 (`th:14`, `main.tex:687-736`): `WAR(Qm(FP)) = (√m + 1) / 2` -/

/-- Upper bound `relatedFixedRatio hm s ≤ (√m + 1) / 2` (`main.tex:687-708`). -/
private theorem relatedFixedRatio_le_half_sqrt_add_one {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (hs : Antitone s.speed) :
    relatedFixedRatio hm s ≤ (Real.sqrt (m : ℝ) + 1) / 2 := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hmR
  let Ssum := ∑ i : Fin m, s.speed i
  have hSsum_pos : 0 < Ssum := sum_pos (fun k _ ↦ s.speed_pos k) ⟨⟨0, hm⟩, mem_univ _⟩
  have hs0 : 0 < s.speed ⟨0, hm⟩ := s.speed_pos ⟨0, hm⟩
  let q := Ssum / s.speed ⟨0, hm⟩
  let t := Nat.floor q
  let Δ := q - (t : ℝ)
  let sExt : ℕ → ℝ := fun k ↦ if h : k < m then s.speed ⟨k, h⟩ else 0
  have hpar := relatedFixed_params hm s hs
  have ht1 : 1 ≤ t := hpar.1
  have htm : t ≤ m := hpar.2.1
  have hΔ0 : 0 ≤ Δ := hpar.2.2.1
  have hΔ1 : Δ < 1 := hpar.2.2.2.1
  have htm0 : t = m → Δ = 0 := hpar.2.2.2.2
  by_cases htm_eq : t = m
  · -- All speeds equal: ratio = 1 ≤ (√m + 1) / 2
    have hΔ0' : Δ = 0 := htm0 htm_eq
    have hfull : (univ.filter fun i : Fin m ↦ i.val < t) = univ := by
      ext i; simp only [mem_filter, mem_univ, true_and, iff_true]; omega
    have h1 : relatedFixedRatio hm s = 1 := by
      rw [relatedFixedRatio_eq]
      change Ssum / ((∑ i : Fin m with i.val < t, s.speed i) + Δ * sExt t) = 1
      rw [hfull, hΔ0', zero_mul, add_zero]
      exact div_self (ne_of_gt hSsum_pos)
    rw [h1]; linarith
  · have htm_lt : t < m := lt_of_le_of_ne htm htm_eq
    have hm2 : 2 ≤ m := by omega
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
      linarith
    let tailSum := ∑ i : Fin m with 0 < i.val, s.speed i
    have hSsum_split : Ssum = s.speed ⟨0, hm⟩ + tailSum := by
      have hEq : univ = insert (⟨0, hm⟩ : Fin m) (univ.filter fun i : Fin m ↦ 0 < i.val) := by
        ext i; simp only [mem_univ, mem_insert, mem_filter, true_and, Fin.ext_iff, true_iff]; omega
      dsimp only [Ssum, tailSum]
      conv_lhs => rw [hEq]
      rw [sum_insert (by simp)]
    have htail_pos : 0 < tailSum :=
      sum_pos (fun i _ ↦ s.speed_pos i) ⟨⟨1, by omega⟩, by simp⟩
    let θ := tailSum / ((m : ℝ) - 1)
    have hθ_pos : 0 < θ := div_pos htail_pos hm1_pos
    have hs0_gt_θ : θ < s.speed ⟨0, hm⟩ := by
      rw [div_lt_iff₀ hm1_pos]
      have hq_ltm : q < (m : ℝ) := by
        have h1 : (t : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast htm_lt
        linarith [Nat.lt_floor_add_one q]
      have hSlt : Ssum < (m : ℝ) * s.speed ⟨0, hm⟩ := (div_lt_iff₀ hs0).mp hq_ltm
      linarith
    let ϑ := s.speed ⟨0, hm⟩ / θ
    have hϑ_gt1 : 1 < ϑ := (one_lt_div hθ_pos).mpr hs0_gt_θ
    -- Weighted-average inequality (`eq:15`, `main.tex:690-691`)
    let A := (∑ i : Fin m with 0 < i.val ∧ i.val < t, s.speed i) + Δ * s.speed ⟨t, htm_lt⟩
    let B := (1 - Δ) * s.speed ⟨t, htm_lt⟩ + ∑ i : Fin m with t < i.val, s.speed i
    have hAB : A + B = tailSum := by
      let it : Fin m := ⟨t, htm_lt⟩
      have hdisj1 : Disjoint (univ.filter fun i : Fin m ↦ 0 < i.val ∧ i.val < t) {it} := by
        simp [it]
      have hdisj2 : Disjoint ((univ.filter fun i : Fin m ↦ 0 < i.val ∧ i.val < t) ∪ {it})
          (univ.filter fun i : Fin m ↦ t < i.val) := by
        rw [disjoint_left]; intro i h1 h2
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, it]
          at h1 h2
        omega
      have hunion : ((univ.filter fun i : Fin m ↦ 0 < i.val ∧ i.val < t) ∪ {it}) ∪
          (univ.filter fun i : Fin m ↦ t < i.val) =
          univ.filter (fun i : Fin m ↦ 0 < i.val) := by
        ext i
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, it]
        omega
      have hts : tailSum = (∑ i : Fin m with 0 < i.val ∧ i.val < t, s.speed i) +
          s.speed it + ∑ i : Fin m with t < i.val, s.speed i := by
        dsimp only [tailSum]
        rw [← hunion, sum_union hdisj2, sum_union hdisj1, sum_singleton]
      dsimp only [A, B]; linarith
    let wA : ℝ := (t : ℝ) - 1 + Δ
    let wB : ℝ := (m : ℝ) - (t : ℝ) - Δ
    have hwA_nonneg : 0 ≤ wA := by
      have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
      dsimp only [wA]; linarith
    have hwB_nonneg : 0 ≤ wB := by
      have : (t : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast htm_lt
      dsimp only [wB]; linarith
    have hwAB : wA + wB = (m : ℝ) - 1 := by dsimp only [wA, wB]; ring
    have hA_ge : wA * s.speed ⟨t, htm_lt⟩ ≤ A := by
      have hcardA : (univ.filter fun i : Fin m ↦ 0 < i.val ∧ i.val < t).card = t - 1 := by
        have hEq : (univ.filter fun i : Fin m ↦ 0 < i.val ∧ i.val < t) =
            (Finset.Ico 1 t).attach.image
              (fun y ↦ ⟨y.1, lt_trans (Finset.mem_Ico.mp y.2).2 htm_lt⟩) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
          constructor
          · intro hi; exact ⟨⟨i.val, Finset.mem_Ico.mpr ⟨by omega, hi.2⟩⟩, rfl⟩
          · rintro ⟨⟨v, hv⟩, rfl⟩; have := Finset.mem_Ico.mp hv; omega
        rw [hEq, card_image_of_injective]
        · simp [Nat.card_Ico]
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      have hsumA : ((t - 1 : ℕ) : ℝ) * s.speed ⟨t, htm_lt⟩ ≤
          ∑ i : Fin m with 0 < i.val ∧ i.val < t, s.speed i := by
        calc ((t - 1 : ℕ) : ℝ) * s.speed ⟨t, htm_lt⟩
            = ∑ _i ∈ univ.filter (fun i : Fin m ↦ 0 < i.val ∧ i.val < t),
                s.speed ⟨t, htm_lt⟩ := by rw [sum_const, hcardA, nsmul_eq_mul]
          _ ≤ ∑ i : Fin m with 0 < i.val ∧ i.val < t, s.speed i :=
              sum_le_sum fun i hi ↦ hs (Fin.le_def.mpr (le_of_lt (mem_filter.mp hi).2.2))
      rw [Nat.cast_sub ht1, Nat.cast_one] at hsumA
      dsimp only [A, wA]; linarith
    have hB_le : B ≤ wB * s.speed ⟨t, htm_lt⟩ := by
      have hcardB : (univ.filter fun i : Fin m ↦ t < i.val).card = m - t - 1 := by
        have hEq : (univ.filter fun i : Fin m ↦ t < i.val) =
            (Finset.Ico (t + 1) m).attach.image (fun y ↦ ⟨y.1, (Finset.mem_Ico.mp y.2).2⟩) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
          constructor
          · intro hi; exact ⟨⟨i.val, Finset.mem_Ico.mpr ⟨by omega, i.isLt⟩⟩, rfl⟩
          · rintro ⟨⟨v, hv⟩, rfl⟩; have := Finset.mem_Ico.mp hv; omega
        rw [hEq, card_image_of_injective]
        · simp only [card_attach, Nat.card_Ico]; omega
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      have hsumB : ∑ i : Fin m with t < i.val, s.speed i ≤
          ((m - t - 1 : ℕ) : ℝ) * s.speed ⟨t, htm_lt⟩ := by
        calc ∑ i : Fin m with t < i.val, s.speed i
            ≤ ∑ _i ∈ univ.filter (fun i : Fin m ↦ t < i.val), s.speed ⟨t, htm_lt⟩ :=
              sum_le_sum fun i hi ↦ hs (Fin.le_def.mpr (le_of_lt (mem_filter.mp hi).2))
          _ = ((m - t - 1 : ℕ) : ℝ) * s.speed ⟨t, htm_lt⟩ := by
              rw [sum_const, hcardB, nsmul_eq_mul]
      have hcastB : ((m - t - 1 : ℕ) : ℝ) = (m : ℝ) - (t : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m - t), Nat.cast_sub (le_of_lt htm_lt), Nat.cast_one]
      rw [hcastB] at hsumB
      dsimp only [B, wB]; linarith
    have hA_avg : wA * θ ≤ A := by
      have h1 : wB * A ≥ wA * B := by
        calc wA * B ≤ wA * (wB * s.speed ⟨t, htm_lt⟩) :=
              mul_le_mul_of_nonneg_left hB_le hwA_nonneg
          _ = wB * (wA * s.speed ⟨t, htm_lt⟩) := by ring
          _ ≤ wB * A := mul_le_mul_of_nonneg_left hA_ge hwB_nonneg
      have h2 : wA * tailSum ≤ ((m : ℝ) - 1) * A := by nlinarith [hAB, hwAB]
      have hθm : ((m : ℝ) - 1) * θ = tailSum := mul_div_cancel₀ _ (ne_of_gt hm1_pos)
      nlinarith
    -- Assemble denominator `D = s_0 + A ≥ s_0 + wA * θ`
    have hD_eq : (∑ i : Fin m with i.val < t, s.speed i) + Δ * sExt t = s.speed ⟨0, hm⟩ + A := by
      have hEq : (univ.filter fun i : Fin m ↦ i.val < t) =
          insert (⟨0, hm⟩ : Fin m) (univ.filter fun i : Fin m ↦ 0 < i.val ∧ i.val < t) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [hEq, sum_insert (by simp)]
      simp only [A, sExt, htm_lt, ↓reduceDIte]; ring
    have hwA_eq : wA = ((m : ℝ) - 1) / ϑ := by
      have hqt : (t : ℝ) + Δ = Ssum / s.speed ⟨0, hm⟩ := by dsimp only [Δ, q]; ring
      have hθ0 : θ ≠ 0 := ne_of_gt hθ_pos
      have hs0' : s.speed ⟨0, hm⟩ ≠ 0 := ne_of_gt hs0
      have htail_eq : tailSum = ((m : ℝ) - 1) * θ := (mul_div_cancel₀ _ (ne_of_gt hm1_pos)).symm
      dsimp only [wA, ϑ]
      rw [show (t : ℝ) - 1 + Δ = (t : ℝ) + Δ - 1 by ring, hqt, hSsum_split, htail_eq]
      field_simp
      ring
    have hD_ge : s.speed ⟨0, hm⟩ + (((m : ℝ) - 1) / ϑ) * θ ≤
        (∑ i : Fin m with i.val < t, s.speed i) + Δ * sExt t := by
      rw [hD_eq, ← hwA_eq]; linarith
    have hnum_eq : Ssum = (ϑ + ((m : ℝ) - 1)) * θ := by
      have htail_eq : tailSum = ((m : ℝ) - 1) * θ := (mul_div_cancel₀ _ (ne_of_gt hm1_pos)).symm
      have hs0_eq : s.speed ⟨0, hm⟩ = ϑ * θ := (div_mul_cancel₀ _ (ne_of_gt hθ_pos)).symm
      linarith [hSsum_split]
    have hden_eq : s.speed ⟨0, hm⟩ + (((m : ℝ) - 1) / ϑ) * θ =
        (ϑ + ((m : ℝ) - 1) / ϑ) * θ := by
      have hs0_eq : s.speed ⟨0, hm⟩ = ϑ * θ := (div_mul_cancel₀ _ (ne_of_gt hθ_pos)).symm
      linarith
    have hstep1 : relatedFixedRatio hm s ≤ (ϑ + ((m : ℝ) - 1)) / (ϑ + ((m : ℝ) - 1) / ϑ) := by
      rw [relatedFixedRatio_eq]
      change Ssum / ((∑ i : Fin m with i.val < t, s.speed i) + Δ * sExt t) ≤ _
      calc Ssum / ((∑ i : Fin m with i.val < t, s.speed i) + Δ * sExt t)
          ≤ Ssum / (s.speed ⟨0, hm⟩ + (((m : ℝ) - 1) / ϑ) * θ) :=
            div_le_div_of_nonneg_left (le_of_lt hSsum_pos) (by positivity) hD_ge
        _ = ((ϑ + ((m : ℝ) - 1)) * θ) / ((ϑ + ((m : ℝ) - 1) / ϑ) * θ) := by
            rw [hnum_eq, hden_eq]
        _ = (ϑ + ((m : ℝ) - 1)) / (ϑ + ((m : ℝ) - 1) / ϑ) :=
            mul_div_mul_right _ _ (ne_of_gt hθ_pos)
    have hsq_m : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
    have hamgm : 2 * Real.sqrt (m : ℝ) * (ϑ - 1) ≤ (ϑ - 1) ^ 2 + (m : ℝ) := by
      have hsq : 0 ≤ ((ϑ - 1) - Real.sqrt (m : ℝ)) ^ 2 := sq_nonneg _
      nlinarith only [hsq_m, hsq]
    have hstep2 : (ϑ + ((m : ℝ) - 1)) / (ϑ + ((m : ℝ) - 1) / ϑ) ≤ (Real.sqrt (m : ℝ) + 1) / 2 := by
      have hϑ0 : 0 < ϑ := by linarith
      have hden_pos : 0 < ϑ + ((m : ℝ) - 1) / ϑ := by positivity
      rw [div_le_div_iff₀ hden_pos two_pos]
      have hineq : 2 * ϑ * (ϑ + ((m : ℝ) - 1)) ≤
          (Real.sqrt (m : ℝ) + 1) * (ϑ ^ 2 + ((m : ℝ) - 1)) := by
        have hdiff : (Real.sqrt (m : ℝ) + 1) * (ϑ ^ 2 + ((m : ℝ) - 1)) -
            2 * ϑ * (ϑ + ((m : ℝ) - 1)) =
            (Real.sqrt (m : ℝ) - 1) *
              ((ϑ - 1) ^ 2 + (m : ℝ) - 2 * Real.sqrt (m : ℝ) * (ϑ - 1)) := by
          nlinarith only [hsq_m]
        have hnonneg : 0 ≤ (Real.sqrt (m : ℝ) - 1) *
            ((ϑ - 1) ^ 2 + (m : ℝ) - 2 * Real.sqrt (m : ℝ) * (ϑ - 1)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hineq (le_of_lt (inv_pos.mpr hϑ0))
      have hϑne : ϑ ≠ 0 := ne_of_gt hϑ0
      have hL : ϑ⁻¹ * (2 * ϑ * (ϑ + ((m : ℝ) - 1))) = (ϑ + ((m : ℝ) - 1)) * 2 := by
        field_simp
      have hR : ϑ⁻¹ * ((Real.sqrt (m : ℝ) + 1) * (ϑ ^ 2 + ((m : ℝ) - 1))) =
          (Real.sqrt (m : ℝ) + 1) * (ϑ + ((m : ℝ) - 1) / ϑ) := by
        field_simp
      linarith
    exact hstep1.trans hstep2

/-- **Theorem 14, Part 2** (`th:14`, `main.tex:733-735`): When the machine speeds are part of the
input (`m ≥ 1`), `WAR(Qm(FP)) = (√m + 1) / 2`. -/
theorem theorem_14_warQmFP_eq {m : ℕ} (hm : 0 < m) :
    warQmFP m = ENNReal.ofReal ((Real.sqrt (m : ℝ) + 1) / 2) := by
  rw [warQmFP_eq_iSup_fixed]
  apply le_antisymm
  · refine iSup_le fun s ↦ ?_
    let s' := s.permute (Tuple.sortDesc s.speed)
    rw [← warQmFPFixed_permute s (Tuple.sortDesc s.speed)]
    rw [theorem_14_warQmFPFixed_eq hm s' (s.antitone_permute_sortDesc)]
    exact ENNReal.ofReal_le_ofReal
      (relatedFixedRatio_le_half_sqrt_add_one hm s' (s.antitone_permute_sortDesc))
  · -- Lower bound: `s_1 = √m + 1`, `s_2 = ⋯ = s_m = 1` (`main.tex:710-724`)
    have hmR : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsq_m : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
    let sStar : RelatedSpeeds m :=
      ⟨fun i ↦ if i.val = 0 then Real.sqrt (m : ℝ) + 1 else 1,
       fun i ↦ by split_ifs <;> linarith⟩
    have hsStar_anti : Antitone sStar.speed := by
      intro a b hab
      dsimp only [sStar]
      split_ifs with hb ha
      · exact le_rfl
      · exfalso; have := Fin.le_def.mp hab; omega
      · linarith
      · exact le_rfl
    refine le_trans ?_ (le_iSup_of_le sStar le_rfl)
    rw [theorem_14_warQmFPFixed_eq hm sStar hsStar_anti]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hm1 : m = 1
    · subst hm1
      have hEq : relatedFixedRatio hm sStar = 1 := by
        rw [relatedFixedRatio_eq]
        simp [sStar]
      rw [hEq]; norm_num
    · have hm2 : 2 ≤ m := by omega
      have hsqrt_lt : Real.sqrt (m : ℝ) < (m : ℝ) := by
        have hm2R : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
        have hlt : (m : ℝ) < (m : ℝ) ^ 2 := by nlinarith
        conv_rhs => rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (m : ℝ))]
        exact Real.sqrt_lt_sqrt (by linarith) hlt
      have hSsum : ∑ i : Fin m, sStar.speed i = (m : ℝ) + Real.sqrt (m : ℝ) := by
        let z : Fin m := ⟨0, hm⟩
        rw [← add_sum_erase _ _ (mem_univ z)]
        have hz : sStar.speed z = Real.sqrt (m : ℝ) + 1 := by simp [sStar, z]
        have hrest : ∀ i ∈ univ.erase z, sStar.speed i = 1 := fun i hi ↦ by
          have hne : i.val ≠ 0 := fun h0 ↦ (mem_erase.mp hi).1 (Fin.ext h0)
          simp [sStar, hne]
        rw [hz, sum_congr rfl hrest, sum_const, nsmul_eq_mul, mul_one,
          card_erase_of_mem (mem_univ z), card_fin, Nat.cast_sub hm, Nat.cast_one]
        ring
      have hq : (∑ i : Fin m, sStar.speed i) / sStar.speed ⟨0, hm⟩ = Real.sqrt (m : ℝ) := by
        rw [hSsum]
        have hs0 : sStar.speed ⟨0, hm⟩ = Real.sqrt (m : ℝ) + 1 := by simp [sStar]
        rw [hs0]
        have hne : Real.sqrt (m : ℝ) + 1 ≠ 0 := by linarith
        field_simp
        nlinarith [hsq_m]
      let t := Nat.floor (Real.sqrt (m : ℝ))
      have ht1 : 1 ≤ t := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hmR
        exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
          have := Nat.lt_floor_add_one (Real.sqrt (m : ℝ))
          dsimp only [t] at h0
          rw [h0] at this; norm_num at this; linarith
      have htm_lt : t < m := by
        have : (t : ℝ) < (m : ℝ) := (Nat.floor_le (le_of_lt hsqrt_pos)).trans_lt hsqrt_lt
        exact_mod_cast this
      have hD : (∑ i : Fin m with i.val < t, sStar.speed i) +
          (Real.sqrt (m : ℝ) - (t : ℝ)) * (if h : t < m then sStar.speed ⟨t, h⟩ else 0) =
          2 * Real.sqrt (m : ℝ) := by
        simp only [htm_lt, ↓reduceDIte]
        have hst : sStar.speed ⟨t, htm_lt⟩ = 1 := by simp [sStar, show t ≠ 0 by omega]
        rw [hst, mul_one]
        let z : Fin m := ⟨0, hm⟩
        have hz_mem : z ∈ univ.filter (fun i : Fin m ↦ i.val < t) := by simp [z]; omega
        rw [← add_sum_erase _ _ hz_mem]
        have hz : sStar.speed z = Real.sqrt (m : ℝ) + 1 := by simp [sStar, z]
        have hrest : ∀ i ∈ (univ.filter fun i : Fin m ↦ i.val < t).erase z,
            sStar.speed i = 1 := fun i hi ↦ by
          have hne : i.val ≠ 0 := fun h0 ↦ (mem_erase.mp hi).1 (Fin.ext h0)
          simp [sStar, hne]
        have hcard : (univ.filter fun i : Fin m ↦ i.val < t).card = t := by
          have hEq : (univ.filter fun i : Fin m ↦ i.val < t) =
              (Finset.range t).attach.image
                (fun y ↦ ⟨y.1, lt_trans (Finset.mem_range.mp y.2) htm_lt⟩) := by
            ext i
            simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
            constructor
            · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩
            · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
          rw [hEq, card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        rw [hz, sum_congr rfl hrest, sum_const, nsmul_eq_mul, mul_one,
          card_erase_of_mem hz_mem, hcard, Nat.cast_sub ht1, Nat.cast_one]
        ring
      have heval : relatedFixedRatio hm sStar = (Real.sqrt (m : ℝ) + 1) / 2 := by
        rw [relatedFixedRatio_eq, hq, hSsum, hD]
        have hne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
        field_simp
        nlinarith only [hsq_m]
      rw [heval]

/-! ### Lemma 15 (`le:15`, `main.tex:739-796`) and Theorem 16 (`th:16`, `main.tex:801-809`) -/

/-- Rounding a fractional schedule `S_i` of the unit related-machine instance to a non-preemptive
schedule `S` of `N` identical jobs of size `1 / N` with `L_k^S ≤ L_k^{S_i} + 1 / (N * s_k)`. -/
private theorem exists_np_approx_of_fractional {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (Si : FractionalSchedule m 1) (N : ℕ) (hN : 0 < N) :
    let H : IdenticalInstance m := ⟨N, fun _ ↦ (1 : ℝ) / N, fun _ ↦ by positivity⟩
    ∃ S : NonPreemptiveSchedule m N, ∀ k : Fin m,
      S.load (RelatedInstance.ofIdentical s H).toUnrelated.p k ≤
        unitRelatedLoad s Si k + 1 / ((N : ℝ) * s.speed k) := by
  intro H
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let x : Fin m → ℝ := fun k ↦ Si.frac k 0
  have hx_nonneg : ∀ k, 0 ≤ x k := fun k ↦ Si.frac_nonneg k 0
  have hx_sum : ∑ k : Fin m, x k = 1 := Si.frac_sum 0
  let q : ℕ → ℕ := fun k ↦
    if k < m then Nat.floor ((N : ℝ) * ∑ r : Fin m with r.val < k, x r) else N
  have hq0 : q 0 = 0 := by simp [q, hm]
  have hqm : q m = N := by simp [q]
  have hq_mono : ∀ k₁ k₂, k₁ ≤ k₂ → q k₁ ≤ q k₂ := by
    intro k₁ k₂ h12
    simp only [q]
    split_ifs with h1 h2
    · refine Nat.floor_mono (mul_le_mul_of_nonneg_left ?_ (le_of_lt hNpos))
      refine sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) (fun r _ _ ↦ hx_nonneg r)
      simp only [mem_filter, mem_univ, true_and] at hr ⊢; omega
    · refine Nat.floor_le_of_le ?_
      have hsub : ∑ r : Fin m with r.val < k₁, x r ≤ 1 := by
        rw [← hx_sum]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ ↦ hx_nonneg r
      nlinarith
    · omega
    · exact le_rfl
  have hex : ∀ j : Fin N, ∃ k : Fin m, q k.val ≤ j.val ∧ j.val < q (k.val + 1) := by
    intro j
    have hne : (univ.filter fun k : Fin m ↦ q k.val ≤ j.val).Nonempty := ⟨⟨0, hm⟩, by simp [hq0]⟩
    let k₀ := (univ.filter fun k : Fin m ↦ q k.val ≤ j.val).max' hne
    have hk₀_mem : q k₀.val ≤ j.val := (mem_filter.mp (max'_mem _ hne)).2
    refine ⟨k₀, hk₀_mem, ?_⟩
    by_contra hge
    push Not at hge
    by_cases hlast : k₀.val + 1 < m
    · let k₁ : Fin m := ⟨k₀.val + 1, hlast⟩
      have hk1_mem : k₁ ∈ univ.filter fun k : Fin m ↦ q k.val ≤ j.val := by simp [k₁, hge]
      have hle := le_max' _ k₁ hk1_mem
      have : k₀.val + 1 ≤ k₀.val := Fin.le_def.mp hle
      omega
    · have heq : k₀.val + 1 = m := by omega
      rw [heq, hqm] at hge
      omega
  let assign : Fin N → Fin m := fun j ↦ (hex j).choose
  refine ⟨⟨assign⟩, fun k ↦ ?_⟩
  have hcard : (univ.filter fun j : Fin N ↦ assign j = k).card ≤ q (k.val + 1) - q k.val := by
    have hsub : (univ.filter fun j : Fin N ↦ assign j = k).image Fin.val ⊆
        Finset.Ico (q k.val) (q (k.val + 1)) := by
      intro v hv
      rcases mem_image.mp hv with ⟨j, hj, rfl⟩
      have heq : assign j = k := (mem_filter.mp hj).2
      have hspec := (hex j).choose_spec
      rw [show (hex j).choose = k from heq] at hspec
      exact Finset.mem_Ico.mpr hspec
    calc (univ.filter fun j : Fin N ↦ assign j = k).card
        = ((univ.filter fun j : Fin N ↦ assign j = k).image Fin.val).card :=
          (card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.Ico (q k.val) (q (k.val + 1))).card := card_le_card hsub
      _ = q (k.val + 1) - q k.val := Nat.card_Ico _ _
  have hq_diff : ((q (k.val + 1) - q k.val : ℕ) : ℝ) ≤ (N : ℝ) * x k + 1 := by
    rw [Nat.cast_sub (hq_mono _ _ (Nat.le_succ _))]
    have hupper : (q (k.val + 1) : ℝ) ≤
        (N : ℝ) * ∑ r : Fin m with r.val < k.val + 1, x r := by
      simp only [q]
      split_ifs with hlt
      · exact Nat.floor_le (mul_nonneg (le_of_lt hNpos) (sum_nonneg fun r _ ↦ hx_nonneg r))
      · have hfull : (univ.filter fun r : Fin m ↦ r.val < k.val + 1) = univ := by
          ext r; simp only [mem_filter, mem_univ, true_and, iff_true]; omega
        rw [hfull, hx_sum, mul_one]
    have hlower : (N : ℝ) * (∑ r : Fin m with r.val < k.val, x r) - 1 < (q k.val : ℝ) := by
      simp only [q, k.isLt, ↓reduceIte]
      exact Nat.sub_one_lt_floor _
    have hsplit : ∑ r : Fin m with r.val < k.val + 1, x r =
        (∑ r : Fin m with r.val < k.val, x r) + x k := by
      have hEq : (univ.filter fun r : Fin m ↦ r.val < k.val + 1) =
          insert k (univ.filter fun r : Fin m ↦ r.val < k.val) := by
        ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [hEq, sum_insert (by simp), add_comm]
    rw [hsplit] at hupper
    linarith
  let pH : Fin m → Fin N → ℝ := fun k _ ↦ (1 / (N : ℝ)) / s.speed k
  change (NonPreemptiveSchedule.mk assign).load pH k ≤
    unitRelatedLoad s Si k + 1 / ((N : ℝ) * s.speed k)
  have hload_eq : (NonPreemptiveSchedule.mk assign).load pH k =
      ((univ.filter fun j : Fin N ↦ assign j = k).card : ℝ) * (1 / (N : ℝ) / s.speed k) := by
    rw [NonPreemptiveSchedule.load_eq_sum]
    simp [pH]
  rw [hload_eq, unitRelatedLoad_apply]
  have hcardR : ((univ.filter fun j : Fin N ↦ assign j = k).card : ℝ) ≤ (N : ℝ) * x k + 1 :=
    (Nat.cast_le.mpr hcard).trans hq_diff
  have hsk_pos : 0 < s.speed k := s.speed_pos k
  calc ((univ.filter fun j : Fin N ↦ assign j = k).card : ℝ) * (1 / (N : ℝ) / s.speed k)
      ≤ ((N : ℝ) * x k + 1) * (1 / (N : ℝ) / s.speed k) :=
        mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = Si.frac k 0 / s.speed k + 1 / ((N : ℝ) * s.speed k) := by
        have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
        have hsk0 : s.speed k ≠ 0 := ne_of_gt hsk_pos
        dsimp only [x]
        field_simp

/-- Shared proof of Lemma 15 for any scheduling mode lying between `NP` and `FP` (in particular
both `Qm(NP)` and `Qm(PP)`). -/
private theorem warQmFixed_ge_fp_of_mode {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (hs : Antitone s.speed) (mode : UnrelatedInstance m → Set (Fin m → ℝ))
    (hnp : ∀ I : UnrelatedInstance m, loadSetNP I ⊆ mode I)
    (hnonneg : ∀ I : UnrelatedInstance m, ∀ Y ∈ mode I, ∀ i, 0 ≤ Y i)
    (htoFP : ∀ I : IdenticalInstance m,
      ∀ R ∈ mode (RelatedInstance.ofIdentical s I).toUnrelated,
        ∑ j : Fin I.n, I.p j = 1 →
        ∃ T : FractionalSchedule m 1, ∀ k : Fin m, unitRelatedLoad s T k ≤ R k) :
    warQmFPFixed s ≤
      ⨆ I : IdenticalInstance m,
        bestPrefixRatio (mode (RelatedInstance.ofIdentical s I).toUnrelated) := by
  rw [theorem_14_warQmFPFixed_eq hm s hs]
  let target := relatedFixedRatio hm s
  have htarget_eq : ENNReal.ofReal target =
      bestPrefixRatio (loadSetFP (unitRelated s).toUnrelated) :=
    (bestPrefixRatio_unitRelated_eq hm s hs).symm
  let η := ⨆ I : IdenticalInstance m,
    bestPrefixRatio (mode (RelatedInstance.ofIdentical s I).toUnrelated)
  by_contra hlt
  push Not at hlt
  have hη_ne : η ≠ ⊤ := ne_top_of_lt (lt_trans hlt ENNReal.ofReal_lt_top)
  let ηR := η.toReal
  have hηR_nonneg : 0 ≤ ηR := ENNReal.toReal_nonneg
  have htarget_nonneg : 0 ≤ target := by
    have : (0 : ℝ) < target := by
      have h1 : (1 : ℝ≥0∞) ≤ bestPrefixRatio (loadSetFP (unitRelated s).toUnrelated) := by
        refine one_le_bestPrefixRatio fun X hX ↦ ?_
        rcases mem_loadSetFP_iff.mp hX with ⟨T_raw, rfl⟩
        let T : FractionalSchedule m 1 := T_raw
        rw [← unitRelatedLoad_eq s T]
        have hT_nonneg : ∀ k : Fin m, 0 ≤ unitRelatedLoad s T k := fun k ↦ by
          rw [unitRelatedLoad_eq]
          exact T.load_nonneg (unitRelated s).toUnrelated.p_nonneg k
        have hw := sum_speed_mul_unitRelatedLoad s T
        by_contra hle
        push Not at hle
        have hall0 : ∀ i : Fin m, unitRelatedLoad s T i = 0 := fun i ↦
          le_antisymm (by
            have := single_le_sum (fun k _ ↦ hT_nonneg k) (mem_univ i)
            linarith) (hT_nonneg i)
        have : ∑ i : Fin m, s.speed i * unitRelatedLoad s T i = 0 :=
          sum_eq_zero fun i _ ↦ by rw [hall0 i, mul_zero]
        linarith
      rw [← htarget_eq, ← ENNReal.ofReal_one] at h1
      have h1' : 1 ≤ target := by
        by_contra hlt1
        push Not at hlt1
        have hlt2 := (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hlt1
        exact not_lt_of_ge h1 hlt2
      linarith
    linarith
  have hηR_lt : ηR < target := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
    rwa [ENNReal.toReal_ofReal htarget_nonneg] at this
  let η' := (ηR + target) / 2
  have hη_lt_η' : ηR < η' := by dsimp only [η']; linarith
  have hη'_lt_t : η' < target := by dsimp only [η']; linarith
  have hη'_pos : 0 < η' := by linarith
  let sm := s.speed ⟨m - 1, Nat.sub_lt hm one_pos⟩
  have hsm_pos : 0 < sm := s.speed_pos _
  let Ssum := ∑ k : Fin m, s.speed k
  have hSsum_pos : 0 < Ssum := sum_pos (fun k _ ↦ s.speed_pos k) ⟨⟨0, hm⟩, mem_univ _⟩
  have hs0 : 0 < s.speed ⟨0, hm⟩ := s.speed_pos ⟨0, hm⟩
  have hf_ge : ∀ i : ℕ, 1 ≤ i → i ≤ m → 1 / Ssum ≤ minPrefixLoadFormula hm s i := by
    intro i hi1 _
    rw [minPrefixLoadFormula_eq]
    split_ifs with hcase
    · exact div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hi1) (le_of_lt hSsum_pos)
    · exact one_div_le_one_div_of_le hs0
        (single_le_sum (fun k _ ↦ le_of_lt (s.speed_pos k)) (mem_univ (⟨0, hm⟩ : Fin m)))
  obtain ⟨N, hN⟩ := exists_nat_gt ((η' * (m : ℝ) * Ssum) / ((target - η') * sm))
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have : 0 < (η' * (m : ℝ) * Ssum) / ((target - η') * sm) := by
      have : 0 < target - η' := by linarith
      positivity
    linarith
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let ε : ℝ := 1 / ((N : ℝ) * sm)
  have hε_bound : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      η' * (minPrefixLoadFormula hm s i + (i : ℝ) * ε) < target * minPrefixLoadFormula hm s i := by
    intro i hi1 him
    have hf_i : 1 / Ssum ≤ minPrefixLoadFormula hm s i := hf_ge i hi1 him
    have hi_le : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr him
    have hε_pos : 0 < ε := by positivity
    have h1 : η' * ((m : ℝ) * ε) < (target - η') * (1 / Ssum) := by
      have hdenom : 0 < (target - η') * sm := mul_pos (by linarith) hsm_pos
      have hN' : η' * (m : ℝ) * Ssum < (N : ℝ) * ((target - η') * sm) :=
        (div_lt_iff₀ hdenom).mp hN
      dsimp only [ε]
      have hmul : η' * ((m : ℝ) * (1 / ((N : ℝ) * sm))) * (Ssum * ((N : ℝ) * sm)) =
          η' * (m : ℝ) * Ssum := by
        have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNposR
        have hsm0 : sm ≠ 0 := ne_of_gt hsm_pos
        field_simp
      have hmul2 : (target - η') * (1 / Ssum) * (Ssum * ((N : ℝ) * sm)) =
          (N : ℝ) * ((target - η') * sm) := by
        have hS0 : Ssum ≠ 0 := ne_of_gt hSsum_pos
        field_simp
      have hpos_fac : 0 < Ssum * ((N : ℝ) * sm) := by positivity
      nlinarith
    have h2 : η' * ((i : ℝ) * ε) ≤ η' * ((m : ℝ) * ε) := by
      gcongr
    have h3 : (target - η') * (1 / Ssum) ≤ (target - η') * minPrefixLoadFormula hm s i :=
      mul_le_mul_of_nonneg_left hf_i (by linarith)
    linarith
  let H : IdenticalInstance m := ⟨N, fun _ ↦ (1 : ℝ) / N, fun _ ↦ by positivity⟩
  have hH_sum : ∑ j : Fin H.n, H.p j = 1 := by
    simp [H, ne_of_gt hNposR]
  have hbest_lt : bestPrefixRatio (mode (RelatedInstance.ofIdentical s H).toUnrelated) <
      ENNReal.ofReal η' := by
    have hle_η : bestPrefixRatio (mode (RelatedInstance.ofIdentical s H).toUnrelated) ≤ η :=
      le_iSup_of_le H le_rfl
    have hη_lt : η < ENNReal.ofReal η' := by
      rw [← ENNReal.ofReal_toReal hη_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hη'_pos).mpr hη_lt_η'
    exact lt_of_le_of_lt hle_η hη_lt
  rcases exists_lt_of_bestPrefixRatio_lt hbest_lt with ⟨R, hR_mem, hR_lt⟩
  rcases htoFP H R hR_mem hH_sum with ⟨T, hT_le_R⟩
  let α := ((Finset.Icc 1 m).image fun i ↦
    (η' * (minPrefixLoadFormula hm s i + (i : ℝ) * ε)) / minPrefixLoadFormula hm s i).max' (by
      rw [Finset.image_nonempty]; exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩)
  have hα_lt_target : α < target := by
    rw [Finset.max'_lt_iff]
    intro y hy
    rcases mem_image.mp hy with ⟨i, hi, rfl⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    have hf_pos : 0 < minPrefixLoadFormula hm s i :=
      lt_of_lt_of_le (by positivity) (hf_ge i hi1 him)
    exact (div_lt_iff₀ hf_pos).mpr (hε_bound i hi1 him)
  have hα_nonneg : 0 ≤ α := by
    have hmem1 : (η' * (minPrefixLoadFormula hm s 1 + (1 : ℝ) * ε)) /
        minPrefixLoadFormula hm s 1 ∈ (Finset.Icc 1 m).image (fun i ↦
          (η' * (minPrefixLoadFormula hm s i + (i : ℝ) * ε)) / minPrefixLoadFormula hm s i) :=
      mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, by norm_num⟩
    have hf1_pos : 0 < minPrefixLoadFormula hm s 1 :=
      lt_of_lt_of_le (by positivity) (hf_ge 1 le_rfl hm)
    have h0 : 0 ≤ (η' * (minPrefixLoadFormula hm s 1 + (1 : ℝ) * ε)) /
        minPrefixLoadFormula hm s 1 := by
      have : 0 < ε := by positivity
      positivity
    exact h0.trans (le_max' _ _ hmem1)
  have hT_ratio_le : prefixRatio (loadSetFP (unitRelated s).toUnrelated) (unitRelatedLoad s T) ≤
      ENNReal.ofReal α := by
    refine prefixRatio_le_ofReal hα_nonneg fun Y hY ↦ ?_
    rcases mem_loadSetFP_iff.mp hY with ⟨U_raw, rfl⟩
    let U : FractionalSchedule m 1 := U_raw
    rw [← unitRelatedLoad_eq s U]
    rw [prefixSumLe_smul_right_iff hα_nonneg]
    intro k
    rw [← TauCeti.prefixSum_min k (sortDescVec (unitRelatedLoad s T)),
      ← TauCeti.prefixSum_min k (sortDescVec (unitRelatedLoad s U))]
    set k' := min k m
    have hk'm : k' ≤ m := min_le_right k m
    by_cases hk0 : k' = 0
    · rw [hk0, TauCeti.prefixSum_zero, TauCeti.prefixSum_zero, mul_zero]
    have hk1 : 1 ≤ k' := Nat.one_le_iff_ne_zero.mpr hk0
    rcases exists_regular_achieving_formula hm s hk1 hk'm with ⟨Sk_fp, hSk_reg, hSk_eq⟩
    rcases exists_np_approx_of_fractional hm s Sk_fp N hNpos with ⟨Sk, hSk_le⟩
    have hSk_mem : Sk.load (RelatedInstance.ofIdentical s H).toUnrelated.p ∈
        mode (RelatedInstance.ofIdentical s H).toUnrelated :=
      hnp _ (mem_loadSetNP_iff.mpr ⟨Sk, rfl⟩)
    have hR_le_Sk := prefixSumLe_of_prefixRatio_le_of_nonneg (le_of_lt hη'_pos) (le_of_lt hR_lt)
      hSk_mem (hnonneg _ _ hSk_mem)
    have hR_pref := (prefixSumLe_smul_right_iff (le_of_lt hη'_pos)).mp hR_le_Sk k'
    have hSk_pref : TauCeti.prefixSum k'
        (sortDescVec (Sk.load (RelatedInstance.ofIdentical s H).toUnrelated.p)) ≤
        minPrefixLoadFormula hm s k' + (k' : ℝ) * ε := by
      rcases exists_finset_card_sum_eq_prefixSum_sortDescVec
          (Sk.load (RelatedInstance.ofIdentical s H).toUnrelated.p) hk'm with
        ⟨sub, hsub_card, hsub_sum⟩
      rw [← hsub_sum]
      calc ∑ j ∈ sub, Sk.load (RelatedInstance.ofIdentical s H).toUnrelated.p j
          ≤ ∑ j ∈ sub, (unitRelatedLoad s Sk_fp j + ε) := sum_le_sum fun j _ ↦ by
            have h1 := hSk_le j
            have hsm_le : sm ≤ s.speed j :=
              hs (Fin.le_def.mpr (by dsimp only; omega))
            have h2 : 1 / ((N : ℝ) * s.speed j) ≤ ε := by
              dsimp only [ε]
              exact one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_left hsm_le (le_of_lt hNposR))
            linarith
        _ = (∑ j ∈ sub, unitRelatedLoad s Sk_fp j) + (k' : ℝ) * ε := by
            rw [sum_add_distrib, sum_const, hsub_card, nsmul_eq_mul]
        _ ≤ TauCeti.prefixSum k' (sortDescVec (unitRelatedLoad s Sk_fp)) + (k' : ℝ) * ε := by
            linarith [sum_finset_le_prefixSum_sortDescVec (unitRelatedLoad s Sk_fp) hsub_card]
        _ = minPrefixLoadFormula hm s k' + (k' : ℝ) * ε := by
            rw [sortDescVec_eq_self_of_antitone ((isRegular_iff s Sk_fp).mp hSk_reg), hSk_eq]
    have hα_ge : (η' * (minPrefixLoadFormula hm s k' + (k' : ℝ) * ε)) /
        minPrefixLoadFormula hm s k' ≤ α := by
      dsimp only [α]
      have hmem : (η' * (minPrefixLoadFormula hm s k' + (k' : ℝ) * ε)) /
          minPrefixLoadFormula hm s k' ∈ (Finset.Icc 1 m).image (fun i ↦
            (η' * (minPrefixLoadFormula hm s i + (i : ℝ) * ε)) /
              minPrefixLoadFormula hm s i) :=
        mem_image.mpr ⟨k', Finset.mem_Icc.mpr ⟨hk1, hk'm⟩, rfl⟩
      exact le_max' _ _ hmem
    have hf_pos : 0 < minPrefixLoadFormula hm s k' :=
      lt_of_lt_of_le (by positivity) (hf_ge k' hk1 hk'm)
    have hα_mul : η' * (minPrefixLoadFormula hm s k' + (k' : ℝ) * ε) ≤
        α * minPrefixLoadFormula hm s k' := (div_le_iff₀ hf_pos).mp hα_ge
    have hU_ge := minPrefixLoadFormula_le hm s hs U hk1 hk'm
    calc TauCeti.prefixSum k' (sortDescVec (unitRelatedLoad s T))
        ≤ TauCeti.prefixSum k' (sortDescVec R) := prefixSumLe_of_le hT_le_R k'
      _ ≤ η' * TauCeti.prefixSum k'
            (sortDescVec (Sk.load (RelatedInstance.ofIdentical s H).toUnrelated.p)) := hR_pref
      _ ≤ η' * (minPrefixLoadFormula hm s k' + (k' : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hSk_pref (le_of_lt hη'_pos)
      _ ≤ α * minPrefixLoadFormula hm s k' := hα_mul
      _ ≤ α * TauCeti.prefixSum k' (sortDescVec (unitRelatedLoad s U)) :=
            mul_le_mul_of_nonneg_left hU_ge hα_nonneg
  have hbest_le : ENNReal.ofReal target ≤ ENNReal.ofReal α := by
    rw [htarget_eq]
    exact (bestPrefixRatio_le_of_mem
      (mem_loadSetFP_iff.mpr ⟨T, unitRelatedLoad_eq s T⟩)).trans hT_ratio_le
  have hlt_α : ENNReal.ofReal α < ENNReal.ofReal target :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hα_lt_target
  exact not_lt_of_ge hbest_le hlt_α

/-- **Lemma 15 (NP)** (`le:15`, `main.tex:739-742`): For fixed machine speeds `s_1 ≥ ⋯ ≥ s_m > 0`,
`WAR(Qm(NP)) ≥ WAR(Qm(FP))`. -/
theorem lemma_15_warQmNPFixed_ge {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (hs : Antitone s.speed) :
    warQmFPFixed s ≤ warQmNPFixed s := by
  rw [warQmNPFixed_eq_iSup]
  refine warQmFixed_ge_fp_of_mode hm s hs loadSetNP (fun _ ↦ subset_rfl)
    (fun I Y hY i ↦ loadSetNP_nonneg I hY i) ?_
  intro I R hR hsum1
  rcases mem_loadSetNP_iff.mp hR with ⟨S_raw, rfl⟩
  let S : NonPreemptiveSchedule m I.n := S_raw
  let pI : Fin m → Fin I.n → ℝ := fun i j ↦ I.p j / s.speed i
  let T : FractionalSchedule m 1 :=
    ⟨fun i _ ↦ ∑ j : Fin I.n with S.assign j = i, I.p j,
     fun i _ ↦ sum_nonneg fun j _ ↦ I.p_nonneg j,
     fun _ ↦ by
       simpa [hsum1] using Finset.sum_fiberwise_of_maps_to (s := univ) (g := S.assign) (t := univ)
         (f := I.p) (fun _ _ ↦ mem_univ _)⟩
  refine ⟨T, fun k ↦ ?_⟩
  change unitRelatedLoad s T k ≤ S.load pI k
  rw [unitRelatedLoad_apply, NonPreemptiveSchedule.load_eq_sum]
  dsimp only [T, pI]
  rw [Finset.sum_div]

/-- **Lemma 15 (PP)** (`le:15`, `main.tex:739-742`): For fixed machine speeds `s_1 ≥ ⋯ ≥ s_m > 0`,
`WAR(Qm(PP)) ≥ WAR(Qm(FP))`. -/
theorem lemma_15_warQmPPFixed_ge {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (hs : Antitone s.speed) :
    warQmFPFixed s ≤ warQmPPFixed s := by
  rw [warQmPPFixed_eq_iSup]
  refine warQmFixed_ge_fp_of_mode hm s hs loadSetPP loadSetNP_subset_loadSetPP
    (fun I Y hY i ↦ loadSetPP_nonneg I hY i) ?_
  intro I R hR hsum1
  rcases mem_loadSetPP_iff.mp hR with ⟨S_raw, rfl⟩
  let pI : Fin m → Fin I.n → ℝ := fun i j ↦ I.p j / s.speed i
  let S : PreemptiveSchedule pI := S_raw
  let T : FractionalSchedule m 1 :=
    ⟨fun i _ ↦ ∑ j : Fin I.n, S.frac i j * I.p j,
     fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (S.frac_nonneg i j) (I.p_nonneg j),
     fun _ ↦ by
       rw [sum_comm]
       have h1 : ∀ j : Fin I.n, ∑ i : Fin m, S.frac i j * I.p j = I.p j := fun j ↦ by
         rw [← sum_mul, S.frac_sum j, one_mul]
       simp_rw [h1, hsum1]⟩
  refine ⟨T, fun k ↦ ?_⟩
  change unitRelatedLoad s T k ≤ S.load k
  rw [unitRelatedLoad_apply]
  have hle := S.load_toFractional_le k
  have heq : S.toFractional.load pI k = (∑ j : Fin I.n, S.frac k j * I.p j) / s.speed k := by
    rw [FractionalSchedule.load_eq_sum, Finset.sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [PreemptiveSchedule.toFractional_frac]
    dsimp only [pI]
    ring
  simpa [T, heq] using hle

/-- **Theorem 16, Part 1** (`th:16`, `main.tex:801-806`): For fixed speeds `s_1 ≥ ⋯ ≥ s_m > 0`,
both `WAR(Qm(NP))` and `WAR(Qm(PP))` are at least `relatedFixedRatio hm s`. -/
theorem theorem_16_warQm_fixed_ge {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (hs : Antitone s.speed) :
    ENNReal.ofReal (relatedFixedRatio hm s) ≤ warQmNPFixed s ∧
      ENNReal.ofReal (relatedFixedRatio hm s) ≤ warQmPPFixed s := by
  rw [← theorem_14_warQmFPFixed_eq hm s hs]
  exact ⟨lemma_15_warQmNPFixed_ge hm s hs, lemma_15_warQmPPFixed_ge hm s hs⟩

/-- **Theorem 16, Part 2** (`th:16`, `main.tex:806-809`): When machine speeds are part of the
input (`m ≥ 1`), both `WAR(Qm(NP))` and `WAR(Qm(PP))` are at least `(√m + 1) / 2`. -/
theorem theorem_16_warQm_ge {m : ℕ} (hm : 0 < m) :
    ENNReal.ofReal ((Real.sqrt (m : ℝ) + 1) / 2) ≤ warQmNP m ∧
      ENNReal.ofReal ((Real.sqrt (m : ℝ) + 1) / 2) ≤ warQmPP m := by
  have hfp := theorem_14_warQmFP_eq hm
  rw [← hfp, warQmFP_eq_iSup_fixed, warQmNP_eq_iSup_fixed, warQmPP_eq_iSup_fixed]
  constructor
  · refine iSup_le fun s ↦ ?_
    let s' := s.permute (Tuple.sortDesc s.speed)
    rw [← warQmFPFixed_permute s (Tuple.sortDesc s.speed)]
    exact (lemma_15_warQmNPFixed_ge hm s' s.antitone_permute_sortDesc).trans
      (le_iSup_of_le s' le_rfl)
  · refine iSup_le fun s ↦ ?_
    let s' := s.permute (Tuple.sortDesc s.speed)
    rw [← warQmFPFixed_permute s (Tuple.sortDesc s.speed)]
    exact (lemma_15_warQmPPFixed_ge hm s' s.antitone_permute_sortDesc).trans
      (le_iSup_of_le s' le_rfl)

end Papers.arxiv_1304_4073

end
